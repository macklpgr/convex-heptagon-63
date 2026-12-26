"""Write the formulas, compare their hashes with the ledger, solve them with CaDiCaL and replay the certificates.

usage: python3 replay.py [-j WORKERS] [--hash] [WHAT ...]

WHAT is any of
  7  15-46         formulas by number, as in ledger.tsv and in the paper
  pay              all formulas of one program
  main             the 98 formulas of the proof (default)
  controls         the three formulas of controls.tsv: 4c, 5c, 6c. They have one pair or one path less than the
                   formulas 4, 5, 6 and must be satisfiable. The model is tested against every clause
  damaged          the certificate of formula 4 is accepted, and five damaged copies of it are rejected
  all              everything above

--hash only writes the formulas and compares hashes and sizes. Nothing is solved.
-j is the number of formulas at a time (default 2).

For an unsatisfiable formula the solver writes an LRAT certificate, and es7.py replays it without trusting the solver.
All files are written to a temporary directory and deleted. One worker needs up to about 2 GB of disk space and several gigabytes
of memory.
"""
import argparse, hashlib, json, pathlib, re, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
OUTPUT_LAST = {"sides", "one_side"}  # the other programs take the output file as first argument


def table(name):
    head, *lines = [l.split("\t") for l in (here / name).read_text().splitlines()]
    return [dict(zip(head, l)) for l in lines]


def build(programs, d):
    """Compile into the directory d. The programs use assert, so NDEBUG must not be set."""
    for p in sorted(programs):
        subprocess.run(["c++", "-std=c++17", "-O2", "-Wno-return-type", here / f"{p}.cpp", "-o", d / p], check=True)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def write(row, d, cnf):
    """Write the formula. Return an empty string if it is the one in the ledger, otherwise what is wrong."""
    par = row["parameters"].split()
    args = [*par, cnf] if row["program"] in OUTPUT_LAST else [cnf, *par]
    subprocess.run([d / row["program"], *args], check=True, stderr=subprocess.DEVNULL)
    with open(cnf) as f:
        size = f.readline().split()[2:]
    if size != [row["variables"], row["clauses"]]:
        return f"the formula has {size[0]} variables and {size[1]} clauses, the ledger says otherwise"
    return "" if sha(cnf) == row["sha256"] else "the hash differs from the ledger"


def solve(cnf, lrat):
    return subprocess.run(["cadical", "--seed=0", "-q", "--lrat", "--no-binary", cnf, lrat],
                          capture_output=True, text=True)


def replay(cnf, lrat):
    """Return the report of es7.py, or an empty one if it rejects the certificate."""
    r = subprocess.run([sys.executable, "-I", here / "es7.py", "replay", cnf, lrat], capture_output=True, text=True)
    r = json.loads(r.stdout) if r.returncode == 0 else {}
    return r if r.get("unsat_verified") is True else {}


def model_holds(cnf, output):
    """Does the assignment printed by the solver satisfy every clause of the file?"""
    true = {int(x) for l in output.splitlines() if l[:2] == "v " for x in l[2:].split()} - {0}
    if any(-x in true for x in true):
        return False
    count = 0
    with open(cnf) as f:
        head = f.readline().split()
        for line in f:
            clause = line.split()
            if clause[-1] != "0" or not any(int(x) in true for x in clause[:-1]):
                return False
            count += 1
    return count == int(head[3])


def check(row, d, only_hash):
    """Return a pair (good, text)."""
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat = pathlib.Path(t, "f.cnf"), pathlib.Path(t, "f.lrat")
        if wrong := write(row, d, cnf):
            return False, wrong
        if only_hash:
            return True, "equal hash"
        p = solve(cnf, lrat)
        if p.returncode != (10 if row["control"] else 20):
            return False, f"equal hash, but the solver returned {p.returncode}"
        if row["control"]:
            good = model_holds(cnf, p.stdout)
            return good, "equal hash, satisfiable, " + ("the model satisfies every clause" if good else "WRONG MODEL")
        r = replay(cnf, lrat)
        if r.get("cnf_sha256") != row["sha256"]:
            return False, "certificate rejected"
        return True, f"equal hash, unsatisfiable, certificate accepted, {r['derived_clauses']} steps"


def damaged(row, d, _):
    """Damage the certificate in five ways. The replay program has to reject each copy."""
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat, bad = (pathlib.Path(t, x) for x in ("f.cnf", "f.lrat", "bad.lrat"))
        if write(row, d, cnf) or solve(cnf, lrat).returncode != 20 or not replay(cnf, lrat):
            return False, "the sound certificate was not accepted"
        lines = [l.split() for l in lrat.read_text().splitlines()]
        steps = [i for i, l in enumerate(lines) if l[1] != "d"]
        last = next(i for i in steps if lines[i][1] == "0")  # the empty clause
        mid = steps[len(steps) // 2]
        number = {lines[i][0]: i for i in steps}
        hints = lines[last][2:-1]
        used = next(number[h] for h in hints if h in number)  # a step that the last one needs
        l, e = lines[mid], lines[last]
        copies = {
            "without the empty clause": {last: None},
            "without a step that is needed later": {used: None},
            "without the last hint of one step": {mid: l[:-2] + ["0"]},
            "without the first hint of the last step": {last: e[:2] + e[3:]},
            "with one literal negated": {mid: [l[0], str(-int(l[1])), *l[2:]]},
        }
        for name, change in copies.items():
            new = [change.get(i, x) for i, x in enumerate(lines)]
            bad.write_text("".join(" ".join(x) + "\n" for x in new if x))
            if replay(cnf, bad):
                return False, f"the certificate {name} was accepted"
        return True, "certificate accepted, damaged copies rejected: " + ", ".join(copies)


def select(what, main, controls):
    """The jobs for the words on the command line, each one once."""
    jobs = []
    for w in what:
        if w == "all":
            new = [(check, r) for r in main + controls] + [(damaged, main[3])]
        elif w == "main":
            new = [(check, r) for r in main]
        elif w == "controls":
            new = [(check, r) for r in controls]
        elif w == "damaged":
            new = [(damaged, main[3])]
        elif m := re.fullmatch(r"(\d+)-(\d+)", w):
            new = [(check, r) for r in main if int(m[1]) <= int(r["number"]) <= int(m[2])]
        else:
            new = [(check, r) for r in main + controls if w == r["number"] or w == r["program"] and not r["control"]]
        if not new:
            sys.exit(f"nothing is called {w}, see --help")
        jobs += [j for j in new if j not in jobs]
    return jobs


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("-j", type=int, default=2)
    a.add_argument("--hash", action="store_true")
    a.add_argument("what", nargs="*", default=["main"])
    a = a.parse_args()
    main = [dict(r, control=False) for r in table("ledger.tsv")]
    controls = [dict(r, control=True) for r in table("controls.tsv")]
    jobs = select(a.what, main, controls)
    if a.hash:
        jobs = [j for j in jobs if j[0] is check]
    else:
        version = subprocess.run(["cadical", "--version"], capture_output=True, text=True).stdout.strip()
        if version != "3.1.1":
            print(f"note: this is CaDiCaL {version}, not 3.1.1")
    lock, bad = threading.Lock(), 0
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.j) as pool:
        d = pathlib.Path(d)
        build({r["program"] for _, r in jobs}, d)

        def one(job):
            global bad
            f, r = job
            good, text = f(r, d, a.hash)
            with lock:
                bad += not good
                name = "damaged" if f is damaged else f"{r['number']} {r['program']} {r['parameters']}"
                print(f"{name}: {'' if good else 'FAILED, '}{text}", flush=True)
        list(pool.map(one, jobs))
    print(f"{len(jobs) - bad} of {len(jobs)} checks gave the recorded result.")
    sys.exit(bad > 0)
