# 63 points force a convex heptagon

**No person has checked the proof, and it has not been peer reviewed.** AI systems found it and checked it. If you find a mistake, please open an issue.

> **Theorem.** Every set of 63 points in the plane, no three on a line, contains the vertices of a convex heptagon.

The conjectured answer is 33. This improves the bound of [65](https://github.com/macklpgr/convex-heptagon-65).

The written proof is in the paper *Every 63 points contain a convex heptagon*: [hexagon:2612.08083](https://hexagonmath.org/2612.08083), [PDF](paper/main.pdf), [source](paper/main.tex). It needs 98 new formulas to be unsatisfiable. This folder has the programs that write them, and a script that checks them.

## What to trust

The theorem rests on

- the written proof in the paper. No program checks it as a whole.
- the theorem on families of six-cups from the paper for [66](https://github.com/macklpgr/convex-heptagon-66), which uses 168 formulas.
- the bound 44 for signed orders without six-cups. It uses 62 formulas, 61 by [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69) and one by [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds). See the folder for [65](https://github.com/macklpgr/convex-heptagon-65).
- the 98 formulas here, and the argument in the paper, section "The formulas", that a counterexample would satisfy every clause of them.
- the replay program [es7.py](check/es7.py). The solver does not have to be trusted.

The 168 + 62 older formulas are not in this folder and were not run for it.

## What is here

| formulas | program | what they exclude |
|---|---|---|
| 1 to 3 | [sides](check/sides.cpp) | seven paths on the two sides of an upper point, as 6+1, 5+2 and 4+3 |
| 4 | [one_side](check/one_side.cpp) | eleven disjoint last pairs of six-cups before a cap of three points |
| 5, 6 | [cycle](check/cycle.cpp), [cycle30](check/cycle30.cpp) | three paths before and two paths after a six-cup |
| 7 | [obstruct](check/obstruct.cpp) | six paths before a six-cup that a negative triple obstructs |
| 8 to 12 | [closed](check/closed.cpp), [closed_extra](check/closed_extra.cpp) | six paths strictly on the two sides of a point, and one more that starts there |
| 13 | [removable](check/removable.cpp) | seven paths below a chord whose two ends are both not removable |
| 14 | [single](check/single.cpp) | one payment on the left and five on the right, after which six paths are left |
| 15 to 40 | [pay](check/pay.cpp), [pay_protected](check/pay_protected.cpp) | six payments with one of 26 pairs of lists of labels, after which six paths are left |
| 41 to 46 | [pay_missing](check/pay_missing.cpp), [pay_missing33](check/pay_missing33.cpp), [pay_first](check/pay_first.cpp) | the same for one more pair of lists, in six cases |
| 47 to 50 | [corners_tail](check/corners_tail.cpp), [corners](check/corners.cpp) | three views at once, in the four cases that are left at the end |
| 51 to 98 | [moved](check/moved.cpp) | five payments and six paths, in the order in which one point has been moved, for 48 pairs of lists |

The programs share the headers [chain.hpp](check/chain.hpp), [order.hpp](check/order.hpp) and [base.hpp](check/base.hpp). The programs for 15, 17, 32 and 41 to 46 include `pay.cpp`, and `moved.cpp` includes [moved.inc](check/moved.inc). The comment at the top of each program says how to call it and where the paper explains the clauses.

- [ledger.tsv](check/ledger.tsv) has the parameters, the size and the SHA-256 of each formula. The numbers are those of the paper.
- [controls.tsv](check/controls.tsv) has the same for three formulas that must be satisfiable: formula 4 with ten pairs, and formulas 5 and 6 with one path less on the right.
- [replay.py](check/replay.py) does the checks.

## Check it yourself

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1.

```sh
python3 check/replay.py                 # the 98 formulas, takes hours
python3 check/replay.py --hash          # only writes them and compares the hashes, no solving
python3 check/replay.py 4 47-50 moved   # single formulas, a range, or all formulas of one program
python3 check/replay.py controls        # the three satisfiable formulas
python3 check/replay.py damaged         # damaged certificates must be rejected
python3 check/replay.py -j 3 all        # everything, three at a time
```

For each formula the script writes the file, compares its size and SHA-256 with the ledger, solves it, and replays the certificate with `es7.py`. For a satisfiable control it tests the model against every clause. All large files are temporary and are deleted.

## What was run for this folder

From a clean copy of this folder, on one laptop, with CaDiCaL 3.1.1 and at most three workers:

- All 98 formulas and the three controls have the sizes and hashes of the ledger.
- **All 98 formulas** were solved and replayed on 26 December 2026. All of them are unsatisfiable, and `es7.py` accepted every certificate. The run took 170 minutes, in batches of formula numbers, three at a time.
- The three controls are satisfiable, and each model satisfies every clause. The damaged certificates were rejected.

Before this folder was made, all 98 formulas were solved and replayed twice, once on our side and once by a second author, with the same hashes. Those runs used the same programs under older names.

## What this does not show

- **That the clauses are true.** The programs show that the files are unsatisfiable. That a counterexample would satisfy every clause is an argument on paper.
- **The rest of the proof.** The way from the formulas to 63 is a long written argument, and at many places its count has no slack.
- **The older inputs.** The 168 formulas and the 62 formulas were not checked again here.
- **Controls for the other programs.** The three controls belong to formulas 4 to 6. There is none for the other formulas.
- **Independence.** All runs use the same solver and the same replay program. Every formula was also encoded a second time by other authors, from the description in words. The paper says by whom. Those encodings are not in this folder.

## Licence

The code is under the [MIT licence](LICENSE).
