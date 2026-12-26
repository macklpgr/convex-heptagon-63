// Formula 6: as cycle.cpp, but the third path on the left starts at the low point with the start label 30.
//
//   cycle30 OUTPUT.cnf 755 55 6 3      digit 5: positive start (or end), 7: low start with label 30.
//                                      The digits are read from the right, so 7 is the third path
//
// The clauses are explained in Section "The formulas", "Formulas 5 and 6". The last two arguments are the masks of
// cycle.cpp. The digit 6 is not used in the paper.
// "Section" and "Proposition" refer to the paper "Every 63 points contain a convex heptagon".
#include "chain.hpp"
int main(int argc,char **argv){
 assert(argc==6);start(argv[1]);
 int a=atoi(argv[2]),b=atoi(argv[3]),m=atoi(argv[4]),ex=atoi(argv[5]);
 vector<vector<vector<int>>> W(2);
 auto mid=nodes("M",6);int h=mid[0],v=mid[5];
 vector<vector<int>> ends(2);
 vector<vector<int>> witnesses(2);
 auto label=[](int a,int k){for(int i=0;i<k;i++)a/=10;return a%10;};
 for(int r:{0,1}){
    int t=r?b:a;
    for(int z=0;t;z++,t/=10){
       auto u=nodes(string(r?"R":"L")+to_string(z)+"-",6);
       if(r)reverse(u.begin(),u.end());
       W[r].push_back(u);
       if(r)prior(v,u[5]);else prior(u[5],h);
       ends[r].push_back(u[0]);
    }
    if(ex&1){
       auto x=nodes(r?"W":"U",2);witnesses[r]=x;
       for(int z=0;z<ends[r].size();z++)if(label(r?b:a,z)==5){int a0=ends[r][z];if(r)prior(a0,x[0]);else prior(x[1],a0);}
    }
    auto x=ends[r];if(r)reverse(x.begin(),x.end()); if(!(ex&2))seq(x);

 }
 init();axioms();mono(mid);add({has6[h][v]});
 for(int r:{0,1}){
    auto ord=[&](int i,int j){return r?lt[j][i]:lt[i][j];};
    auto rk=[&](int i,int j,int d,int e){return r?rnk[j][i][d^2][e]:rnk[i][j][d][e];};
    auto chain=[&](vector<int> u,int s){if(r)reverse(u.begin(),u.end());mono(u,s);};
    if(ex&1)for(int z=0;z<ends[r].size();z++)if(label(r?b:a,z)==5){int s=ends[r][z];
        vector<int> clause{sg[witnesses[r][0]][witnesses[r][1]][s]};
        for(int q=0;q<ends[r].size();q++)if(q!=z&&label(r?b:a,q)==5)clause.push_back(ord(ends[r][q],s));emit(clause);
    }
    for(int k=0;k<(int)W[r].size();k++){
        auto w=W[r][k];chain(w,1);int s=w[0],e=w[5],p=w[4],q=w[1];
        add({r?has6[e][s]:has6[s][e]});
        int H=label(r?b:a,k);
        assert(H>=5&&H<=7);
        if(H==7)add({rk(s,q,1,4)});
        if(H<4)for(int z=0;z<W[r].size();z++)if(z!=k){
            int b0=label(r?b:a,z),x=W[r][z][0];
            if(H>=b0)add({-ord(s,x),rk(s,x,0,3)});
        }
        for(int x=0;x<n;x++){
           if(ord(x,s)!=N){
              if(H<4)add({-rk(x,s,1,H+1)});
              if(H==7)add({-rk(x,s,0,2)});
           }
           if(H==5 && ord(s,x)!=N)add({-ord(s,x),rk(s,x,1,2),rk(s,x,0,3)});
           if(ord(x,e)!=N)add({-ord(x,e),rk(x,e,3,2),rk(x,e,2,3)});
           if(m&1 &&ord(x,p)!=N)add({-ord(x,p),sg[x][p][e]});
        }
        if(m&2 && !r)for(int i:w)for(int j:mid)if(j!=h)add({-sg[i][h][j]});
        for(int z=0;z<k;z++){
           auto t=W[r][z]; add({-tied[t[5]][e]});add({-tied[t[0]][s]});
           for(int l=1;l<5;l++){
              add({-tied[t[l]][w[l]],-tied[t[l-1]][w[l-1]]});
              add({-tied[t[l]][w[l]],-tied[t[l+1]][w[l+1]]});
              add({-tied[t[l]][w[l]],-sg[t[l-1]][t[l]][w[l+1]],-sg[w[l-1]][w[l]][t[l+1]]});
           }
        }
    }
 }
 if(m&4)for(int y:mid)if(y!=h)for(int z=0;z<n;z++)if(poss(y,z))add({-lt[y][z],sg[h][y][z]});
 if(m&8)for(int i=0;i<n;i++){
    if(poss(h,i))add({-lt[h][i],rnk[h][i][0][3],rnk[h][i][1][3]});
    if(poss(i,v))add({-lt[i][v],rnk[i][v][2][3],rnk[i][v][3][3]});
 }
 closefile();dump();
}
