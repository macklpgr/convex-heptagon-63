// Formula 9: as closed.cpp, with M/2 more names for points that lie on no path.
//
//   closed_extra OUTPUT.cnf 2 4 7      L = 2, R = 4 and M = 7: three more names, and the mask 1 of closed.cpp
//
// The clauses are explained in Section "The formulas", "Formulas 8 to 12".
// "Section" and "Proposition" refer to the paper "Every 63 points contain a convex heptagon".
#include "chain.hpp"
int main(int argc,char **argv){
 assert(argc==5);start(argv[1]);
 int l=atoi(argv[2]),r=atoi(argv[3]),m=atoi(argv[4]); assert(l>0&&r>0);
 auto hrow=nodes("H",6);int h=hrow[0];
 vector<vector<int>> rows[2]; vector<int> side[2];
 for(int d:{0,1}){
   vector<int> p,e;
   for(int k=0;k<(d?r:l);k++){
      auto w=nodes((d?"R":"L")+to_string(k)+"-",6);
      if(d)reverse(w.begin(),w.end());
      if(d)prior(h,w[5]);else prior(w[5],h);
      rows[d].push_back(w);
      side[d].insert(side[d].end(),w.begin(),w.end());p.push_back(w[4]);e.push_back(w[5]);
   }
   if(d){reverse(p.begin(),p.end());reverse(e.begin(),e.end());}
   seq(p);seq(e);
 }
 vector<int> outliers=nodes("Extra",m/2);
 init();axioms();
 for(int i:outliers)for(int j=0;j<outliers.front();j++)add({-tied[i][j]});
 mono(hrow);add({has6[h][hrow[5]]});
 for(int i:side[0]){
   for(int j:side[1])add({-sg[i][h][j]});
   for(int j:hrow)if(j!=h)add({-sg[i][h][j]});
 }
 auto angular=[&](const vector<int>&a,const vector<int>&b,int to){
    add({-tied[a[0]][b[0]]});
    for(int u=1;u<=to;u++){
       add({-tied[a[u]][b[u]],-tied[a[u-1]][b[u-1]]});
       add({-tied[a[u]][b[u]],-tied[a[u+1]][b[u+1]]});
       add({-tied[a[u]][b[u]],-sg[b[u-1]][a[u]][a[u+1]],-sg[a[u-1]][a[u]][b[u+1]]});
    }
 };
 for(int d:{0,1}){
   auto ord=[&](int i,int j){return d?lt[j][i]:lt[i][j];};
   auto rk=[&](int i,int j,int c,int v){return d?rnk[j][i][c^2][v]:rnk[i][j][c][v];};
   for(int k=0;k<rows[d].size();k++){
      auto a=rows[d][k],w=a; if(d) reverse(w.begin(),w.end());
      int p=a[4],e=a[5];
      mono(w); add({has6[w[0]][w[5]]});
      add({-sg[p][e][h]});add({rk(p,e,3,4)});
      add({rk(p,e,0,5)});add({rk(a[0],a[1],2,5)});
      for(int x=0;x<n;x++){
         if(ord(x,p)!=N)add({-ord(x,p),sg[x][p][e]});
         if(ord(x,a[0])!=N)add({-ord(x,a[0]),-sg[x][a[0]][a[1]]});
      }
      for(int b=0;b<k;b++){
         auto &t=rows[d][b];
         angular(a,t,3);
         add({sg[t[4]][p][h]});add({sg[t[5]][e][h]});
         if(ord(p,t[5])!=N)add({-ord(p,t[5]),-sg[p][t[5]][h]});
      }
      if(d&&(m&1)){
         auto z=hrow; reverse(z.begin(),z.end());
         angular(a,z,3);
      }
   }
 }
 closefile();dump();
}
