// Formula 7: six paths before a six-cup from h to v, and points u, j with [h,u,j] = -.
//
//   obstruct OUTPUT.cnf 6 2            6 paths. The mask 2 writes the edge rule, the other bits are not used
//
// The clauses are explained in Section "The formulas", "Formula 7".
// "Section" and "Proposition" refer to the paper "Every 63 points contain a convex heptagon".
#include "chain.hpp"
int main(int argc,char**argv){
 assert(argc==4);int k=atoi(argv[2]),m=atoi(argv[3]);start(argv[1]);
 auto mid=nodes("H",6);int h=mid[0],v=mid[5];
 int u=name("U"),j=name("J");seq({h,u,j});
 vector<int> wit;if(m&4)wit=nodes("W",2);
 vector<vector<int>> w;vector<int> p,e;
 for(int i=0;i<k;i++){
   auto row=nodes("L"+to_string(i)+"-",6); w.push_back(row);
   prior(row[5],h);p.push_back(row[4]);e.push_back(row[5]);if(m&4)prior(wit[1],row[0]);
 }
 seq(p);seq(e);
 init();axioms();
 add({-lt[v][u]}); add({-sg[h][u][j]});
 mono(mid);add({has6[h][v]});
 for(auto a:w)for(int r:a){
     for(int l:mid)if(l!=h)add({-sg[r][h][l]});
     add({-sg[r][h][u]});add({-sg[r][h][j]});
 }
 for(int i=0;i<k;i++){
    auto &a=w[i];
    mono(a);add({has6[a[0]][e[i]]});
    if(m&4){vector<int> t={sg[wit[0]][wit[1]][a[0]]};
    for(int l=0;l<k;l++)if(l!=i)t.push_back(lt[w[l][0]][a[0]]);
    emit(t);}
    add({-sg[p[i]][e[i]][h]});
    add({rnk[p[i]][e[i]][3][4]});
    add({rnk[a[0]][a[1]][2][5]});add({rnk[p[i]][e[i]][0][5]});
    for(int x=0;x<n;x++){
       if(poss(x,p[i]))add({-lt[x][p[i]],sg[x][p[i]][e[i]]});
       if(m&8 && poss(a[0],x))add({-lt[a[0]][x],rnk[a[0]][x][1][2],rnk[a[0]][x][0][3]});
       if(m&16 && poss(x,e[i]))add({-lt[x][e[i]],rnk[x][e[i]][3][2],rnk[x][e[i]][2][3]});
       // h is occurrence zero.
       if(poss(x,a[0]))add({-lt[x][a[0]],-sg[x][a[0]][a[1]]});
    }
    for(int b=0;b<i;b++){
       auto &t=w[b];add({-tied[t[0]][a[0]]});
       add({sg[p[b]][p[i]][h]});add({sg[e[b]][e[i]][h]});
       if(poss(p[i],e[b]))add({-lt[p[i]][e[b]],-sg[p[i]][e[b]][h]});
       for(int z=1;z<5;z++){
          add({-tied[t[z]][a[z]],-tied[t[z-1]][a[z-1]]});
          add({-tied[t[z]][a[z]],-tied[t[z+1]][a[z+1]]});
          add({-tied[t[z]][a[z]],-sg[t[z-1]][a[z]][a[z+1]],-sg[a[z-1]][a[z]][t[z+1]]});
       }
    }
 }
 if(m&1)for(int x=0;x<n;x++){
    if(poss(h,x))add({-lt[h][x],rnk[h][x][1][2],rnk[h][x][0][3]});
    if(poss(x,v))add({-lt[x][v],rnk[x][v][3][2],rnk[x][v][2][3]});
 }
 if(m&2)for(int i=0;i<n;i++)for(int l=0;l<n;l++)if(poss(i,l)&&poss(l,h))add({-lt[l][h],-rnk[i][l][0][4],rnk[i][l][3][3]});
 closefile();
}
