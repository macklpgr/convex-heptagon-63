// Formulas 15, 17 and 32: as pay.cpp, and the payments are protected.
//
//   pay_protected OUTPUT.cnf KEY 1438  KEY = 112, 114 or 607, as in pay.cpp
//
// protect() writes clause (6) of Section "The formulas", "Formulas 14 to 46", where all other clauses are explained too.
// "Section" refers to the paper "Every 63 points contain a convex heptagon".
#define main old_main
#include "pay.cpp"
#undef main
void protect(){
 for(int d=0;d<2;d++){
    auto less=[&](int a,int b){return d?L[b][a]:L[a][b];};
    auto rnk=[&](int a,int b,int c,int r){return d?O(b,a,c,r):I(a,b,c,r);};
    for(int j=0;j<point[d].size();j++){
       int a=point[d][j];
       for(int b=0;b<n;b++)if(a!=b&&less(a,b)!=F){
          int v=pin(d,b,2,2);
          add({-less(a,b),pin(d,b,1,2)});
          add({-less(a,b),v,-rnk(a,b,0,2)});
          for(int h=1;h<=3;h++)
             add({-less(a,b),v,-pin(d,a,1,h),rnk(a,b,1,h+1)});
       }
    }
 }
}
int main(int argc,char**argv){
 assert(argc==4);mode=atoi(argv[3]);assert(mode==1438||mode==414);
 setup(argv[2]);out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);
 return 0;
}
