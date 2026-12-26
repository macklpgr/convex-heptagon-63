// Formula 43: as pay_missing.cpp, for the start label 33.
//
//   pay_missing33 OUTPUT.cnf 707 33    the start label 33 does not occur at the paths, the other five labels do
//
// The clauses are explained in Section "The formulas", "Formulas 14 to 46", the condition on the labels under
// "Formulas 41 to 46". protect() writes clause (6), refine() clause (7) and the condition on the labels.
// "Section" refers to the paper "Every 63 points contain a convex heptagon".
#define main disable_budget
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

void refine(int key,int bypass) {
  assert((key==707 || key==607)&&charge[0].size()==3&&charge[1].size()==3);
  for(int d=0;d<2;d++){
    assert(charge[d][0]==11);
    int a=A0[d],b=B0[d];
    add({-pin(d,a,1,1)});add({pin(d,b,1,1)});
    add({-pin(d,b,1,2)});add({-pin(d,b,2,1)});
    vector<int> here;
    for(int j:types){
      if(find(charge[d].begin(),charge[d].end(),j)!=charge[d].end())continue;
      here.clear();
      for(int i=0;i<K;i++)here.push_back(tag(path0[i][d*5],d,j));
      if(bypass==100*d+j){
         for(auto z:here)add({-z});
      }else row(here);
    }
  }
}
int main(int argc,char**argv){
 assert(argc==4);mode=1438;setup(argv[2]);
 out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);
 bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();refine(atoi(argv[2]),atoi(argv[3]));paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);
 fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
