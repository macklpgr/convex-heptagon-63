// Formulas 44 to 46: the labels 11, 21, 31 are paid on both sides, and all six other labels occur at the paths.
//
//   pay_first OUTPUT.cnf 707 LABEL     LABEL = 22, 32 or 33: the label at the start of the first path
//
// The clauses are explained in Section "The formulas", "Formulas 14 to 46", the condition on the labels under
// "Formulas 41 to 46". protect() writes clause (6), refine() clause (7) and that all six labels occur. main() adds the
// label of the first start, and that the last one of the last points has no end label that is a smaller number.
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
 order();ranks();edge();young();limits();protect();refine(atoi(argv[2]),0);
 int z=atoi(argv[3]);
 assert(z==22 || z==32 || z==33);
 add({tag(path0[0][0],0,z)});
 // e is the last point of path i, and nonmax says that another path ends later.
 vector<int> pivots;
 for(int i=0;i<K;i++){
    int e=path0[i][5];
    vector<int> others;
    for(int j=0;j<K;j++)if(i!=j)others.push_back(L[e][path0[j][5]]);
    int nonmax=any(others);
    for(int v:types)if(v<z)add({nonmax,-tag(e,1,v)});
 }
 paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);
 fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
