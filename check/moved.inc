// The common part of moved.cpp: pay.cpp and the function protect() of pay_protected.cpp, with five payments, without the
// end label 11, and with another table "patterns". It has the 62 pairs of lists with at most one lost label, one
// pair after another, left and right. 14 of them contain the label 33 and are not needed.
// MASK is a sum: 1 leaves out clauses about points on several paths, 4 at most one of the eleven labels is missing,
// 8 clause (3), 16 the names w1, w2 on each side, 128 clause (4), 256 clause (5), 1024 prescribes the labels of the
// payments. The bit 2 has no effect. The bits 1, 32, 64 and 512 are not used in the paper.
// "Section" refers to the paper "Every 63 points contain a convex heptagon".
#include <array>
#include <vector>
#include <algorithm>
#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int N=90,T=1,F=-1;
int mode,n=0,nc=0,nv=1;
int own[N],st[N],en[N],before[N],after[N];
FILE *out;
vector<int> keep;
int wrote=0;
bool emit(){
 ++nc;
 if(!keep.empty()&&(wrote==(int)keep.size()||keep[wrote]!=nc))return false;
 ++wrote;return true;
}
void filter(const char *p){
 FILE *in=fopen(p,"r");assert(in);
 int i;while(fscanf(in,"%d",&i)==1){
    assert(i>0&&(keep.empty()||keep.back()<i));keep.push_back(i);
 }
 fclose(in);assert(!keep.empty()&&keep[0]==1);
}
int fresh(){return ++nv;}
int lit(int x,bool b){return b?x:-x;}
void add(initializer_list<int> c){
 for(int x:c) {assert(x);if(x==T)return;}
 if(!emit())return;
 for(int x:c)if(x!=F)fprintf(out,"%d ",x);
 fputs("0\n",out);
}
int L[N][N],eq[N][N],s[N][N][N],I0[N][N][2][8],O0[N][N][2][8];
int cap[2]={6,5};
int I(int i,int j,int c,int r){return r==1?L[i][j]:I0[i][j][c][r];}
int O(int i,int j,int c,int r){return r==1?L[i][j]:O0[i][j][c][r];}
int A[N][N][N][2],W[N][N][2],U[N][N][N],V[N][N],live[N][N];
int high[N][2];
void force(int i,int j){assert(i!=j&&L[j][i]!=T);L[i][j]=T;L[j][i]=F;}
bool ok(int i,int j){return L[i][j]!=F;}
bool ok(int i,int j,int k){return ok(i,j)&&ok(i,k)&&ok(j,k);}
int newpt(int h,bool start=false,bool end=false){
 int id=n++; assert(n<=N);own[id]=h;st[id]=start;en[id]=end;return id;
}

// K paths in a weak total order.
using Row=array<int,6>;
int countL,countR,K,width,x,p;
Row path0[14];int block[N];
int E[12];
int depth;
int nm[2],sel[2],t,r,u; vector<int> charge[2],types0[2],point[2];
vector<vector<int>> patterns={ {},{11},{21,22,31,32},{11},{21,22,31,33},{11},{21,22,32,33},{11},{21,31,22,32},{11},{21,31,22,33},{11},{21,31,32,33},{11},{22,31,32,33},{11},{31,22,32,33},{21},{21,22,31,32},{21},{21,31,22,32},{11,21},{21,22,31},{11,21},{21,22,32},{11,21},{21,31,22},{11,21},{21,31,32},{11,21},{22,31,32},{11,21},{31,22,32},{11,22},{21,22,31},{11,22},{21,31,22},{11,31},{21,22,31},{11,31},{21,31,22},{21,22},{21,22,31},{21,22},{21,31,22},{21,31},{21,22,31},{21,31},{21,31,22},{11,21,22},{21,22},{11,21,22},{21,31},{11,21,22},{22,31},{11,21,22},{31,22},{11,21,31},{21,22},{11,21,31},{21,31},{11,21,31},{22,31},{11,21,31},{31,22},{11,22,31},{21,22},{11,22,31},{21,31},{11,31,22},{21,22},{11,31,22},{21,31},{21,22,31},{21,22},{21,22,31},{21,31},{21,31,22},{21,22},{21,31,22},{21,31},{11,21,22,31},{21},{11,21,22,31},{22},{11,21,22,31},{31},{11,21,22,32},{21},{11,21,31,22},{21},{11,21,31,22},{22},{11,21,31,22},{31},{11,21,31,32},{21},{11,22,31,32},{21},{11,31,22,32},{21},{21,22,31,32},{21},{21,31,22,32},{21},{11,21,22,31,32},{},{11,21,22,31,33},{},{11,21,22,32,33},{},{11,21,31,22,32},{},{11,21,31,22,33},{},{11,21,31,32,33},{},{11,22,31,32,33},{},{11,31,22,32,33},{},{21,22,31,32,33},{},{21,31,22,32,33},{},};
int edge1[2][10],A0[2],B0[2],ptr[2][10],hi[2][10];
void setup(char *key){
 width=6;int m=atoi(key);
 for(int a=0;a<2;a++){
    if(mode&1024)charge[a]=patterns[m*2-1+a];
    else charge[a]=vector<int>(a?m%10:m/10,0);
    assert((a || charge[a].size()>=1) && charge[a].size()<=5);
    for(int v:charge[a])point[a].push_back(newpt(-1,!a,a));
 }
 for(int a=0;a<2;a++){
  if(mode&16){A0[a]=newpt(-1);B0[a]=newpt(-1);}
  for(int i=0;i<point[a].size();i++){
    if(mode&32)edge1[a][i]=newpt(-1);
    if(mode&64&&i>=1)ptr[a][i]=newpt(-1);
  }
 }
 K=11-charge[0].size()-charge[1].size();assert(K==6);
 for(int i=0;i<K;i++)for(int j=0;j<6;j++){
   int l=path0[i][j]=newpt(i,j==0,j==5);
   block[l]=1<<i;
 }
}
void initial(){
 for(int a=0;a<2;a++){
    auto less=[&](int i,int j){if(a)force(j,i);else force(i,j);};
    if(mode&16){less(A0[a],B0[a]);less(B0[a],point[a][0]);}
    for(int i=0;i<point[a].size();i++){
       if(mode&32)less(point[a][i],edge1[a][i]);
       if(mode&64&&i>=1)less(ptr[a][i],point[a][i]);
    }
    for(int i=1;i<point[a].size();i++)less(point[a][i-1],point[a][i]);
    if(point[a].size())for(int i=0;i<K;i++)less(point[a].back(),path0[i][5*a]);
 }
 for(int i=0;i<K;i++){
    auto &f=path0[i];
    if(i)force(path0[i-1][0],f[0]);
    for(int j=0;j<5;j++)force(f[j],f[j+1]);
 }
}
bool local4(int i,int j,int k,int l,int a){
 return !(mode&1)||__builtin_popcount(block[i]|block[j]|block[k]|block[l])<=a;
}
void row(vector<int> a){
 for(int i:a){assert(i);if(i==T)return;}
 if(!emit())return;
 for(int i:a)if(i!=F)fprintf(out,"%d ",i);
 fprintf(out,"0\n");
}
int both(int a,int b){
 if(a==F||b==F)return F;
 if(a==T)return b;
 if(b==T)return a;
 int q=fresh();add({-q,a});add({-q,b});add({q,-a,-b});return q;
}
int any(vector<int> a){
 if(find(a.begin(),a.end(),T)!=a.end())return T;
 int q=fresh();
 for(int i:a)add({-i,q});
 a.push_back(-q);row(a);return q;
}


void order(){
 for(int i=0;i<n;i++)L[i][i]=F,eq[i][i]=T;
 initial();
for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(L[i][k]==T)
  for(int j=0;j<n;j++)if(L[k][j]==T)force(i,j);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    if(!L[i][j]){
      L[i][j]=fresh();L[j][i]=fresh();eq[i][j]=eq[j][i]=fresh();
      add({L[i][j],L[j][i],eq[i][j]});
      add({-L[i][j],-L[j][i]});add({-L[i][j],-eq[i][j]});add({-L[j][i],-eq[i][j]});
    }else eq[i][j]=eq[j][i]=F;
    for(int k=j+1;k<n;k++){
      int a=fresh();
      s[i][j][k]=s[i][k][j]=s[j][i][k]=s[j][k][i]=s[k][i][j]=s[k][j][i]=a;
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
  for(int k=0;k<n;k++)if(i!=k&&j!=k){
    add({-L[i][j],-L[j][k],L[i][k]});
    add({-eq[i][j],-L[j][k],L[i][k]});
    add({-eq[i][j],-L[k][j],L[k][i]});
    if(eq[i][j]!=F)for(int l=k+1;l<n;l++)if(l!=i&&l!=j&&local4(i,j,k,l,3))add({-eq[i][j],-s[i][k][l],s[j][k][l]});
  }
 }
}
void ranks(){
 for(int i=0;i<n;i++){
  high[i][0]=fresh();high[i][1]=fresh();
  for(int j=0;j<n;j++)if(ok(i,j)){
    live[i][j]=fresh();
    for(int c=0;c<2;c++)for(int r=2;r<=6;r++){
       I0[i][j][c][r]=r<cap[c]?fresh():F;
       O0[i][j][c][r]=r<cap[c]?fresh():F;
       add({-I(i,j,c,r),I(i,j,c,r-1)});add({-O(i,j,c,r),O(i,j,c,r-1)});
    }
    for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++)add({-I(i,j,c,r),-O(i,j,c,cap[c]+1-r)});
    W[i][j][0]=fresh();W[i][j][1]=fresh();V[i][j]=fresh();
    // Equal role names denote identical ranks on any ordered incident edge.
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){
   int e=L[i][j];
   if(st[j]){add({-I(i,j,1,4)});add({-e,O(i,j,1,2)});}
   if(en[i]){add({-O(i,j,1,4)});add({-e,I(i,j,1,2)});}
   for(int k=0;k<n;k++)if(ok(i,j,k)){
     int t=s[i][j][k];
     add({-e,-L[j][k],-t,live[j][k]});
     add({-V[i][k],-e,-L[j][k],t});
     for(int c=0;c<2;c++){
       int p=c?-t:t;
       for(int r=1;r<cap[c];r++){
           add({-p,-I(i,j,c,r),-L[j][k],I(j,k,c,r+1)});
           add({-p,-O(j,k,c,r),-e,O(i,j,c,r+1)});
           add({-p,-I(i,j,c,r),-L[j][k],I(i,k,c,r)});
           add({p,-e,-L[j][k],-I(i,k,c,r),I(i,j,c,r)});
           add({-p,-O(j,k,c,r),-e,O(i,k,c,r)});
           add({p,-e,-L[j][k],-O(i,k,c,r),O(j,k,c,r)});
       }
       int a=A[i][j][k][c]=fresh();
       add({-a,e});add({-a,I(j,k,c,3)});add({-a,p});add({-a,W[i][k][c]});
     }
     int a=U[i][j][k]=fresh();
     add({-a,e});add({-a,I(j,k,0,4)});add({-a,t});add({-a,-W[i][k][1]});
   }
   for(int k=0;k<n;k++)if(k!=i&&eq[i][k]!=F&&ok(k,j))for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++){
       add({-eq[i][k],-I(i,j,c,r),I(k,j,c,r)});
       add({-eq[i][k],-O(i,j,c,r),O(k,j,c,r)});
   }
   for(int k=0;k<n;k++)if(k!=j&&eq[j][k]!=F&&ok(i,k))for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++){
       add({-eq[j][k],-I(i,j,c,r),I(i,k,c,r)});
       add({-eq[j][k],-O(i,j,c,r),O(i,k,c,r)});
   }
 }
}
void paths(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))
 for(int k=0;k<n;k++)if(ok(i,j,k))for(int l=0;l<n;l++)if(ok(i,j,l)&&ok(i,k,l)&&ok(j,k,l)&&local4(i,j,k,l,2)){
    int a=L[i][j],b=L[j][k],d=L[k][l];
    int x=s[i][j][k],y=s[i][j][l],z=s[i][k][l],w=s[j][k][l];
    for(int c=0;c<2;c++){
      int u=c?-1:1;
      add({-a,-b,-d,-u*x,u*y,-u*z});add({-a,-b,-d,-u*x,u*z,-u*w});
      add({-a,-b,-d,-u*x,-u*w,A[i][k][l][c]});
      add({-A[i][j][k][c],-d,-u*w,-W[i][l][1-c]});
    }
    add({-A[i][j][k][0],-d,-w,U[i][k][l]});
    add({-U[i][j][k],-d,-w,V[i][l]});
 }
}
int shape[2][N][6][5];
int pin(int d,int a,int r,int e){return (r>=6||e>=5)?F:shape[d][a][r][e];}
void young(){
 for(int d=0;d<2;d++){
  auto edge=[&](int i,int j){return d?L[j][i]:L[i][j];};
  auto rnk=[&](int i,int j,int c,int r){return d?O(j,i,c,r):I(i,j,c,r);};
  for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++){
      int a=shape[d][i][r][e]=fresh();
      if(r>1)add({-a,pin(d,i,r-1,e)});
      if(e>1)add({-a,pin(d,i,r,e-1)});
      if(d?en[i]:st[i]){
         if(e==4)add({-a});
         if(r==2&&e==1)add({a});
      }
      if(d?st[i]:en[i]){
         if(r==5&&e==1)add({a});
      }
      if(r==4&&e==3)add({-a,d?-before[i]:-after[i]});
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    if(eq[i][j]!=F)for(int r=1;r<6;r++)for(int e=1;e<5;e++)add({-eq[i][j],-pin(d,i,r,e),pin(d,j,r,e)});
    int b=edge(i,j);if(b==F)continue;
    for(int r=1;r<6;r++)for(int e=1;e<5;e++){
       add({-rnk(i,j,0,r),-rnk(i,j,1,e),pin(d,j,r,e)});
       add({-b,-pin(d,i,r,e),rnk(i,j,0,r+1),rnk(i,j,1,e+1)});
       if(e==1)add({-rnk(i,j,0,r+1),pin(d,i,r,1)});
       if(r==1)add({-rnk(i,j,1,e+1),pin(d,i,1,e)});
    }
  }
 }
 for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++)
   add({-pin(0,i,r,e),-pin(1,i,6-r,5-e)});
}

int has[N][2][34];
int tag(int i,int d,int code){
 int &r=has[i][d][code]; if(!r){
   r=fresh();int h=code/10,a=code%10;
   int a0=pin(d,i,1,h),a1=pin(d,i,1,h+1);
   int b0=pin(d,i,2,a),b1=pin(d,i,2,a+1);
   add({-r,a0});add({-r,-a1});add({-r,b0});add({-r,-b1});
   add({r,-a0,a1,-b0,b1});
 }
 return r;
}

void edge(){
 for(int i=0;i<n;i++){
    before[i]=fresh();after[i]=fresh();
    for(int j=0;j<n;j++){
       if(en[j])add({-L[j][i],before[i]});
       if(st[j])add({-L[i][j],after[i]});
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){
     add({-before[i],-O(i,j,0,4),I(i,j,1,3)});
     add({-after[j],-I(i,j,0,4),O(i,j,1,3)});
 }
}
int types[6]={11,21,22,31,32,33};
void positive(){
 for(int j=0;j<=depth;j++){
   vector<int> actual;
   for(int i=0;i<K;i++)actual.push_back(eq[path0[i][5]][E[j]]);
   row(actual);
 }
 for(int i=0;i<K;i++){
   int a=path0[i][0],e=path0[i][5];
   vector<int> valid={L[e][E[depth]]};
   for(int j=0;j<=depth;j++)valid.push_back(eq[e][E[j]]);
   row(valid);
   for(int j=0;j<i;j++)add({-eq[e][path0[j][5]]});
   vector<int> start,end;
   for(int h:types){start.push_back(tag(a,0,h));end.push_back(tag(e,1,h));}
   row(start);row(end);
 }
}
void paircuts(){
 for(int i=0;i<K;i++){
   auto &r=path0[i];
   int a=r[0],b=r[1],c=r[2],z=r[3],q=r[4],e=r[5];
   add({V[a][e]});
   for(int g=0;g<6;g++)if(r[g]>=0)
     for(int j=g+1;j<6;j++)if(r[j]>=0)
       for(int k=j+1;k<6;k++)if(r[k]>=0)add({s[r[g]][r[j]][r[k]]});
   if(width>=4){add({O(a,b,0,5)});add({I(q,e,0,5)});}
   for(int j=0;j<K;j++)if(j!=i){
     auto &t=path0[j];
     int l=t[0],f=t[5];
     for(int h:types){
       if(i<j)add({-tag(a,0,h),-tag(l,0,h),I(a,l,0,3)});
       if(ok(e,f))add({-tag(e,1,h),-tag(f,1,h),-L[e][f],O(e,f,0,3)});
     }
     if(i<j)for(int k=1;k<=5;k++){
       if(ok(e,f)&&ok(l,e))add({-I(a,l,0,k),-L[l][e],-O(e,f,0,max(1,5-k))});
       if(ok(f,e)&&k<=5)add({-I(a,l,0,k),-O(f,e,0,6-k)});
     }
     if(width>=4){
       int u=t[1],v=t[4];
       int h=I(a,b,1,4),g=O(q,e,1,4);
       add({-h,-eq[b][l]});add({-g,-eq[q][f]});
       if(i<j)add({-h,-I(l,u,1,4),L[b][u]});
       add({-g,-O(v,f,1,4),-L[e][f],L[q][v]});
       if(width==6){
          if(ok(b,u,t[2]))add({-h,-L[b][u],-s[b][u][t[2]]});
          if(ok(t[3],v,q))add({-g,-L[v][q],-s[t[3]][v][q]});
          for(int k=1;k<=4;k++)
             add({-eq[r[k]][t[k]],-s[r[k-1]][r[k]][t[k+1]],-s[t[k-1]][t[k]][r[k+1]]});
       }
     }
   }
 }
}
void limits(){
 paircuts();vector<int> available;
 for(int d=0;d<2;d++){
    auto edge=[&](int i,int j){return d?L[j][i]:L[i][j];};
    auto rank=[&](int i,int j,int c,int r){return d?O(j,i,c,r):I(i,j,c,r);};
    assert(!(mode&64) && !(mode&512));
    if(mode&1024) for(int j=0;j<point[d].size();j++)add({tag(point[d][j],d,charge[d][j])});
    for(int h:types){
       vector<int> here;
       for(int j=0;j<point[d].size();j++){
          const int q=point[d][j];int t=tag(q,d,h);here.push_back(t);
          for(int g:types)if(g/10<=h/10&&g%10<=h%10){
             for(int l=j+1;l<point[d].size();l++)add({-t,-tag(point[d][l],d,g)});
             for(int l=0;l<K;l++)add({-t,-tag(path0[l][5*d],d,g)});
          }
       }
       for(int i=0;i<K;i++)here.push_back(tag(path0[i][d*5],d,h));
       if(d && h==11){for(int z:here)add({-z});}else available.push_back(any(here));
    }
    if(mode&16)add({s[A0[d]][B0[d]][point[d][0]]});
    auto rev=[&](int i,int j,int c,int r){return d?I(j,i,c,r):O(i,j,c,r);};
    for(int j=0;j<point[d].size();j++){
       int q=point[d][j];
       if(mode&32){
          int e=edge1[d][j];
          add({rev(q,e,0,5)});for(int h=1;h<=3;h++)add({-pin(d,q,1,h),rank(q,e,1,h+1)});
          for(int i=0;i<n;i++)if(edge(i,q)!=F)add({-edge(i,q),-s[i][q][e]});
       }
       if(mode&64&&j>=1){
          int u=ptr[d][j],A=charge[d][j]%10;
          add({rank(u,q,0,2)});add({rank(u,q,1,A)});add({-rank(u,q,1,A+1)});
       }
       if(mode&8)for(int k=0;k<K;k++){
          int e=path0[k][5-5*d],z=path0[k][4-3*d];
          add({s[q][z][e]});
       }
    }

    if(point[d].empty() || point[1-d].empty())continue;
    if(d==0 && (mode&512)){
       int x0=point[0][0]; int t=point[0].at(1); // bit 512, not used in the paper
       add({-rank(x0,t,0,2)});
       for(int i=0;i<n;i++)if(i!=x0 && edge(x0,i)!=F){
          add({-edge(x0,i),pin(0,i,1,2)});
          add({-edge(x0,i),pin(0,i,1,4),pin(0,i,2,2),-rank(x0,i,0,2)});
          if(i!=t && edge(t,i)!=F){
             add({-edge(t,i),pin(0,i,1,4),pin(0,i,2,2),-rank(t,i,0,2)});
             add({-edge(t,i),pin(0,i,1,3),pin(0,i,2,2)});
          }
          if(edge(i,t)!=F && i!=t) add({-edge(x0,i),-edge(i,t),-rank(i,t,1,2)});
       }
    }
    const int r=point[1-d].back();
    for(int i=0;i<n;i++) {
       vector<int> dead;
       for(int j=0;j<point[d].size();j++){
          const int q=point[d][j],g=charge[d][j];
          if(edge(q,i)==F || i==q)continue;
          for(int h:types)dead.push_back(both(both(edge(q,i),tag(i,d,h)),tag(q,d,h)));
       }
       const int banned=any(dead);
       if(mode&128)for(int e=0;e<n;e++)if(i!=e&&edge(i,e)!=F&&edge(e,r)!=F)
           add({-banned,-edge(i,e),-edge(e,r),-pin(1-d,e,2,1),-(d?V[e][i]:V[i][e])});
       if(mode&256)for(int k=0;k<K;k++){
          auto &f=path0[k]; int b=f[d?4:1],c=f[d?3:2];
          if(i!=b && edge(i,b)!=F)add({-banned,-edge(i,b),-s[i][b][c]});
       }
    }
 }
 if(mode&4)for(int i=0;i<11;i++)for(int j=0;j<i;j++)add({available[i],available[j]});
 for(int i=0;i<K;i++)for(int j=0;j<i;j++)add({-eq[path0[i][5]][path0[j][5]]});
}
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
