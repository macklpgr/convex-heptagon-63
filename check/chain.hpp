// Order, signs, ranks and chains for cycle, cycle30, obstruct, closed and closed_extra: the groups (G1) to (G7) of
// Section "The formulas", "Meaning of the variables", of the paper.
// rnk[i][j][c][r] says that i < j and the rank is at least r, for c = 0, 1, 2, 3 the ranks I, D, O, W.
#include <algorithm>
#include <initializer_list>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <array>
using namespace std;
const int Y=1,N=-1,MAX=68;
int nv=1,nc=0,n=0;
FILE *out;
int var(){return ++nv;}
int lt[MAX][MAX],sg[MAX][MAX][MAX],tied[MAX][MAX];
int s4[MAX][MAX][MAX][2],has4[MAX][MAX][2],s5[MAX][MAX][MAX],has6[MAX][MAX],rnk[MAX][MAX][4][8];
int ht[]={5,4,5,4};
int lab[MAX][MAX][3];
vector<string> names;
int name(string t){names.push_back(t);assert(n<MAX);return n++;}
void start(const char* file){
 out=fopen(file,"w+");assert(out);
 fprintf(out,"p cnf %12d %12d\n1 0\n",0,0);nc=1;
}
void closefile(){
 rewind(out);fprintf(out,"p cnf %12d %12d\n",nv,nc);fclose(out);
 fprintf(stderr,"%d names %d vars %d clauses\n",n,nv,nc);
}
template<class T>void emit(const T& c){
 for(int x:c){assert(x!=0);if(x==Y)return;}
 for(int x:c)if(x!=N)fprintf(out,"%d ",x);
 fprintf(out,"0\n");nc++;
}
void add(initializer_list<int> c){emit(c);}
void prior(int i,int j){assert(i!=j&&lt[j][i]!=Y);lt[i][j]=Y;lt[j][i]=N;}
void seq(vector<int> v){for(int i=1;i<(int)v.size();i++)prior(v[i-1],v[i]);}
vector<int> nodes(string t,int l){vector<int> v;for(int j=0;j<l;j++)v.push_back(name(t+to_string(j)));seq(v);return v;}
void init(){
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(lt[i][k]==Y)for(int j=0;j<n;j++)if(lt[k][j]==Y)prior(i,j);
 for(int i=0;i<n;i++){
  lt[i][i]=N;tied[i][i]=Y;
  for(int j=i+1;j<n;j++){
   if(!lt[i][j]){
     int a=lt[i][j]=var(),b=lt[j][i]=var(),c=tied[i][j]=tied[j][i]=var();
     add({a,b,c});add({-a,-b});add({-a,-c});add({-b,-c});
   }else tied[i][j]=tied[j][i]=N;
   for(int k=j+1;k<n;k++)sg[i][j][k]=sg[i][k][j]=sg[j][i][k]=sg[j][k][i]=sg[k][i][j]=sg[k][j][i]=var();
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(int k=0;k<n;k++)if(k!=i&&k!=j){
    add({-lt[i][j],-lt[j][k],lt[i][k]});
    add({-tied[i][j],-lt[i][k],lt[j][k]});add({-tied[i][j],-lt[k][i],lt[k][j]});
    if(tied[i][j]!=N)for(int l=k+1;l<n;l++)if(l!=i&&l!=j)
       add({-tied[i][j],-sg[i][k][l],sg[j][k][l]});
 }
}
bool poss(int i,int j){return lt[i][j]!=N;}
bool poss(int i,int j,int k){return poss(i,j)&&poss(j,k)&&poss(i,k);}
void axioms(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(poss(i,j)){
   for(int c=0;c<4;c++){
      rnk[i][j][c][1]=lt[i][j];
      for(int e=2;e<=ht[c];e++){
          rnk[i][j][c][e]=var();
          add({-rnk[i][j][c][e],rnk[i][j][c][e-1]});
      }
      rnk[i][j][c][ht[c]+1]=N;
   }
   for(int c=0;c<2;c++){
    has4[i][j][c]=var();
    for(int e=2;e<=ht[c];e++)add({-rnk[i][j][c][e],-rnk[i][j][c+2][ht[c]+2-e]});
   }
   has6[i][j]=var();
   for(int k=0;k<n;k++)if(poss(i,j,k)){
     for(int c=0;c<2;c++)s4[i][j][k][c]=var();
     s5[i][j][k]=var();
   }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(poss(i,j))for(int k=0;k<n;k++)if(poss(i,j,k)){
   int a=lt[i][j],b=lt[j][k],x=sg[i][j][k];
   add({-a,-b,-has6[i][k],x});
   for(int c=0;c<2;c++){
      int t=c?-x:x;
      for(int e=1;e<=ht[c];e++){
       add({-rnk[i][j][c][e],-b,-t,rnk[j][k][c][e+1]});
       add({-rnk[j][k][c+2][e],-a,-t,rnk[i][j][c+2][e+1]});
       add({-rnk[i][j][c][e],-b,-t,rnk[i][k][c][e]});
       add({-rnk[j][k][c+2][e],-a,-t,rnk[i][k][c+2][e]});
      }
      add({-s4[i][j][k][c],has4[i][k][c]});
   }
   add({-s5[i][j][k],-has4[i][k][1]});
   for(int l=0;l<n;l++)if(poss(i,l)&&poss(j,l)&&poss(k,l)){
     int d=lt[k][l],y=sg[i][j][l],z=sg[i][k][l],w=sg[j][k][l];
     for(int c=0;c<2;c++){
      int t=c?-1:1;
      add({-a,-b,-d,-t*x,t*y,-t*z});add({-a,-b,-d,-t*x,t*z,-t*w});
      add({-a,-b,-d,-t*x,-t*w,s4[i][k][l][c]});
      add({-s4[i][j][k][c],-d,-t*w,-has4[i][l][1-c]});
     }
     add({-s4[i][j][k][0],-d,-w,s5[i][k][l]});
     add({-s5[i][j][k],-d,-w,has6[i][l]});
   }
 }
}
void mono(vector<int> v,int sign=1){
 for(int i=0;i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++){
   assert(lt[v[i]][v[j]]==Y);
   for(int k=j+1;k<(int)v.size();k++)add({sign*sg[v[i]][v[j]][v[k]]});
 }
}
void dump(){
 for(int i=0;i<n;i++){
   fprintf(stderr,"%d %s",i,names[i].c_str());
   for(int j=0;j<n;j++)fprintf(stderr," %d",lt[i][j]);
   fputc('\n',stderr);
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
    fprintf(stderr,"t %d %d %d %d\n",i,j,k,sg[i][j][k]);
}
