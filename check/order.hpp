// One view of corners.cpp and corners_tail.cpp: order, signs, ranks and chains, groups (G1) to (G7)
// of Section "The formulas", "Meaning of the variables".
// I counts cups and D caps that end with an edge, O cups and W caps that begin with one. In the arrays the last
// argument but one is 0 for cups and 1 for caps, so D is I(..,1,..) and W is O(..,1,..).
#include "base.hpp"
using vec=vector<int>;
int n;
struct View{
int lt[N][N],sg[N][N][N],rankv[N][N][2][2][8],A[N][N][N][2],B[N][N][2],C[N][N][N],D[N][N];
int cap[2]={6,5};
int I(int i,int j,int c,int r){return r==1?lt[i][j]:rankv[i][j][0][c][r];}
int O(int i,int j,int c,int r){return r==1?lt[i][j]:rankv[i][j][1][c][r];}

 void init(){
  for(int i=0;i<n;i++) for(int j=0;j<n;j++){
    lt[i][j]=i==j?F:0;
    if(i<j)for(int h=j+1;h<n;h++){
      int x=fresh();sg[i][j][h]=sg[i][h][j]=sg[j][i][h]=sg[j][h][i]=sg[h][i][j]=sg[h][j][i]=x;
    }
  }
 }
 void set(int i,int j){assert(i!=j&&lt[i][j]!=F);lt[i][j]=T;lt[j][i]=F;}
 void sort(vec a){for(int i=0;i<a.size();i++)for(int j=0;j<i;j++)set(a[j],a[i]);}
 void order(){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[j][i]==T)for(int k=0;k<n;k++)if(lt[i][k]==T)set(j,k);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!lt[i][j]){
      lt[i][j]=fresh();lt[j][i]=fresh();add({-lt[i][j],-lt[j][i]});
   }
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int h=0;h<n;h++){
    add({-lt[i][j],-lt[j][h],lt[i][h]});
    add({-lt[i][j],lt[i][h],lt[h][j]});
   }
 }
 void diff(int i,int j){add({lt[i][j],lt[j][i]});}
 void chain(vec a,int z=1){
   for(int i=0;i<a.size();i++)for(int j=0;j<i;j++){
    add({lt[a[j]][a[i]]});
    add({I(a[j],a[i],z<0,j+1)});add({O(a[j],a[i],z<0,(int)a.size()-i)});
    for(int h=0;h<j;h++)add({z*sg[a[h]][a[j]][a[i]]});
   }
 }
 void alias(){
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(lt[i][j]!=T&&lt[j][i]!=T){
     int d=either(lt[i][j],lt[j][i]);
     auto same=[&](int a,int b){add({d,-a,b});add({d,a,-b});};
     for(int k=0;k<n;k++)if(k!=i&&k!=j){
       for(int c=0;c<=1;c++)for(int r=2;r<6-c;r++)for(int b=0;b<=1;b++){
         same(rankv[i][k][b][c][r],rankv[j][k][b][c][r]);
         same(rankv[k][i][b][c][r],rankv[k][j][b][c][r]);
       }
       for(int h=k+1;h<n;h++)if(h!=i&&h!=j)same(sg[i][k][h],sg[j][k][h]);
     }
   }
 }
void ranks(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int c=0;c<=1;c++){
   int e=lt[i][j],mi=cap[c]-1,mo=cap[c]-1;
   for(int r=2;r<=7;r++){
     rankv[i][j][0][c][r]=e!=F&&r<=mi?fresh():F;
     rankv[i][j][1][c][r]=e!=F&&r<=mo?fresh():F;
   }
   if(e==F)continue;
   for(int r=2;r<cap[c];r++){
      add({-I(i,j,c,r),I(i,j,c,r-1)});
      add({-O(i,j,c,r),O(i,j,c,r-1)});
      add({-I(i,j,c,r),-O(i,j,c,cap[c]+1-r)});
   }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]!=F){
    int e=lt[i][j];
    for(int h=0;h<n;h++)if(h!=i&&lt[j][h]!=F&&lt[i][h]!=F)
     for(int c=0;c<=1;c++){
       int z=sg[i][j][h]*(c?-1:1);
       for(int r=1;r<cap[c];r++){
          add({-z,-I(i,j,c,r),-lt[j][h],I(j,h,c,r+1)});
          add({-z,-O(j,h,c,r),-lt[i][j],O(i,j,c,r+1)});
          add({-z,-I(i,j,c,r),-lt[j][h],I(i,h,c,r)});
          add({z,-e,-lt[j][h],-I(i,h,c,r),I(i,j,c,r)});
          add({-z,-O(j,h,c,r),-e,O(i,h,c,r)});
          add({z,-e,-lt[j][h],-O(i,h,c,r),O(j,h,c,r)});
       }
     }
 }
}
void paths(){
 for(int i=0;i<n;i++)for(int l=0;l<n;l++)if(lt[i][l]!=F){
    D[i][l]=fresh();for(int c=0;c<=1;c++)B[i][l][c]=fresh();
    for(int j=0;j<n;j++)if(lt[i][j]!=F&&lt[j][l]!=F){
       int x=sg[i][j][l];add({-D[i][l],-lt[i][j],-lt[j][l],x});
       for(int c=0;c<=1;c++){
         int a=A[i][j][l][c]=fresh();
         add({-a,lt[i][j]});add({-a,I(j,l,c,3)});
         add({-a,c?-x:x});add({-a,B[i][l][c]});
       }
       int f=C[i][j][l]=fresh();
       add({-f,lt[i][j]});add({-f,I(j,l,0,4)});add({-f,x});add({-f,-B[i][l][1]});
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]!=F)
 for(int l=0;l<n;l++)if(lt[i][l]!=F&&lt[j][l]!=F)
 for(int m=0;m<n;m++)if(lt[i][m]!=F&&lt[j][m]!=F&&lt[l][m]!=F){
    int a=lt[i][j],b=lt[j][l],d=lt[l][m];
    int x=sg[i][j][l],y=sg[i][j][m],z=sg[i][l][m],w=sg[j][l][m];
    for(int c=0;c<=1;c++){
      int u=c?-1:1;
      add({-a,-b,-d,-u*x,u*y,-u*z});add({-a,-b,-d,-u*x,u*z,-u*w});
      add({-a,-b,-d,-u*x,-u*w,A[i][l][m][c]});
      add({-A[i][j][l][c],-d,-u*w,-B[i][m][1-c]});
    }
    add({-A[i][j][l][0],-d,-w,C[i][l][m]});
    add({-C[i][j][l],-d,-w,D[i][m]});
 }
}

};
void startfile(char*path){
 out=fopen(path,"w");assert(out);fprintf(out,"p cnf %12d %12d\n1 0\n",0,0);nc=1;
}
void endfile(){
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,nc);assert(!ferror(out));
 int rc=fclose(out);assert(!rc);fprintf(stderr,"n=%d vars=%d cls=%d\n",n,nv,nc);
}
