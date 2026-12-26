// Formulas 47 and 48: as corners.cpp, with the facts that hold for a digit 1.
//
//   corners_tail OUTPUT.cnf 111 33     in all three views three more names, the points c, d, e of the paper
//   corners_tail OUTPUT.cnf 112 13     the same in the view X only
//
// The digits of KEY are delta_A, delta_B, delta_C, in this order: H_A, H_B, H_C is the second (1) or the third (2) point
// of the list in which it lies, and these lists are E_C, E_A, E_B.
// The clauses are explained in Section "The formulas", "Formulas 47 to 50". Here (1) to (9) are written. The names c, d, e
// are S in the program. The parts for a digit 0 are not used.
// In the program the corners A, B, C have the numbers 0, 1, 2. D are the points of E_A, E_B, E_C and R those of R_A, R_B,
// R_C. The view with the number 0, 1, 2 is X, T, V.
// "Section" refers to the paper "Every 63 points contain a convex heptagon".
#include "order.hpp"
int chi[N][N][N], num, mode;
int D[3][6],rt[3],H[3], R[3][6], S[3][5];
int ia[N][N];
int kpriv,psize;
char nm[N][16];
int point(int i, const char* f,int t){
 int z=num++;assert(num<=N);
 snprintf(nm[z],16,"%s%d%c",f,t,'A'+i);return z;
}
int low[3][6],ty[3],third[3];
bool glob(int a,int b){return a==rt[0]||a==rt[1]||a==rt[2]||b==rt[0]||b==rt[1]||b==rt[2];}
void setup(const char* code){
 for(int j=0;j<3;j++){
   for(int t=0;t<6;t++)D[j][t]=point(j,"D",t);
   rt[j]=D[j][0];
 }
 for(int j=0;j<3;j++){
   int p=(j+2)%3;
   ty[j]=code[j]-'0';H[j]=ty[j]?D[p][ty[j]]:point(j,"H",0);
   for(int l=0;l<6;l++)R[j][l]=point(j,"R",l);
   for(int l=0;l<(j<kpriv?psize:0);l++)S[j][l]=point(j,"S",l);
 }
 for(int a=0;a<num;a++)for(int b=a+1;b<num;b++){
   ia[a][b]=ia[b][a]=glob(a,b)||b<18?T:fresh();
   for(int c=b+1;c<num;c++){
     int s=fresh();
     chi[a][b][c]=chi[b][c][a]=chi[c][a][b]=s;
     chi[b][a][c]=chi[a][c][b]=chi[c][b][a]=-s;
   }
 }
}
struct Projection {
 View v;
 int root;
 int id(int a){assert(a!=root);return a-(a>root);}
 int lt(int a,int b){return v.lt[id(a)][id(b)];}
 int sg(int a,int b,int c){assert(a!=b&&b!=c&&a!=c);return v.sg[id(a)][id(b)][id(c)];}
 int I(int a,int b,int c,int r){return v.I(id(a),id(b),c,r);}
 int O(int a,int b,int c,int r){return v.O(id(a),id(b),c,r);}
 void set(int a,int b){v.set(id(a),id(b));}
 void seq(vec a){for(int i=0;i<a.size();i++)for(int j=0;j<i;j++)set(a[j],a[i]);}
 void chain(vec a,int c=1){for(int&z:a)z=id(z);v.chain(a,c);}
 void init(int i) {
   v.init();root=rt[i]; int j=(i+1)%3,k=(i+2)%3;
   int h=H[j],l=H[k];
   int a=D[j][0],b=D[j][1],z=D[k][0];
   vec d(D[j],D[j]+6), e(D[k],D[k]+6);
   reverse(e.begin(),e.end());seq(d);seq(e);
   for(int t=0;t<num;t++)if(t!=root){
      if(t<18){
        if(t/6!=j)set(D[j][5],t);
        if(t/6!=k)set(t,D[k][5]);
      }else {set(a,t);set(t,z);}
   }
   // The points of R[k] are not before h in this view.
   vec c(R[k],R[k]+6);reverse(c.begin(),c.end());seq(c);
   for(int t:c){set(D[j][5],t);set(t,D[k][5]);}
   // R[j] comes after the six points of D[j], and its first three points increase.
   int r=R[j][0],f=R[j][1],g=R[j][2];
   for(int t=0;t<6;t++)set(D[j][5],R[j][t]);
   seq({r,f,g});
   // The first three points of R[i] are here in reverse order and before h.
   int u=R[i][0],y=R[i][1],x=R[i][2];
   if(ty[j])seq({a,x,y,u,h});
   if(!ty[j])for(int t=0;t<6;t++)set(h,R[j][t]);
   if(!ty[k])for(int t=0;t<6;t++)set(R[k][t],l);

   if(ty[j]==1){
     int r0=D[i][4],P=D[i][2],Q=D[i][3];
     seq({r0,h,P,Q});
     if(i<kpriv)for(int t=0;t<psize;t++){
       set(t?S[i][t-1]:Q,S[i][t]);set(D[j][5],S[i][t]);
     }
   }
   v.order();
   for(int t=0;t<num;t++)if(t!=root)for(int w=0;w<num;w++)if(w!=root&&w!=t){
     int p=lt(t,w);
     add({-ia[t][w],p,lt(w,t)});add({-p,ia[t][w]});
     add({-p,-chi[root][t][w]});
     if(p==F)continue;
     for(int z=0;z<num;z++)if(z!=root&&z!=t&&z!=w&&lt(w,z)!=F){
       int q=lt(w,z), s=sg(t,w,z),t0=chi[t][w][z];
       add({-p,-q,-s,t0});add({-p,-q,s,-t0});
     }
   }
   v.ranks();v.alias();
   for(int t=18;t<num;t++){
     vec ord={lt(d.back(),t)};
     for(int u:d)ord.push_back(-ia[t][u]); if(ty[k]==1) emit(ord);
     ord={lt(t,e.front())};
     for(int u:e)ord.push_back(-ia[t][u]); if(ty[i]==1) emit(ord);
   }

   for(int t:c)add({-lt(t,h)});
   chain(c);
   for(int t=0;t<num;t++)if(t!=root){
      add({-O(c.back(),t,1,4)});
      for(int w=0;w<num;w++)if(w!=root&&w!=t){
        if(c.back()!=t&&c.back()!=w)add({-lt(c.back(),t),-lt(t,w),-sg(c.back(),t,w)});
        if(h!=t&&h!=w)add({-lt(t,w),-lt(w,h),-sg(t,w,h)});
        if(l!=t&&l!=w){
            if(ty[k])add({-lt(t,w),-lt(w,l),sg(t,w,l)});
            else add({-lt(l,t),-lt(t,w),sg(l,t,w)});
        }
      }
   }
   // Exactly four of the six points are low, and no four-cup ends in them.
   vec ls;
   for(int l=0;l<6;l++){
     int w=d[l],lo=T;
     for(int a0=0;a0<l;a0++)for(int b0=0;b0<a0;b0++)lo=both(lo,-sg(d[b0],d[a0],w));
     ls.push_back(low[j][l]=lo);
     for(int t=0;t<l;t++)add({-I(d[t],w,0,3)});
   }
   add({threshold(ls,4,false)});
   if(ty[j])add({-threshold(ls,5,false)});
   else {
     add({-ls[2]});add({ls[3]});add({-lt(h,d[4])});add({ia[h][d[4]]});
     for(int t=2;t<6;t++)if(t!=3)add({-lt(h,d[t]),-ls[t]});
   }
   third[j]=ls[2];

   if(ty[j]){add({-sg(a,x,y)});add({-sg(a,y,u)});add({sg(x,y,u)});}
   add({-sg(r,f,g)});
   for(int t:d)if(t!=a)add({sg(a,t,r)});
   for(int t:d) if(t!=a)
       for(int w:d) if(w!=a&&w!=t&&lt(t,w)==T)add({sg(t,w,r)});
   if(ty[k]==1){
     add({ls[2]});add({ls[3]});
     for(int l=0;l<4;l++)for(int t=0;t<l;t++)add({sg(d[t],d[l],d[4])});
   }
   if(ty[j]==1){
     int r0=D[i][4],P=D[i][2],Q=D[i][3];
     vec path={r0,P,Q}; if(i<kpriv)for(int l=0;l<psize;l++)path.push_back(S[i][l]);
     chain(path);add({O(r0,h,0,5)});
     for(int l=1;l<path.size();l++)add({O(path[l-1],path[l],0,6-l)});
     for(int t=0;t<num;t++)if(t!=root){
       if(t!=h&&t!=r0)add({-lt(t,r0),-sg(t,r0,h)});
       if(t!=P&&t!=r0)add({-lt(t,r0),-sg(t,r0,P)});
     }
   }
   v.paths();
 }
}Q[3];
int main(int argc,char**argv){
 assert(argc==4&&(atoi(argv[2])==111||atoi(argv[2])==112)); mode=atoi(argv[3]);kpriv=mode/10;psize=mode%10;
 startfile(argv[1]);setup(argv[2]);n=num-1;
 for(int i=0;i<3;i++)Q[i].init(i);
 for(int j=0;j<3;j++)if(!ty[j]){
    int i=(j+2)%3,k=(j+1)%3,h=H[j];
    auto& X=Q[i];auto& Fv=Q[k];
    vec qidx;
    for(int t=4;t<6;t++){
      int q=D[j][t],m=low[j][t];for(int u=4;u<t;u++)m=both(m,-low[j][u]);
      add({-m,X.lt(q,h)});qidx.push_back(m);
    }
    emit(qidx);
    for(int t=0;t<num;t++)if(t!=h&&!glob(t,t)){
       add({-X.lt(t,h),Fv.lt(h,t)}); add({X.lt(t,h),-Fv.lt(h,t)});
       for(int w=0;w<num;w++)if(w!=t&&w!=h&&!glob(w,w)){
         add({-X.lt(t,w),-X.lt(w,h),Fv.lt(w,t)});
         for(int v=4;v<6;v++){
           int q=D[j][v];add({-qidx[v-4],-Fv.lt(t,h),-Fv.lt(h,w),Fv.lt(q,w),-Fv.sg(t,h,w)});
         }
       }
    }
    for(int t=3;t<6;t++){
       vec neg={third[i]};
       for(int y=1;y<t;y++)for(int x=0;x<y;x++)
          neg.push_back(-Fv.sg(D[i][x],D[i][y],D[i][t]));
       emit(neg);
    }
    if(!ty[i])add({-third[i]});
 }
 endfile();
 for(int i=0;i<num;i++)fprintf(stderr,"%d %s ",i,nm[i]);fputs("\n",stderr);
}
