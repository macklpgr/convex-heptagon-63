// Formulas 51 to 98: five payments and six paths in the moved order M.
//
//   moved OUTPUT.cnf N 1422            N = 1, 4, 9 to 53 or 56: the number of a pair of lists in "patterns" in moved.inc
//
// 1422 = 2+4+8+128+256+1024, see moved.inc. The clauses (1) to (6) are explained in Section "The formulas", "Formulas 14
// to 46", and (8) to (12) in "Formulas 51 to 98". anchors() and roots() write (8) to (12). LL are the points B, b, w, p, H
// and RR the points a, u, P of the paper.
// "Section" refers to the paper "Every 63 points contain a convex heptagon".
#include "moved.inc"
int LL[5],RR[3];
void anchors(){
 for(int&i:LL)i=newpt(-1);
 for(int&i:RR)i=newpt(-1);
 for(int k=1;k<5;k++)force(LL[k-1],LL[k]);
 for(int k=1;k<3;k++)force(RR[k],RR[k-1]);
 force(LL[3],point[0].front());
 if(!point[1].empty())force(point[1].front(),RR[2]);
 else for(int i=0;i<K;i++)force(path0[i][5],RR[2]);
}
void roots(){
 int h=LL[4];
 add({-L[point[0][0]][h]});
 for(int d=0;d<2;d++){
   int*z=d?RR:LL;
   add({-s[z[0]][z[1]][z[2]]});
   for(int i=0;i<3;i++){
      add({-pin(d,z[i],1,i+1)});
      if(i>0)add({pin(d,z[i],1,i)});
      add({-pin(d,z[i],2,1)});
      if(i<2||d){
          add({pin(1-d,z[i],5,1)});
          for(int j=0;j<n;j++)if(j!=z[i])
              add({d?-L[z[i]][j]:-L[j][z[i]], d?I(z[i],j,1,2):O(j,z[i],1,2)});
      }
   }
 }
 for(int j=3;j<5;j++){
    add({tag(LL[j],0,11)});
    for(int a=0;a<j;a++)for(int b=0;b<a;b++)add({s[LL[b]][LL[a]][LL[j]]});
 }
 for(int i=0;i<n;i++)if(i!=h && ok(h,i)){
    add({-L[h][i],pin(0,i,2,2),pin(0,i,4,1)});
    add({-L[h][i],pin(0,i,2,2),I(LL[3],i,0,3)});
    if(i!=RR[2] && ok(i,RR[2])){
       add({-L[h][i],-L[i][RR[2]],pin(1,i,1,2)});
       int c=tag(i,1,21);
       add({-c,-L[h][i],-L[i][RR[2]],-s[i][RR[1]][RR[0]]});
       for(int j=0;j<2;j++)add({-c,-L[h][i],-L[i][RR[2]],s[i][RR[2]][RR[j]]});
    }
 }
}
int main(int argc,char**argv){
 assert(argc==4);mode=atoi(argv[3]);assert(!(mode&16));
 setup(argv[2]);anchors();out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);
 bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();roots();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
