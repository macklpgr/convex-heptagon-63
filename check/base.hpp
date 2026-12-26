// Variables, clauses and counters for corners.cpp and corners_tail.cpp.
#include <iostream>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <initializer_list>

using namespace std;
constexpr int N=50, T=1, F=-1;
int nv=1,nc=0;
FILE* out;
int fresh(){return ++nv;}
template<class C> void emit(const C& v){
 for(int x:v){if(x==T)return;assert(x);}
 for(int x:v)if(x!=F)fprintf(out,"%d ",x);
 fputs("0\n",out);
 ++nc;
}
void add(initializer_list<int> v){emit(v);}
int both(int a,int b){
 if(a==F||b==F||a==-b)return F;
 if(a==T||a==b)return b;
 if(b==T)return a;
 int v=fresh();add({-v,a});add({-v,b});add({v,-a,-b});return v;
}
int either(int a,int b){return -both(-a,-b);}
int threshold(vector<int> v,int wanted,bool exact=true){
 vector<int> cnt(wanted+2,F);
 cnt[0]=T;
 for(int z:v)for(int i=wanted+1;i>0;i--)cnt[i]=either(cnt[i],both(cnt[i-1],z));
 if(exact)add({-cnt[wanted+1]});
 return cnt[wanted];
}
