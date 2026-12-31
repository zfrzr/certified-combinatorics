// leaf.h -- shared by anneal.cpp, anneal2.cpp, mirror.cpp and pack.cpp: point sets, the score of a set of free points, and the exact split of a small set into Q Sidon sets.
#pragma once
#include <bits/stdc++.h>
#include <omp.h>
#include <immintrin.h>
using namespace std; typedef uint64_t u;
#ifndef W
#define W 4
#endif
struct B{u a[W];B(){memset(a,0,sizeof a);} bool t(int i)const{return a[i>>6]>>(i&63)&1;} void s(int i){a[i>>6]|=1ull<<(i&63);} void c(int i){a[i>>6]&=~(1ull<<(i&63));}
  bool any()const{u r=0;for(int i=0;i<W;i++)r|=a[i];return r;} int pc()const{int r=0;for(int i=0;i<W;i++)r+=__builtin_popcountll(a[i]);return r;}
  bool operator==(const B&o)const{return !memcmp(a,o.a,sizeof a);} };
static inline void orshl(B&r,const B&x,int s){int w=s>>6,b=s&63;for(int i=W-1;i>=w;i--)r.a[i]|=x.a[i-w]<<b|(b&&i>w?x.a[i-w-1]>>(64-b):0);}
static inline void orshr(B&r,const B&x,int s){int w=s>>6,b=s&63;for(int i=0;i+w<W;i++)r.a[i]|=x.a[i+w]>>b|(b&&i+w+1<W?x.a[i+w+1]<<(64-b):0);}
static int pts(const B&x,int*p){int m=0;for(int i=0;i<W;i++)for(u f=x.a[i];f;f&=f-1)p[m++]=i*64+__builtin_ctzll(f);return m;}
static int SYM=0; // SYM=1: splits equal to their mirror image x -> n+1-x (n, k even); classes come as pairs A, mirror(A)
static int n,k,LQ=3;static double G=1.25;
struct Rng{u s;u next(){s^=s<<13;s^=s>>7;s^=s<<17;return s;} int in(int m){return (next()>>20)%m;} double f(){return (next()>>11)*0x1p-53;}};
// point weights: number of 4-point and 3-point equalities through x
static void weights(const B&R,double*w4,double*w3,double&E4,double&E3){
  int p[64*W],m=pts(R,p);static thread_local int cnt[64*W];memset(cnt,0,sizeof cnt);
  static thread_local int c3[64*W];for(int i=0;i<m;i++){w4[p[i]]=w3[p[i]]=0;}
  for(int i=0;i<m;i++)for(int j=0;j<i;j++)cnt[p[i]-p[j]]++;
  // pairs of pairs with equal difference d: C(cnt,2); a 4-point equality is met twice (two pairings), a 3-point one once
  double pp=0;for(int d=1;d<n;d++)pp+=cnt[d]*(cnt[d]-1)/2.;
  E3=0;for(int i=0;i<m;i++)for(int d=1;p[i]-d>=1&&p[i]+d<=n;d++)if(R.t(p[i]-d)&&R.t(p[i]+d)){E3++;w3[p[i]]++;w3[p[i]-d]++;w3[p[i]+d]++;}
  E4=(pp-E3)/2; for(int i=0;i<m;i++){double z=0;for(int j=0;j<m;j++)if(j!=i)z+=cnt[abs(p[i]-p[j])]-1;w4[p[i]]=(z-w3[p[i]]*1.0-0)/2;} // z meets each 4-equality twice; 3-term ones approximately
}
static B mir(const B&x){B r;int p[64*W],m=pts(x,p);for(int i=0;i<m;i++)r.s(n+1-p[i]);return r;}
static void take(B&R,const B&A){for(int i=0;i<W;i++)R.a[i]&=~A.a[i];if(SYM){B m=mir(A);for(int i=0;i<W;i++)R.a[i]&=~m.a[i];}}
static double score(const B&R,int q){static thread_local double a[64*W],b[64*W];double e4,e3;weights(R,a,b,e4,e3);int r=R.pc();if(SYM){e4-=r/2*(r/2-1)/2.;return .5*(r*log((double)q)-G*(e4/((double)q*q*q)+e3/((double)q*q)));}return r*log((double)q)-G*(e4/((double)q*q*q)+e3/((double)q*q));}
static const int N1=64*W-1;
struct Cls{B m,b,D,Dr;int p[40],s=0; // a class with its blocked points kept up to date
  void add(int x){B nd,nr;for(int i=0;i<s;i++){int d=abs(p[i]-x);nd.s(d);nr.s(N1-d);if(!((p[i]+x)&1))b.s((p[i]+x)/2);}
    for(int i=0;i<W;i++){D.a[i]|=nd.a[i];Dr.a[i]|=nr.a[i];}
    for(int i=0;i<s;i++){orshl(b,nd,p[i]);orshr(b,nr,N1-p[i]);}orshl(b,D,x);orshr(b,Dr,N1-x);p[s++]=x;m.s(x);b.s(x);}};
struct Leaf{ // exact split of R into Q Sidon sets: depth first, fewest open classes first, then the point with the largest weight
  static const int MQ=8;int Q;long nodes,lim;int ord[64*W],no;B top[8];int nt;vector<B> res;
  static void put(Cls*c,int j,int x){c[j].add(x);if(SYM){c[j^1].add(n+1-x);c[j].b.s(n+1-x);c[j^1].b.s(x);}}
  bool rec(const Cls*c0,B un){if(++nodes>lim)return false;Cls c[MQ];for(int j=0;j<Q;j++)c[j]=c0[j];
    B br;bool two;
    for(;;){B z=un,o,t;for(int i=0;i<W;i++){o.a[i]=t.a[i]=0;} // z: no open class so far, o: one, t: two
      for(int j=0;j<Q;j++)for(int i=0;i<W;i++){u f=un.a[i]&~c[j].b.a[i];t.a[i]=(t.a[i]&~f)|(o.a[i]&f);o.a[i]=(o.a[i]&~f)|(z.a[i]&f);z.a[i]&=~f;}
      if(z.any())return false;if(!un.any()){for(int j=0;j<Q;j++)res.push_back(c[j].m);return true;}
      if(!o.any()){two=t.any();br=two?t:un;break;}
      for(int i=0;i<W;i++)for(u f=o.a[i];f;f&=f-1){int x=i*64+__builtin_ctzll(f);if(!un.t(x))continue;bool ok=false;for(int j=0;j<Q;j++)if(!c[j].b.t(x)){put(c,j,x);ok=true;break;}if(!ok)return false;un.c(x);if(SYM)un.c(n+1-x);}}
    int x=-1;for(int i=0;i<no;i++)if(br.t(ord[i])){x=ord[i];break;}
    un.c(x);if(SYM)un.c(n+1-x);bool empty=false;for(int j=0;j<Q;j++)if(!c[j].b.t(x)){if(c[j].s==0){if(empty)continue;empty=true;}Cls sv=c[j],s2=c[j^SYM];put(c,j,x);if(rec(c,un))return true;c[j]=sv;c[j^SYM]=s2;if(nodes>lim)return false;}
    return false;}
  bool split(const B&R,int q,long limit){Q=q;lim=limit;nodes=0;res.clear();double w4[64*W],w3[64*W],a,b;weights(R,w4,w3,a,b);no=pts(R,ord);sort(ord,ord+no,[&](int x,int y){return w4[x]+w3[x]*Q>w4[y]+w3[y]*Q;});Cls c[MQ];return rec(c,R);}};
static atomic<bool> done(false);static double t0;static double now(){return omp_get_wtime();}static double tlim;
static void out(const vector<B>&c){
  #pragma omp critical
  {if(!done.exchange(true)){printf("FOUND n=%d k=%d t=%.1f\n",n,k,now()-t0);for(auto&s:c){int p[64*W],m=pts(s,p);for(int i=0;i<m;i++)printf("%d%c",p[i],i+1<m?' ':'\n');}fflush(stdout);}}}
