// excl.cpp -- all splits of [n] into k Sidon sets of at most M points, in order of cost; proves that there is none when it finds none.
//
// w(x) = weight of the point x (table UW or WT), cost(S) = sum of w over S, key(S) = cost(S) + D*(M - |S|). The keys of the k classes of a split
// add up to U = W + D*(k*M - n), W = w([n]), whatever the sizes are. The classes are placed in the order (key, set): the next one has the least key
// of the q that are left, so its key is at most left/q.
// The lists (format SID2: "SID2", K, n, limit, number; 32 bytes per set) hold ALL Sidon sets of one size with cost <= limit. Every Sidon set of [n]
// that is not listed has a key above COMPLETE. A node with left/q > COMPLETE can't be decided here: it goes to out.open (q, left, free points),
// and open_keys.cpp or open_rulers.cpp decides it.
//
// Lazy lists: l[d] holds the sets that are disjoint from the d classes placed, come after them in the order, and have a key <= T[d]. Only keys
// up to left/q are needed for the next class; need() adds the sets up to a higher limit from the list one level up when a deeper node asks.
// Cover rule: a free point that no set of the new list contains lies in a class of key >= T + 1. If these points need p such classes, then
// p = q ends the node, and otherwise the least key is at most (left - p*(T+1))/(q - p). p >= 2 when the points are not a Sidon set;
// 10 neighbouring points hold at most 4 points of a Sidon set.
//
// Bit mode: when the list of a node (3 or more classes placed) has at most SHORT sets, its sets are numbered and row(v) is the 512-bit mask of the later sets
// disjoint from set v; then a node is one AND. grow() adds sets up to a higher key when needed; if they don't fit, back() returns to the lists.
// Group bound (dead()): the first CAP candidates are put greedily into groups of pairwise overlapping sets. A split takes at
// most one set of each group, so the q keys left sum to at least the least keys of the first q groups. The node ends when that is above left.
//
// usage: excl n k M D threads out.open list..   environment: PART, PARTS (pairs of first two sets with number = PART mod PARTS), SPLITS = most splits to print,
// WT = 42 other point weights (as in cat_lists). Mirror images: the first set is the smaller of the set and its image.
// SHORT = 0 switches the bit mode and the group bound off.
// A split whose first set, or whose image, can be chosen in two ways is reported twice; so the number of splits is exact only when it is 0.
// output: nodes per level, RESULT line. Exit status 2 or 3: bad arguments or lists.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;typedef uint64_t u;typedef array<u,4> W4;
static int UW[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static int n,k,M,D,COMPLETE;static long long U;static FILE*OF;static mutex mu;static long long SPL=10,splits=0;static W4 BOARD,ENDL,ENDR;
struct Rec{int key,sz,var;W4 m,mir;};static vector<Rec> L;
static inline W4 operator|(const W4&a,const W4&b){return{a[0]|b[0],a[1]|b[1],a[2]|b[2],a[3]|b[3]};}
static inline W4 minus4(const W4&a,const W4&b){return{a[0]&~b[0],a[1]&~b[1],a[2]&~b[2],a[3]&~b[3]};}
static inline int size4(const W4&a){return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2])+__builtin_popcountll(a[3]);}
static inline int common(const W4&a,const W4&b){return size4({a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3]});}
static bool sidon(const W4&m){int p[256],c=0;W4 df={0,0,0,0};for(int j=0;j<4;j++)for(u x=m[j];x;x&=x-1){const int y=j*64+__builtin_ctzll(x);
  for(int i=0;i<c;i++){const int e=y-p[i];if(df[e>>6]>>(e&63)&1)return false;df[e>>6]|=1ull<<(e&63);}p[c++]=y;}return true;}
static string text(const W4&m){string o;for(int x=1;x<=n;x++)if(m[x>>6]>>(x&63)&1)o+=" "+to_string(x);return o;}
struct Lst{vector<u> w[4];vector<int> c,z;size_t n=0;
 void size(size_t x){x+=16;if(c.size()<x){x=max(x,2*c.size());for(auto&v:w)v.resize(x);c.resize(x);z.resize(x);}}
 size_t upto(size_t from,long long t)const{return upper_bound(c.begin()+from,c.begin()+n,(int)min<long long>(t,1<<29))-c.begin();}
 W4 set(size_t i)const{return{w[0][i],w[1][i],w[2][i],w[3][i]};}};
static Lst root;
// adds the sets from..to-1 of a that are disjoint from s to b; returns the union of the sets added
static W4 filter(const Lst&a,size_t from,size_t to,const W4&s,Lst&b){b.size(b.n+(to>from?to-from:0));size_t m=b.n;__m512i V[4],C[4];for(int j=0;j<4;j++)V[j]=_mm512_set1_epi64(s[j]),C[j]=_mm512_setzero_si512();
 for(size_t j=from;j<to;j+=8){__m512i x[4],t=_mm512_setzero_si512();for(int q=0;q<4;q++){x[q]=_mm512_loadu_si512(&a.w[q][j]);t=_mm512_ternarylogic_epi64(t,x[q],V[q],0xF8);}
  __mmask8 h=_mm512_testn_epi64_mask(t,t);if(to-j<8)h&=(1u<<(to-j))-1;if(!h)continue;
  for(int q=0;q<4;q++){const __m512i y=_mm512_maskz_compress_epi64(h,x[q]);C[q]=_mm512_or_si512(C[q],y);_mm512_storeu_si512(&b.w[q][m],y);}
  _mm256_storeu_si256((__m256i*)&b.c[m],_mm256_maskz_compress_epi32(h,_mm256_loadu_si256((const __m256i*)&a.c[j])));
  _mm256_storeu_si256((__m256i*)&b.z[m],_mm256_maskz_compress_epi32(h,_mm256_loadu_si256((const __m256i*)&a.z[j])));m+=__builtin_popcount(h);}
 b.n=m;W4 r;for(int q=0;q<4;q++)r[q]=_mm512_reduce_or_epi64(C[q]);return r;}
alignas(64) static unsigned char PRE[64*513];static size_t SHORT=200;static int WIDE=10;
struct Th{long long pair=0,np=1,part=0;Lst own[24];long long T[24],cnt[24]={0},open[24]={0};W4 used[24],ch[24];
 const Lst&l(int d)const{return d?own[d]:root;}
 void full(){lock_guard<mutex>g(mu);splits++;if(splits<=SPL){string o="SPLIT";for(int i=0;i<k;i++)o+=" |"+text(ch[i]);puts(o.c_str());fflush(stdout);}}
 void need(int d,long long t){if(T[d]>=t)return;need(d-1,t);const Lst&a=l(d-1);const size_t from=a.upto(0,T[d]);filter(a,from,a.upto(from,t),ch[d-1],own[d]);T[d]=t;}
 // Bit mode: below a node of depth >= 3 with a short list, the candidates are at most 512 sets with key <= X, numbered in their order, and a list is a
 // 512-bit mask; row(v) = later sets disjoint from v, made when first used. A node costs one AND. Nodes with left/q > X go back to step().
 struct alignas(64) B5{u w[8];};B5 rows[512];int have[512];int bd,bn,X,base,id[4096],pick[24];
 const B5&row(int v){B5&o=rows[v];if(have[v]==bn)return o;const int from=max(v,have[v]);const Lst&a=own[bd];__m512i V[4];for(int j=0;j<4;j++)V[j]=_mm512_set1_epi64(a.w[j][v]);unsigned char*q=(unsigned char*)o.w;if(!have[v])memset(q,0,64);have[v]=bn;
  for(int j=from/8*8;j<bn;j+=8){__m512i t=_mm512_setzero_si512();for(int e=0;e<4;e++)t=_mm512_ternarylogic_epi64(t,_mm512_loadu_si512(&a.w[e][j]),V[e],0xF8);__mmask8 h=_mm512_testn_epi64_mask(t,t);if(bn-j<8)h&=(1u<<(bn-j))-1;if(j<=v)h&=~((2u<<(v-j))-1);q[j/8]=h;}return o;}
 static inline __m512i pre(int m){return _mm512_load_si512(&PRE[64*m]);}
 // the lists for all keys <= t (X grows); false if they don't fit
 bool grow(long long t){if(t<=X)return true;if(bn==512&&(size_t)bn<own[bd].n)return false;need(bd,min<long long>(COMPLETE,t+WIDE));const Lst&b=own[bd];const int X0=X,b0=bn;X=T[bd];bn=b.n;if(bn>512){X=b.c[512]-1;bn=b.upto(0,X);}
  if(X-base>=4096)X=base+4095,bn=b.upto(0,X);for(int x=X0+1,i=b0;x<=X;x++){while(i<bn&&b.c[i]<=x)i++;id[x-base]=i;}for(int i=b0;i<bn;i++)have[i]=0;return t<=X;}
 // the sets that can follow class d = pick[d]: from the mask A (good for keys <= XA) or from all classes placed since bd
 bool next(int d,__m512i A,int&XA,int t,__m512i&B){if(t>XA){if(!grow(t)||t>COMPLETE)return false;B=_mm512_load_si512(row(pick[bd]).w);for(int e=bd+1;e<=d;e++)B=_mm512_and_si512(B,_mm512_load_si512(row(pick[e]).w));XA=X;}
  else B=_mm512_and_si512(A,_mm512_load_si512(row(pick[d]).w));return true;}
#ifndef CAP
#define CAP 48
#endif
 // lower bound for the sum of the keys of q disjoint sets out of B (all candidates with key <= XB; the others have key > XB): the sets of one group
 // overlap pairwise, so each group gives at most one set; true if the bound is above nl
 bool dead(const __m512i&B,int q,int XB,long long nl){alignas(64)u R[8];_mm512_store_si512(R,B);const Lst&a=own[bd];const int*c=a.c.data();
  int L_[CAP],m=0,end=XB+1;const int W=(bn+63)>>6;for(int j=0;j<W;j++)for(u y=R[j];y;y&=y-1){const int v=j*64+__builtin_ctzll(y);if(m==CAP){end=c[v];goto full_;}L_[m++]=v;}
  full_:;{long long s0=0;for(int i=0;i<q;i++)s0+=i<m?c[L_[i]]:end;if(s0>nl)return true;}
  long long s=0;for(int g=0;g<q;g++){if(!m)return s+(long long)(q-g)*end>nl;const int v=L_[0];s+=c[v];if(s+(long long)(q-g-1)*c[v]>nl)return true;
   W4 G[CAP];int ng=1,k2=0;G[0]=a.set(v);for(int i=1;i<m;i++){const W4 z=a.set(L_[i]);bool in=true;for(int e=0;e<ng&&in;e++)in=((z[0]&G[e][0])|(z[1]&G[e][1])|(z[2]&G[e][2])|(z[3]&G[e][3]))!=0;if(in)G[ng++]=z;else L_[k2++]=L_[i];}m=k2;}
  return s>nl;}
 void bits(int d,__m512i A,int XA,long long left,int r){const int q=k-d-1;alignas(64)u P[8];_mm512_store_si512(P,_mm512_and_si512(A,pre(at(left/(q+1)))));const Lst&a=own[bd];
  for(int j=0;j<8;j++)for(u y=P[j];y;y&=y-1){const int v=j*64+__builtin_ctzll(y);cnt[d+1]++;const long long nl=left-a.c[v];const int nr=r-a.z[v];if(nr>q*M||nr<q)continue;pick[d]=v;
   if(q==1){ch[d]=a.set(v);used[d+1]=used[d]|ch[d];const W4 e=minus4(BOARD,used[d+1]);if(nl>=a.c[v]&&sidon(e)){ch[d+1]=e;full();}continue;}
   const int t=nl/q;int XB=XA;__m512i B;if(!next(d,A,XB,t,B)){back(d,left,r);continue;}
   if(!_mm512_test_epi64_mask(B,pre(at(t))))continue;if(dead(B,q,XB,nl))continue;
   ch[d]=a.set(v);used[d+1]=used[d]|ch[d];bits(d+1,B,XB,nl,nr);}}
 int at(long long t)const{return t<base?0:id[t-base];}
 void back(int d,long long left,int r){ // makes the lists of the levels bd+1..d and does the node again
  const W4 s=own[bd].set(pick[d]);for(int e=bd;e<d;e++){const Lst&a=own[e];const W4 x=own[bd].set(pick[e]);size_t i=0;while(a.set(i)!=x)i++;own[e+1].n=0;filter(a,i+1,a.n,x,own[e+1]);T[e+1]=T[bd];}
  size_t i=0;while(own[d].set(i)!=s)i++;cnt[d+1]--;inback=true;step(d,i,left,r);inback=false;}
 bool inback=false;
 // places the set i of l(d) as class number d (for d = 1: only if this thread has the pair); left = sum of the keys of the classes d.., r = number of free points
 void step(int d,size_t i,long long left,int r){if(d==1&&pair++%np!=part)return;const W4 s=l(d).set(i);const int key=l(d).c[i],q=k-d-1;const long long nl=left-key;const int nr=r-l(d).z[i];cnt[d+1]++;
  ch[d]=s;used[d+1]=used[d]|s;if(nr>q*M||nr<q)return;
  if(q==1){const W4 e=minus4(BOARD,used[d+1]);if(nl>=key&&sidon(e)){ch[d+1]=e;full();}return;}
  const long long t=nl/q;
  if(t>COMPLETE){open[d+1]++;lock_guard<mutex>g(mu);fprintf(OF,"%d %lld |%s\n",q,nl,text(minus4(BOARD,used[d+1])).c_str());return;}
  need(d,t);Lst&b=own[d+1];b.n=0;T[d+1]=t;const W4 cov=filter(l(d),i+1,l(d).upto(i,t),s,b);if(!b.n)return;
  const W4 bare=minus4(BOARD,used[d+1]|cov);const int nb=size4(bare);long long lim=t;
  if(nb){int p=max({(nb+M-1)/M,(common(bare,ENDL)+3)/4,(common(bare,ENDR)+3)/4});if(p==1&&nb>2&&!sidon(bare))p=2;if(p>=q)return;lim=(nl-p*(t+1))/(q-p);}
  const size_t e=b.upto(0,lim);
  if(!inback&&d>=2&&q>=3&&b.n<=SHORT&&e>1){need(d+1,min<long long>(COMPLETE,t+WIDE));bn=b.n;X=T[d+1];if(bn>512){bn=512;X=b.c[512]-1;bn=b.upto(0,X);}
   if(X>=t&&X-b.c[0]<4096){bd=d+1;base=b.c[0];for(int x=base,i=0;x<=X;x++){while(i<bn&&b.c[i]<=x)i++;id[x-base]=i;}memset(have,0,4*bn);
    // the cover rule can have lowered the limit of this node only
    const __m512i A=pre(bn);const int XA=X;for(size_t j=0;j<e;j++){cnt[d+2]++;const int v=j;const long long n2=nl-b.c[v];const int r2=nr-b.z[v],q2=q-1;if(r2>q2*M||r2<q2)continue;pick[d+1]=v;
     const int t2=n2/q2;int XB=XA;__m512i B;if(!next(d+1,A,XB,t2,B)){back(d+1,nl,nr);continue;}if(!_mm512_test_epi64_mask(B,pre(at(t2))))continue;if(dead(B,q2,XB,n2))continue;
     ch[d+1]=b.set(v);used[d+2]=used[d+1]|ch[d+1];bits(d+2,B,XB,n2,r2);}return;}}
  for(size_t j=0;j<e;j++)step(d+1,j,nl,nr);}};
int main(int c,char**v){if(c<8){fprintf(stderr,"usage: excl n k M D threads out.open list..\n");return 2;}
 n=atoi(v[1]);k=atoi(v[2]);M=atoi(v[3]);D=atoi(v[4]);const int TH=atoi(v[5]);
 if(const char*e=getenv("WT")){stringstream q(e);string z;int i=0;while(i<42&&getline(q,z,','))UW[i++]=stoi(z);if(i!=42||*min_element(UW,UW+42)<0){fprintf(stderr,"WT needs 42 numbers >= 0\n");return 2;}}
 const char*e=getenv("SPLITS");if(e)SPL=atoll(e);const long long PART=getenv("PART")?atoll(getenv("PART")):0,PARTS=getenv("PARTS")?atoll(getenv("PARTS")):1;
 if(k<3||k>22||n<k||n>255||M<1||M>30||k*M<n||D<0||TH<1||PARTS<1||PART<0||PART>=PARTS){fprintf(stderr,"bad arguments\n");return 2;}
 for(int m=0;m<=512;m++)for(int i=0;i<m;i++)PRE[64*m+i/8]|=1<<(i%8);if(getenv("SHORT"))SHORT=atoi(getenv("SHORT"));if(getenv("WIDE"))WIDE=atoi(getenv("WIDE"));
 BOARD=ENDL=ENDR={0,0,0,0};for(int x=1;x<=n;x++){BOARD[x>>6]|=1ull<<(x&63);if(x<=10)ENDL[x>>6]|=1ull<<(x&63);if(x>n-10)ENDR[x>>6]|=1ull<<(x&63);}
 const int half=max(1,(n-1)/2);vector<int>w(n+1);long long W=0;for(int x=1;x<=n;x++)W+=w[x]=UW[(int)floor(min(x-1,n-x)*40.0/half+.5)];U=W+(long long)D*(k*M-n);
 OF=fopen(v[6],"w");if(!OF){perror(v[6]);return 2;}
 set<int>seen;COMPLETE=1<<29;for(int i=7;i<c;i++){FILE*f=fopen(v[i],"rb");unsigned char h[32];if(!f||fread(h,1,32,f)!=32||memcmp(h,"SID2",4)||h[5]!=n||h[4]>M||h[4]<1||seen.count(h[4])){fprintf(stderr,"bad list %s\n",v[i]);return 2;}
  const int s=h[4],lm=h[6]|h[7]<<8;long long N,g=0;memcpy(&N,h+8,8);seen.insert(s);COMPLETE=min(COMPLETE,lm+D*(M-s));unsigned char r[32];
  while(fread(r,1,32,f)==32){g++;Rec q{};int cc=0;for(int j=0;j<s;j++){const int x=r[2+j];if(x<1||x>n||(j&&x<=r[1+j])){fprintf(stderr,"bad set\n");return 3;}cc+=w[x];q.m[x>>6]|=1ull<<(x&63);q.mir[(n+1-x)>>6]|=1ull<<((n+1-x)&63);}
   if(!sidon(q.m)){fprintf(stderr,"not Sidon\n");return 3;}if(cc!=(r[0]|r[1]<<8)||cc>lm){fprintf(stderr,"wrong cost\n");return 3;}
   q.key=cc+D*(M-s);q.sz=s;q.var=q.mir<q.m;L.push_back(q);}if(g!=N){fprintf(stderr,"%s: wrong number of sets\n",v[i]);return 2;}fclose(f);}
 int s0=M;while(seen.count(s0))s0--;if(s0!=M-(int)seen.size()){fprintf(stderr,"the sizes must run from M downwards without a gap\n");return 2;}
 if(s0>0)COMPLETE=min(COMPLETE,D*(M-s0)-1); // a smaller set can have cost 0
 L.erase(remove_if(L.begin(),L.end(),[](const Rec&a){return a.key>COMPLETE;}),L.end());
 sort(L.begin(),L.end(),[](const Rec&a,const Rec&b){if(a.key!=b.key)return a.key<b.key;const W4&x=min(a.m,a.mir),&y=min(b.m,b.mir);return x!=y?x<y:a.var<b.var;});
 for(size_t i=0;i<L.size();i++){if(i&&L[i].m==L[i-1].m){fprintf(stderr,"double set\n");return 3;}
  if(L[i].m!=L[i].mir){const size_t j=L[i].var?i-1:i+1;if(j>=L.size()||L[j].m!=L[i].mir){fprintf(stderr,"a mirror image is missing\n");return 3;}}}
 printf("[%d] k %d D %d: U %lld, first bound %lld, keys known to %d, %zu sets, least key %d\n",n,k,D,U,U/k,COMPLETE,L.size(),L.empty()?0:L[0].key);fflush(stdout);
 if(U/k>COMPLETE){fprintf(stderr,"the lists do not reach the first bound\n");return 2;}
 root.size(L.size());root.n=L.size();for(size_t i=0;i<L.size();i++){for(int j=0;j<4;j++)root.w[j][i]=L[i].m[j];root.c[i]=L[i].key;root.z[i]=L[i].sz;}
 const size_t E=root.upto(0,U/k);long long cnt[24]={0},op[24]={0};
 vector<thread>th;for(int t=0;t<TH;t++)th.emplace_back([&,t]{Th*h=new Th;h->np=PARTS*TH;h->part=PART*TH+t;h->T[0]=COMPLETE;h->used[0]={0,0,0,0};for(size_t i=0;i<E;i++)if(!L[i].var)h->step(0,i,U,n);if(PART||t)h->cnt[1]=0;
   lock_guard<mutex>g(mu);for(int d=0;d<24;d++)cnt[d]+=h->cnt[d],op[d]+=h->open[d];delete h;});
 for(auto&t:th)t.join();
 if(fclose(OF)){perror("open");return 3;}long long a=0,b=0;printf("nodes:");for(int d=1;d<=k;d++){printf(" %d:%lld",d,cnt[d]);a+=cnt[d];}printf("\nopen:");for(int d=1;d<=k;d++)if(op[d]){printf(" %d:%lld",d,op[d]);b+=op[d];}
 printf("\nRESULT n %d k %d part %lld/%lld nodes %lld open %lld splits %lld\n",n,k,PART,PARTS,a,b,splits);return 0;}
