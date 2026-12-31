// mix: does [n] split into Sidon sets of given sizes? One list, one cost rule, any mix of sizes.
// usage: mix n threads "15x4 14x8" "15:230 14:0" prefix [R r [task_lo task_hi]]
//   shape as SIZExCOUNT, offsets as SIZE:D, catalogues prefix.SIZE.bin + prefix.SIZE.cap from gencat.
// Rule. key(S) = cost(S) - D(|S|). In a split of this shape the keys add up to A = cost of [n] - sum of the D's, whatever the D's are.
//   Take the classes in the order of (key, place in the list). With m classes left and key total A left, the next key is at most floor(A/m).
//   The lists are complete up to key LIM. A node with floor(A/m) > LIM is decided by `rest`, a search point by point that uses no list.
//   All shapes at once: shape "any12" (12 classes of any sizes) with "a:ALPHA SIZE SIZE ..." as offsets: D(s) = ALPHA (s - 14). Sizes that are not listed are
//   covered because their key is at least (14 - s) ALPHA > LIM (LIM is lowered if needed); the last classes are tested whatever their size.
//   Mirror images: the first class is the smaller of (S, mirror of S); the classes after it may have the same key and any place.
// Environment SYM=1: splits of [n], n even, that are their own mirror image. The classes come in mirror pairs, so the board is the n/2 pairs {x, n+1-x}, and a class
//   is a set of pairs from which one point each can be taken so that the points are a Sidon set. Shapes count one class of each mirror pair. This
//   mode is not used in the paper. A split into pairs of points can stand for several splits: the output counts both.
// Environment OPEN=FILE: a node past the lists with OPENM (default 4) or more classes left is not decided but written to FILE ("classes keytotal points.."); the
//   result is then "none" only if every line of FILE is decided: `mix open n threads FILE SMAX ALPHA` does that, one line of output for each.
// R r: only second-level nodes with hash mod R = r (a sample, no proof). task_lo..task_hi: range of first classes.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef uint64_t u; typedef long long ll;
static const int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
int n,FN,Wt,w[200],LIM,K; ll R=1,Rr=0; bool anyq=false,SYM=false;int alpha=0; int smax; vector<int> size_,cnt_,off_;
struct M3{u w[3];};static FILE*OF=0;static int OPENM=4;static atomic<ll> opened{0};
static inline M3 mir(const M3&a){M3 z={{0,0,0}};for(int q=0;q<3;q++)for(u t=a.w[q];t;t&=t-1){int x=n-1-(q*64+__builtin_ctzll(t));z.w[x>>6]|=1ull<<(x&63);}return z;}
static inline bool less3(const M3&a,const M3&b){for(int q=2;q>=0;q--)if(a.w[q]!=b.w[q])return a.w[q]<b.w[q];return false;}
struct List{vector<u>w[3];vector<short>key;vector<uint8_t>sz;size_t k=0,src=0;unsigned qm=0;int upto=-30000;int nw=3;bool comp=false;u F[3];
 void room(size_t z){if(key.size()<z){z+=z/2+64;for(int q=0;q<nw;q++)w[q].resize(z);key.resize(z);sz.resize(z);}else for(int q=0;q<nw;q++)if(w[q].size()<key.size())w[q].resize(key.size());}};
List G; mutex mu; atomic<ll> lev[24],rd{0},remn[24],remn_nd{0},found{0},tests{0}; vector<string> out;
static inline bool sidon(const int*p,int k){u d[3]={0,0,0};for(int i=1;i<k;i++)for(int j=0;j<i;j++){int x=p[i]-p[j];u b=1ull<<(x&63);if(d[x>>6]&b)return false;d[x>>6]|=b;}return true;}
// one point of each pair p[i] such that the points are a Sidon set: number of ways (the first point is fixed, so one of each mirror pair); all = false: stop at one
static int sides(const int*p,int k,bool all,int i,int*x,const u*D){if(i==k)return 1;int r=0;for(int s=0;s<(i?2:1);s++){int y=s?FN-1-p[i]:p[i];u d[3]={D[0],D[1],D[2]};bool ok=true;for(int j=0;j<i&&ok;j++){int z=abs(y-x[j]);u b=1ull<<(z&63);if(d[z>>6]&b)ok=false;d[z>>6]|=b;}
  if(!ok)continue;x[i]=y;r+=sides(p,k,all,i+1,x,d);if(r&&!all)return r;}return r;}
static inline bool good(const int*p,int k){if(!SYM)return sidon(p,k);int x[192];u d[3]={0,0,0};return sides(p,k,false,0,x,d)>0;}
// points one by one, the point with the fewest classes first; no list
struct Rest{typedef bitset<192> BS;struct C{int t,k,p[24];BS bad;};ll nd=0;function<void(const vector<vector<int>>&)> hit;
 static void add(C&c,int x){BS nw,D;for(int i=0;i<c.k;i++){nw[abs(x-c.p[i])]=1;for(int j=0;j<i;j++)D[abs(c.p[i]-c.p[j])]=1;}
  auto two=[&](int a,int d){if(a+d<FN)c.bad[a+d]=1;if(a-d>=0)c.bad[a-d]=1;};
  for(int d=1;d<FN;d++){if(nw[d]){for(int i=0;i<c.k;i++)two(c.p[i],d);two(x,d);}else if(D[d])two(x,d);}
  for(int i=0;i<c.k;i++)if(!((c.p[i]+x)&1))c.bad[(c.p[i]+x)/2]=1;c.bad[x]=1;c.p[c.k++]=x;}
 void go(vector<C>&c,const vector<int>&pts){nd++;if(pts.empty()){vector<vector<int>>r;for(auto&z:c)r.push_back(vector<int>(z.p,z.p+z.k));hit(r);return;}
  int best=99,bi=0;vector<int>pot(c.size());for(size_t i=0;i<pts.size();i++){int o=0;for(size_t j=0;j<c.size();j++)if(c[j].k<c[j].t&&(!c[j].bad[pts[i]]||(SYM&&!c[j].bad[FN-1-pts[i]]))){o++;pot[j]++;}if(o<best){best=o;bi=i;}}
  if(!best)return;if(anyq){int r=0;for(size_t j=0;j<c.size();j++)r+=min(c[j].t-c[j].k,pot[j]);if(r<(int)pts.size())return;}else for(size_t j=0;j<c.size();j++)if(c[j].k+pot[j]<c[j].t)return;
  vector<int>q=pts;int x=q[bi];q.erase(q.begin()+bi);
  for(size_t j=0;j<c.size();j++){if(c[j].k>=c[j].t)continue;if(!c[j].k){bool dup=false;for(size_t l=0;l<j;l++)if(!c[l].k&&c[l].t==c[j].t)dup=true;if(dup)continue;}
   for(int s=0;s<(SYM&&c[j].k?2:1);s++){int y=s?FN-1-x:x;if(c[j].bad[y])continue;vector<C>e=c;add(e[j],y);go(e,q);}}}
 // the same search with bit masks (not for SYM). bad: points that would repeat a difference; D, Rv: bit d and bit 191-d for each difference d
 struct Q{int t,k;uint8_t p[24];M3 bad,D,Rv;};
 static inline void up(M3&o,const M3&a,int s){int h=s>>6,r=s&63;if(!r){for(int i=2;i>=h;i--)o.w[i]|=a.w[i-h];return;}for(int i=2;i>h;i--)o.w[i]|=a.w[i-h]<<r|a.w[i-h-1]>>(64-r);o.w[h]|=a.w[0]<<r;}
 static inline void dn(M3&o,const M3&a,int s){int h=s>>6,r=s&63;if(!r){for(int i=0;i+h<3;i++)o.w[i]|=a.w[i+h];return;}for(int i=0;i+h<2;i++)o.w[i]|=a.w[i+h]>>r|a.w[i+h+1]<<(64-r);o.w[2-h]|=a.w[2]>>r;}
 static inline void bit(M3&a,int x){a.w[x>>6]|=1ull<<(x&63);}
 static void put(Q&c,int x){M3 N={{0,0,0}},V=N;for(int i=0;i<c.k;i++){int d=abs(x-c.p[i]);bit(N,d);bit(V,191-d);if(!((x+c.p[i])&1))bit(c.bad,(x+c.p[i])/2);}
  for(int q=0;q<3;q++){c.D.w[q]|=N.w[q];c.Rv.w[q]|=V.w[q];}for(int i=0;i<c.k;i++){up(c.bad,N,c.p[i]);dn(c.bad,V,191-c.p[i]);}up(c.bad,c.D,x);dn(c.bad,c.Rv,191-x);c.p[c.k++]=x;}
 void fast(Q*c,int m,M3 F){nd++;const int f=__builtin_popcountll(F.w[0])+__builtin_popcountll(F.w[1])+__builtin_popcountll(F.w[2]);
  if(!f){vector<vector<int>>r;for(int j=0;j<m;j++)r.push_back(vector<int>(c[j].p,c[j].p+c[j].k));hit(r);return;}
  u a[3]={0,0,0},b[3]={0,0,0},e[3]={0,0,0};int room=0; // points that fit in at least 1, 2, 3 classes
  for(int j=0;j<m;j++){if(c[j].k>=c[j].t)continue;int o=0;for(int q=0;q<3;q++){u z=F.w[q]&~c[j].bad.w[q];o+=__builtin_popcountll(z);e[q]|=b[q]&z;b[q]|=a[q]&z;a[q]|=z;}if(!anyq&&c[j].k+o<c[j].t)return;room+=min(c[j].t-c[j].k,o);}
  if(room<f||a[0]!=F.w[0]||a[1]!=F.w[1]||a[2]!=F.w[2])return;
  int x=-1;for(int q=0;q<3&&x<0;q++)if(a[q]&~b[q])x=q*64+__builtin_ctzll(a[q]&~b[q]);for(int q=0;q<3&&x<0;q++)if(b[q]&~e[q])x=q*64+__builtin_ctzll(b[q]&~e[q]);for(int q=0;q<3&&x<0;q++)if(F.w[q])x=q*64+__builtin_ctzll(F.w[q]);
  F.w[x>>6]&=~(1ull<<(x&63));
  for(int j=0;j<m;j++){if(c[j].k>=c[j].t||(c[j].bad.w[x>>6]>>(x&63)&1))continue;if(!c[j].k){bool dup=false;for(int l=0;l<j;l++)dup|=!c[l].k&&c[l].t==c[j].t;if(dup)continue;}
   Q s=c[j];put(c[j],x);fast(c,m,F);c[j]=s;}}
 // m >= 4 classes of at most smax points, keys cost + alpha (14 - size), key total A: some class has key <= A/m. Take every Sidon subset of F with such a key and
 // at least |F| - smax (m-1) points, found directly from the cheapest point on; go on with the others. With 3 classes left: fast.
 vector<vector<int>> cls;int alpha=0;ll nl=0;static int cnt(const M3&a){return __builtin_popcountll(a.w[0])+__builtin_popcountll(a.w[1])+__builtin_popcountll(a.w[2]);}
 void byKey(const M3&F,int m,int A){const int f=cnt(F);if(f>smax*m)return;if(m<=3){Q c[24];for(int j=0;j<m;j++){c[j]=Q();c[j].t=smax;}auto h=hit;hit=[&,h](const vector<vector<int>>&y){vector<vector<int>>r=cls;for(auto&a:y)r.push_back(a);h(r);};fast(c,m,F);hit=h;return;}
  const int cap=A>=0?A/m:-((-A+m-1)/m),lo=max(0,f-smax*(m-1));vector<int>o;for(int q=0;q<3;q++)for(u t=F.w[q];t;t&=t-1)o.push_back(q*64+__builtin_ctzll(t));stable_sort(o.begin(),o.end(),[](int x,int y){return w[x+1]<w[y+1];});
  if(!lo&&14*alpha<=cap)byKey(F,m-1,A-14*alpha);Q c=Q();pick(F,o,0,c,0,lo,cap,m,A);}
 void pick(const M3&F,const vector<int>&o,size_t i,Q&c,int cost,int lo,int cap,int m,int A){nd++;const int k=c.k; // o: points by cost; the next one is at place >= i
  if(k&&k>=lo&&cost+alpha*(14-k)<=cap){nl++;M3 G=F;for(int j=0;j<k;j++)G.w[c.p[j]>>6]&=~(1ull<<(c.p[j]&63));cls.push_back(vector<int>(c.p,c.p+k));byKey(G,m-1,A-cost-alpha*(14-k));cls.pop_back();}
  if(k==smax)return;int a[192],n1=0;for(size_t j=i;j<o.size();j++)if(!(c.bad.w[o[j]>>6]>>(o[j]&63)&1))a[n1++]=j;
  for(int z=0;z<n1&&k+n1-z>=lo;z++){bool ok=false;int s=cost;for(int t=k+1;t<=smax&&z+t-k<=n1;t++){s+=w[o[a[z+t-k-1]]+1];if(t>=lo&&s+alpha*(14-t)<=cap){ok=true;break;}} // the cheapest points still allowed
   if(!ok)return;Q d=c;put(d,o[a[z]]);pick(F,o,a[z]+1,d,cost+w[o[a[z]]+1],lo,cap,m,A);}}
 void run(const vector<int>&pts,const vector<int>&sizes){if(!SYM){Q c[24];for(size_t j=0;j<sizes.size();j++){c[j]=Q();c[j].t=sizes[j];}M3 F={{0,0,0}};for(int x:pts)bit(F,x);fast(c,sizes.size(),F);return;}slow(pts,sizes);}
 void slow(const vector<int>&pts,const vector<int>&sizes){vector<C>c;for(int s:sizes){C z;z.t=s;z.k=0;c.push_back(z);}go(c,pts);}};
struct Th{List L[24];int quota[8];u ch[24][3];ll cl[24]={0},cr=0,ct=0,cm[24]={0};Rest rs;ll root=0;
 M3 full(int d,u a,u b,u c){ // a set of list d, back to points
  u x[3]={a,b,c};for(int e=d;e>0;e--)if(L[e].comp){const List&l=L[e];const int pn=L[e-1].nw;u y[3]={0,0,0};unsigned __int128 v=(unsigned __int128)x[1]<<64|x[0];for(int q=0;q<pn;q++){y[q]=_pdep_u64((u)v,l.F[q]);v>>=__builtin_popcountll(l.F[q]);}x[0]=y[0];x[1]=y[1];x[2]=y[2];}
  return M3{{x[0],x[1],x[2]}};}
 void emit(int d,const vector<vector<int>>&more){string s;M3 U={{0,0,0}};for(int i=0;i<d;i++){M3 c=full(i,ch[i][0],ch[i][1],ch[i][2]);s+=" |";for(int q=0;q<3;q++){if(U.w[q]&c.w[q]){fprintf(stderr,"internal error: overlap\n");exit(3);}U.w[q]|=c.w[q];for(u t=c.w[q];t;t&=t-1)s+=" "+to_string(q*64+__builtin_ctzll(t)+1);}}
  for(auto&r:more){s+=" |";vector<int>z=r;if(SYM)for(int&x:z)x=min(x,FN-1-x);sort(z.begin(),z.end());for(int x:z)s+=" "+to_string(x+1);}lock_guard<mutex>g(mu);found++;out.push_back(s);}
 // extend list d up to key cap, from list d-1 minus the sets that meet the class chosen there (hx = that class in list d-1's words)
 u hx[24][3];
 void ensure(int d,int cap){if(d==0)return;List&l=L[d];if(l.upto>=cap)return;const List*p;if(d==1)p=&G;else{ensure(d-1,cap);p=&L[d-1];}
  const short*pk=p->key.data();size_t a=l.src,e=upper_bound(pk+a,pk+p->k,(short)cap)-pk;l.upto=cap;if(e<=a)return;l.src=e;cr+=e-a;
  const u*p0=p->w[0].data(),*p1=p->nw>1?p->w[1].data():0,*p2=p->nw>2?p->w[2].data():0;const uint8_t*ps=p->sz.data();
  __m512i h0=_mm512_set1_epi64(hx[d][0]),h1=_mm512_set1_epi64(hx[d][1]),h2=_mm512_set1_epi64(hx[d][2]);const unsigned qm=l.qm;bool allq=qm==(1u<<K)-1;
  for(size_t j=a;j<e;j+=8){size_t r=e-j;__mmask8 z=r>=8?0xff:(1u<<r)-1;__m512i v0=_mm512_maskz_loadu_epi64(z,p0+j),v1=h1,v2=h2;__mmask8 z0=z;
   z=_mm512_mask_testn_epi64_mask(z,v0,h0);if(!z)continue;if(p1){v1=_mm512_maskz_loadu_epi64(z0,p1+j);z=_mm512_mask_testn_epi64_mask(z,v1,h1);if(!z)continue;}if(p2){v2=_mm512_maskz_loadu_epi64(z0,p2+j);z=_mm512_mask_testn_epi64_mask(z,v2,h2);if(!z)continue;}
   if(!allq)for(unsigned t=z;t;t&=t-1){int i=__builtin_ctz(t);if(!(qm>>ps[j+i]&1))z&=~(1u<<i);}
   if(!z)continue;l.room(l.k+16);size_t k=l.k;
   if(!l.comp){_mm512_mask_compressstoreu_epi64(&l.w[0][k],z,v0);if(p1)_mm512_mask_compressstoreu_epi64(&l.w[1][k],z,v1);if(p2)_mm512_mask_compressstoreu_epi64(&l.w[2][k],z,v2);
    for(unsigned t=z;t;t&=t-1){size_t i=j+__builtin_ctz(t);l.key[k]=pk[i];l.sz[k++]=ps[i];}}
   else for(unsigned t=z;t;t&=t-1){size_t i=j+__builtin_ctz(t);unsigned __int128 v=0;int sh=0;const u*pp[3]={p0,p1,p2};for(int q=0;q<p->nw;q++)if(l.F[q]){v|=(unsigned __int128)_pext_u64(pp[q][i],l.F[q])<<sh;sh+=__builtin_popcountll(l.F[q]);}
     l.w[0][k]=(u)v;if(l.nw>1)l.w[1][k]=(u)(v>>64);l.key[k]=pk[i];l.sz[k++]=ps[i];}
   l.k=k;}}
 static int fdiv(int A,int m){return A>=0?A/m:-((-A+m-1)/m);}
 // sizes a class may have when m classes are left for fr points (shape: the ones with something left; any: the other m-1 classes hold at most smax points each)
 unsigned sizes(int m,int fr){unsigned q=0;for(int i=0;i<K;i++)if(anyq?(size_[i]<=fr&&fr-size_[i]<=smax*(m-1)):quota[i]>0)q|=1u<<i;return q;}
 // three classes left, points in one word: all pairs from the list, the third class is what is left
 void three(int d,int A,u F){int cap=fdiv(A,3);ensure(d,cap);List&l=L[d];const int fr=__builtin_popcountll(F);int pt[64];bool have=false;
  for(size_t i=0;i<l.k&&l.key[i]<=cap;i++){int s=l.sz[i];if(!anyq&&!quota[s])continue;int c2=fdiv(A-l.key[i],2);u a=l.w[0][i];cl[d]++;quota[s]--;ch[d][0]=a;ch[d][1]=ch[d][2]=0;
   if(c2>LIM){u f[3]={F&~a,0,0};L[d+1].comp=false;L[d+1].nw=1;rest(d+1,2,A-l.key[i],f);quota[s]++;continue;}
   if(c2>l.upto)ensure(d,c2);const short*lk=l.key.data();const u*w0=l.w[0].data();size_t e=upper_bound(lk+i+1,lk+l.k,(short)c2)-lk;cr+=e-i-1;__m512i h=_mm512_set1_epi64(a);
   for(size_t j=i+1;j<e;j+=8){size_t r=e-j;__mmask8 z=r>=8?0xff:(1u<<r)-1;z=_mm512_mask_testn_epi64_mask(z,_mm512_maskz_loadu_epi64(z,w0+j),h);
    for(unsigned t=z;t;t&=t-1){size_t q=j+__builtin_ctz(t);int s2=l.sz[q];if(anyq?fr-size_[s]-size_[s2]>smax:!quota[s2])continue;cl[d+1]++;ct++;
     if(!have){have=true;u b=F;M3 f=full(d,F,0,0);for(int y=0;y<3;y++)for(u x=f.w[y];x;x&=x-1,b&=b-1)pt[__builtin_ctzll(b)]=y*64+__builtin_ctzll(x);} // the order of the points is kept
     int p[64],k=0;for(u x=F&~a&~w0[q];x;x&=x-1)p[k++]=pt[__builtin_ctzll(x)];
     if(good(p,k)){ch[d+1][0]=w0[q];ch[d+1][1]=ch[d+1][2]=0;L[d+1].comp=false;L[d+1].nw=1;emit(d+2,{vector<int>(p,p+k)});}}}
   quota[s]++;}}
 // d classes chosen, m left, key total A left; list d is ready to be extended; free points F (words of list d)
 void rest(int d,int m,int A,const u*F){cm[m]++;M3 f=full(d,F[0],F[1],F[2]);if(OF&&m>=OPENM){string s=to_string(m)+" "+to_string(A);for(int q=0;q<3;q++)for(u t=f.w[q];t;t&=t-1)s+=" "+to_string(q*64+__builtin_ctzll(t)+1);lock_guard<mutex>g(mu);fprintf(OF,"%s\n",s.c_str());fflush(OF);opened++;return;}vector<int>p,s;for(int q=0;q<3;q++)for(u t=f.w[q];t;t&=t-1)p.push_back(q*64+__builtin_ctzll(t));if(anyq)s.assign(m,smax);else for(int i=0;i<K;i++)for(int j=0;j<quota[i];j++)s.push_back(size_[i]);
  rs.hit=[&](const vector<vector<int>>&r){emit(d,r);};if(m>=4&&anyq&&!SYM){rs.alpha=alpha;M3 G={{0,0,0}};for(int x:p)Rest::bit(G,x);rs.cls.clear();rs.byKey(G,m,A);}else rs.run(p,s);}
 void go(int d,int m,int A,const u*F){int cap=fdiv(A,m);
  if(cap>LIM){rest(d,m,A,F);return;}
  if(m==3&&d>0&&L[d].nw==1){three(d,A,F[0]);return;}
  ensure(d,cap);List&l=L[d];
  for(size_t i=0;i<l.k&&l.key[i]<=cap;i++){step(d,m,A,F,l,i,i+1);}}
 void step(int d,int m,int A,const u*F,const List&l,size_t i,size_t src){ // class i of list l (list d; the global list for d = 0)
   int s=l.sz[i];if(!anyq&&!quota[s])return;u a[3]={l.w[0][i],l.nw>1?l.w[1][i]:0,l.nw>2?l.w[2][i]:0};cl[d]++;
   if(d==1&&R>1){u h=(root*0x9E3779B97F4A7C15ull)^(i*0xBF58476D1CE4E5B9ull);h^=h>>31;h*=0x94D049BB133111EBull;h^=h>>29;if((ll)(h%(u)R)!=Rr)return;}
   u F2[3]={F[0]&~a[0],F[1]&~a[1],F[2]&~a[2]};int key=l.key[i];quota[s]--;
   if(m==2){ct++;M3 f=full(d,F2[0],F2[1],F2[2]);int p[192],k=0;for(int q=0;q<3;q++)for(u t=f.w[q];t;t&=t-1)p[k++]=q*64+__builtin_ctzll(t);for(int q=0;q<3;q++)ch[d][q]=a[q];if((!anyq||k<=smax)&&good(p,k)){emit(d+1,{vector<int>(p,p+k)});}quota[s]++;return;}
   for(int q=0;q<3;q++)ch[d][q]=a[q];List&c=L[d+1];c.k=0;c.src=src;c.upto=-30000;hx[d+1][0]=a[0];hx[d+1][1]=a[1];hx[d+1][2]=a[2];
   int fr=__builtin_popcountll(F2[0])+__builtin_popcountll(F2[1])+__builtin_popcountll(F2[2]);int nw=fr<=64?1:fr<=128?2:3;if(anyq&&fr>smax*(m-1)){quota[s]++;return;}c.qm=sizes(m-1,fr);if(!c.qm){quota[s]++;return;}
   if(nw<l.nw){c.comp=true;c.nw=nw;for(int q=0;q<3;q++)c.F[q]=F2[q];u f[3]={fr>=64?~0ull:(1ull<<fr)-1,fr<=64?0:fr>=128?~0ull:(1ull<<(fr-64))-1,0};c.room(16);go(d+1,m-1,A-key,f);}
   else{c.comp=false;c.nw=l.nw;c.room(16);go(d+1,m-1,A-key,F2);}
   quota[s]++;}
};
static int decide(int ac,char**v){n=FN=atoi(v[2]);int T=atoi(v[3]);smax=atoi(v[5]);const int al=atoi(v[6]);anyq=true;{int half=max(1,(n-1)/2);for(int x=1;x<=n;x++)w[x]=U42[(int)floor(min(x-1,n-x)*40.0/half+0.5)];}ifstream f(v[4]);vector<string>L;string s;while(getline(f,s))L.push_back(s);atomic<size_t>nx{0};atomic<ll>hits{0};vector<thread>th;
 for(int t=0;t<T;t++)th.emplace_back([&]{for(size_t i;(i=nx++)<L.size();){stringstream q(L[i]);int m,A,x;q>>m>>A;vector<int>p;while(q>>x)p.push_back(x-1);Rest r;set<string> H;string w;r.hit=[&](const vector<vector<int>>&y){string e[2];for(int s=0;s<2;s++){vector<vector<int>> c=y;for(auto&a:c){for(int&z:a)z=s?n-z:z+1;sort(a.begin(),a.end());}sort(c.begin(),c.end());for(auto&a:c){e[s]+=" |";for(int z:a)e[s]+=" "+to_string(z);}}
    H.insert(min(e[0],e[1]));w=e[0];};
   auto t0=chrono::steady_clock::now();r.alpha=al;M3 F={{0,0,0}};for(int x:p)Rest::bit(F,x);r.byKey(F,m,A);const ll h=H.size();hits+=h;lock_guard<mutex>g(mu);printf("line %zu classes %d key %d sets %lld steps %lld seconds %.1f splits %lld%s\n",i+1,m,A,r.nl,r.nd,chrono::duration<double>(chrono::steady_clock::now()-t0).count(),h,w.c_str());fflush(stdout);}});
 for(auto&t:th)t.join();printf("DECIDED %zu lines, %lld with splits\n",L.size(),(ll)hits);return 0;}
int main(int ac,char**v){if(ac==7&&!strcmp(v[1],"open"))return decide(ac,v);if(ac<6){fprintf(stderr,"see the header\n");return 2;}n=FN=atoi(v[1]);SYM=getenv("SYM")&&atoi(getenv("SYM"));if(getenv("OPENM"))OPENM=atoi(getenv("OPENM"));if(getenv("OPEN")){if(SYM)return 2;OF=fopen(getenv("OPEN"),"w");if(!OF)return 2;}if(SYM){if(n&1)return 2;n/=2;}int T=atoi(v[2]);int m=0,pts=0;
 {stringstream s(v[3]);string t;while(s>>t){int a,b;if(sscanf(t.c_str(),"any%d",&a)==1){anyq=true;m=a;continue;}if(anyq||sscanf(t.c_str(),"%dx%d",&a,&b)!=2)return 2;for(int z:size_)if(z==a)return 2;size_.push_back(a);cnt_.push_back(b);m+=b;pts+=a*b;}}K=size_.size();off_.assign(K,0);
 {stringstream s(v[4]);string t;int al=0;while(s>>t){int a,b;if(anyq){if(sscanf(t.c_str(),"a:%d",&b)==1){al=b;continue;}a=atoi(t.c_str());size_.push_back(a);cnt_.push_back(0);off_.push_back(al*(a-14));alpha=al;continue;}if(sscanf(t.c_str(),"%d:%d",&a,&b)!=2)return 2;for(int i=0;i<K;i++)if(size_[i]==a)off_[i]=b;}}
 K=size_.size();if(anyq){pts=n;if(alpha<=0||!K)return 2;smax=*max_element(size_.begin(),size_.end());for(int i=1;i<K;i++)if(size_[i]!=size_[i-1]-1){fprintf(stderr,"list the sizes downwards without gaps\n");return 2;}
  static const int GL[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246,283};if(smax<19&&GL[smax+1]<=FN-1){fprintf(stderr,"a set of %d points fits\n",smax+1);return 2;}}
 if(n<4||n>192||K<1||K>8||m<(SYM?3:4)||m>22){fprintf(stderr,"out of range\n");return 2;}
 if(pts!=n){fprintf(stderr,"the sizes add up to %d\n",pts);return 2;}if(ac>7){R=atoll(v[6]);Rr=atoll(v[7]);}ll lo=ac>9?atoll(v[8]):0,hi=ac>9?atoll(v[9]):LLONG_MAX;
 int half=max(1,(FN-1)/2);for(int x=1;x<=n;x++)Wt+=w[x]=U42[(int)floor(min(x-1,FN-x)*40.0/half+0.5)];int A=Wt;for(int i=0;i<K;i++)A-=cnt_[i]*off_[i];if(anyq)A-=alpha*(n-14*m);
 // the lists are sorted by cost, so they are merged by key while they are read (27 bytes a set in memory)
 LIM=30000;struct Src{FILE*p;vector<M3>b=vector<M3>(1<<16);size_t i=0,k=0;M3 z;int key;bool ok;vector<array<u,2>>b2;};vector<unique_ptr<Src>> sr;size_t tot=0;
 auto cost=[&](const M3&z){int c=0;for(int q=0;q<3;q++)for(u t=z.w[q];t;t&=t-1)c+=w[q*64+__builtin_ctzll(t)+1];return c;};
 for(int i=0;i<K;i++){string f=string(v[5])+"."+to_string(size_[i]);ll all=0;int cap=0;ifstream q(f+".cap");auto S=make_unique<Src>();S->p=fopen((f+".bin").c_str(),"rb");if(!(q>>cap>>all)||!S->p){fprintf(stderr,"no list %s\n",f.c_str());return 2;}
  fseeko(S->p,0,SEEK_END);ll N=ftello(S->p)/(SYM?16:24);fseeko(S->p,0,SEEK_SET);
  bool complete=N==all;if(!complete)LIM=min(LIM,cap-off_[i]);printf("%d-sets: %lld of %lld in the list, cost <= %d%s\n",size_[i],N,all,cap,complete?" (complete)":"");tot+=N;sr.push_back(move(S));}
 if(anyq&&size_[K-1]>1)LIM=min(LIM,(14-(size_[K-1]-1))*alpha-1); // every size below the listed ones has a larger key
 auto next=[&](int i){Src&S=*sr[i];if(S.i==S.k){if(SYM){S.b2.resize(S.b.size());S.k=fread(S.b2.data(),16,S.b.size(),S.p);for(size_t j=0;j<S.k;j++)S.b[j]={{S.b2[j][0],S.b2[j][1],0}};}else S.k=fread(S.b.data(),24,S.b.size(),S.p);S.i=0;}S.ok=S.i<S.k;if(S.ok){S.z=S.b[S.i++];int o=S.key;S.key=cost(S.z)-off_[i];if(S.key<o){fprintf(stderr,"list %d is not sorted\n",size_[i]);exit(2);}}};
 G.nw=3;for(int q=0;q<3;q++)G.w[q].reserve(tot);G.key.reserve(tot);G.sz.reserve(tot);for(int i=0;i<K;i++){sr[i]->key=-30000;next(i);}
 for(;;){int j=-1;for(int i=0;i<K;i++)if(sr[i]->ok&&(j<0||sr[i]->key<sr[j]->key))j=i;if(j<0||sr[j]->key>LIM)break;const M3 z=sr[j]->z;for(int q=0;q<3;q++)G.w[q].push_back(z.w[q]);G.key.push_back(sr[j]->key);G.sz.push_back(j);do next(j);while(SYM&&sr[j]->ok&&!memcmp(&sr[j]->z,&z,24)); /* the same pairs with other points: once */ }
 for(auto&S:sr)fclose(S->p);sr.clear();G.k=G.key.size();
 int cap=Th::fdiv(A,m);ll N1=upper_bound(G.key.begin(),G.key.end(),(short)max(-32000,min(cap,32000)))-G.key.begin();hi=min(hi,N1);
 printf("[%d] %s offsets %s: key total %d, first key <= %d, lists complete to key %d (%zu sets), %lld first classes, tasks %lld..%lld, sample %lld/%lld\n",n,v[3],v[4],A,cap,LIM,G.k,N1,lo,hi,Rr,R);fflush(stdout);
 if(cap>LIM){puts("the list is too short for the first class");return 1;}
 u F[3];for(int q=0;q<3;q++){int k=max(0,min(64,n-q*64));F[q]=k==64?~0ull:(1ull<<k)-1;}
 atomic<ll>nx{lo};auto t0=chrono::steady_clock::now();vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([&]{Th*x=new Th;for(int i=0;i<K;i++)x->quota[i]=cnt_[i];x->L[0].nw=3;
  for(;;){ll i=nx++;if(i>=hi)break;M3 a={{G.w[0][i],G.w[1][i],G.w[2][i]}},b=mir(a);if(!SYM&&less3(b,a))continue;x->root=i;size_t src=lower_bound(G.key.begin(),G.key.end(),G.key[i])-G.key.begin();x->step(0,m,A,F,G,i,src);}
  for(int i=0;i<24;i++){lev[i]+=x->cl[i];remn[i]+=x->cm[i];}rd+=x->cr;tests+=x->ct;remn_nd+=x->rs.nd;delete x;});for(auto&t:th)t.join();
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();ll nd=0;printf("nodes");for(int i=0;i<m;i++){printf(" %d:%lld",i+1,(ll)lev[i]);nd+=lev[i];}printf("\nremainders");for(int i=0;i<24;i++)if(remn[i])printf(" %d classes:%lld",i,(ll)remn[i]);
 set<string>S;for(auto&s:out){vector<string>c;string t;stringstream q(s);string cur;while(q>>t){if(t=="|"){if(cur.size())c.push_back(cur);cur="";}else cur+=(cur.size()?" ":"")+t;}c.push_back(cur);auto norm=[&](vector<string>c){sort(c.begin(),c.end());string r;for(auto&x:c)r+="| "+x+" ";return r;};vector<string>d;for(auto&x:c){stringstream q(x);vector<int>p;int y;while(q>>y)p.push_back(n+1-y);sort(p.begin(),p.end());string r;for(int y:p)r+=(r.size()?" ":"")+to_string(y);d.push_back(r);}S.insert(SYM?norm(c):min(norm(c),norm(d)));}
 printf(" (%lld steps)\nsum %.4g nodes, %.4g entries read, %lld last tests, %.1f s wall x %d threads, %.3g nodes/s/thread\nRESULT %s, %zu splits up to reflection\n",(ll)remn_nd,(double)nd,(double)rd,(ll)tests,sec,T,nd/sec/T,R>1||lo>0||hi<N1?"PART":"COMPLETE",S.size());if(OF){fclose(OF);printf("OPEN %lld nodes not decided, see the file\n",(ll)opened);}if(SYM){ll sum=0;for(auto&s:S){ll z=1;stringstream q(s+"|");string t;vector<int>p;while(q>>t){if(t[0]=='|'){if(p.size()){int x[192];u d[3]={0,0,0};z*=sides(p.data(),p.size(),true,0,x,d);}p.clear();}else p.push_back(stoi(t)-1);}sum+=z;}printf("SYMMETRIC %zu partitions of the pairs, %lld splits\n",S.size(),sum);}for(auto&s:S)printf("SPLIT %s\n",s.c_str());}
