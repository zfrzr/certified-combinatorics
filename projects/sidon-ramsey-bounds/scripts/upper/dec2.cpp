// dec2.cpp -- decides the open cases of a search again, with the classes of ex2.cpp and longer lists: line "q left | points", do the points split into q
// Sidon sets with key sum left? The listed sets inside the points are found by their two least points. A case that comes to left/q > KNOWN again, at
// the start or below, goes to the file "rest" (what is left of it); all other cases are decided.
// usage: WT=42 weights dec2 n M D cases rest THREADS lists.sid2..
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;typedef uint64_t u;typedef long long ll;
struct P4{u a[4];bool operator==(const P4&o)const{return !memcmp(a,o.a,32);}bool operator<(const P4&o)const{for(int i=3;i>=0;i--)if(a[i]!=o.a[i])return a[i]<o.a[i];return false;}};
static int n,M,D,KNOWN;static thread_local int k;static ll U;static P4 ALL;static FILE*OP;static mutex mx;static atomic<ll> found{0};
static int pop(const P4&p){return __builtin_popcountll(p.a[0])+__builtin_popcountll(p.a[1])+__builtin_popcountll(p.a[2])+__builtin_popcountll(p.a[3]);}
static P4 cut(const P4&p,const P4&q){P4 r;for(int i=0;i<4;i++)r.a[i]=p.a[i]&~q.a[i];return r;}
static int points(const P4&p,int*o){int c=0;for(int i=0;i<4;i++)for(u b=p.a[i];b;b&=b-1)o[c++]=64*i+__builtin_ctzll(b)+1;return c;}
static bool golomb(const P4&p){int x[256];const int c=points(p,x);if(c>40)return false;bitset<256> d;for(int i=0;i<c;i++)for(int j=0;j<i;j++){if(d[x[i]-x[j]])return false;d[x[i]-x[j]]=1;}return true;}
struct Stage{vector<u> m[4];vector<unsigned> kz;size_t c=0;int upto=-1;P4 cov; // kz = key*32 + size
 void room(size_t x){x+=8;if(kz.size()<x){x+=x/2;for(auto&v:m)v.resize(x);kz.resize(x);}}
 P4 at(size_t i)const{return{{m[0][i],m[1][i],m[2][i],m[3][i]}};}
 size_t end(int key,size_t from=0)const{return lower_bound(kz.begin()+from,kz.begin()+c,(unsigned)(key+1)*32)-kz.begin();}
 void clear(){c=0;upto=-1;cov={{0,0,0,0}};}
 void take(const Stage&s,size_t i,size_t e,const P4&p){if(e<=i)return;room(c+e-i);size_t w=c;
#ifdef __AVX512F__
  __m512i q[4],o[4];for(int j=0;j<4;j++)q[j]=_mm512_set1_epi64(p.a[j]),o[j]=_mm512_setzero_si512();
  for(;i<e;i+=8){__mmask8 ok=e-i>=8?255:(1<<(e-i))-1;__m512i x[4];for(int j=0;j<4;j++){x[j]=_mm512_loadu_si512(&s.m[j][i]);ok=_mm512_mask_testn_epi64_mask(ok,x[j],q[j]);}if(!ok)continue;
   for(int j=0;j<4;j++){const __m512i y=_mm512_maskz_compress_epi64(ok,x[j]);o[j]=_mm512_or_si512(o[j],y);_mm512_storeu_si512(&m[j][w],y);}
   _mm256_storeu_si256((__m256i*)&kz[w],_mm512_castsi512_si256(_mm512_maskz_compress_epi32(ok,_mm512_castsi256_si512(_mm256_loadu_si256((const __m256i*)&s.kz[i])))));w+=__builtin_popcount(ok);}
  for(int j=0;j<4;j++)cov.a[j]|=_mm512_reduce_or_epi64(o[j]);
#else
  for(;i<e;i++){const u a=s.m[0][i],b=s.m[1][i],d=s.m[2][i],f=s.m[3][i];const bool ok=!((a&p.a[0])|(b&p.a[1])|(d&p.a[2])|(f&p.a[3]));m[0][w]=a;m[1][w]=b;m[2][w]=d;m[3][w]=f;kz[w]=s.kz[i];w+=ok;const u z=-(u)ok;cov.a[0]|=a&z;cov.a[1]|=b&z;cov.a[2]|=d&z;cov.a[3]|=f&z;}
#endif
  c=w;}};
static vector<P4> TP;static vector<unsigned> TK,AT; // all sets by their two least points a, b: AT[a*n+b]..
#ifndef BUND
#define BUND 1
#endif
struct Run{Stage st[24];size_t ix[24];P4 cl[24];ll nodes[24]={0},opens=0,wins=0;int slack=4;
 Stage&S(int d){return st[d];}
 void reach(int d,int key){Stage&s=S(d);if(s.upto>=key)return;reach(d-1,key);const Stage&a=S(d-1);size_t i=ix[d-1]+1;if(s.upto>=0)i=max(i,a.end(s.upto));s.take(a,i,a.end(key),cl[d-1]);s.upto=key;}
 void win(int c){wins++;lock_guard<mutex>g(mx);if(found++<20){printf("SPLIT");for(int i=0;i<c;i++){int x[256];const int m=points(cl[i],x);printf(" |");for(int j=0;j<m;j++)printf(" %d",x[j]);}puts("");fflush(stdout);}}
 // (3): the first e sets of s, all others have a key above s.upto. A bundle = the sets through the point that covers most of the sets left.
 bool costly(const Stage&s,size_t e,int q,ll left){ // e <= BUND
  const unsigned rest=s.upto+1;unsigned lo[BUND];u alive=e==64?~0ull:(1ull<<e)-1;(void)lo;ll sum=0;
  for(int b=0;b<q;b++){if(!alive)return sum+(ll)(q-b)*rest>left;const int f=__builtin_ctzll(alive);const ll kf=s.kz[f]>>5;if(sum+(q-b)*kf>left)return true;
   // the first set left opens the bundle: of its points the one that lies in most other sets
   u best=1ull<<f;int bc=0;for(int w=0;w<4;w++)for(u y=s.m[w][f];y;y&=y-1){const u bit=y&-y;u in=0;for(u z=alive;z;z&=z-1){const int i=__builtin_ctzll(z);in|=(u)((s.m[w][i]&bit)!=0)<<i;}const int c=__builtin_popcountll(in);if(c>bc)bc=c,best=in;}
   sum+=kf;alive&=~best;}
  return sum>left;}
 // classes 0..d-1 are taken, q are missing
 void go(int d,const P4&fr,int r,ll left){const int q=k-d;const ll t=left/q;
  if(t>KNOWN){opens++;int x[256];const int c=points(fr,x);string o=to_string(q)+" "+to_string(left)+" |";for(int i=0;i<c;i++)o+=" "+to_string(x[i]);o+="\n";lock_guard<mutex>g(mx);fputs(o.c_str(),OP);return;}
  Stage&s=S(d);s.clear();reach(d,q>2?min<ll>(KNOWN,t+slack):t);if(!s.c)return;int lim=t;
  {const P4 b=cut(fr,s.cov);const int c=pop(b);if(c){int p=(c+M-1)/M;if(p==1&&c>2&&!golomb(b))p=2;if(p>=q)return;lim=min<ll>(lim,(left-(ll)p*(s.upto+1))/(q-p));}}
  size_t e=s.end(lim);if(!e)return;if(q>2&&s.c<=BUND&&costly(s,s.c,q,left))return;
  for(size_t i=0;i<e;i++){const unsigned kz=s.kz[i];const int z=kz&31;const ll l=left-(kz>>5);const int nr=r-z;nodes[d]++;if(nr>(q-1)*M||nr<q-1)continue;
   
   ix[d]=i;cl[d]=s.at(i);const P4 g=cut(fr,cl[d]);
   if(q==2){if(golomb(g)){cl[d+1]=g;win(d+2);}continue;}
   go(d+1,g,nr,l);}}
 // true if a split was found
 bool line(int q,ll left,const P4&fr){k=q;const ll f0=wins;const int r=pop(fr);int x[256];const int c=points(fr,x);vector<pair<unsigned,P4>> v;
  for(int a=0;a<c;a++)for(int b=a+1;b<c;b++){const size_t h=(size_t)(x[a]-1)*n+x[b]-1;for(size_t i=AT[h];i<AT[h+1];i++){const P4&p=TP[i];if(!((p.a[0]&~fr.a[0])|(p.a[1]&~fr.a[1])|(p.a[2]&~fr.a[2])|(p.a[3]&~fr.a[3])))v.push_back({TK[i],p});}}
  sort(v.begin(),v.end(),[](const auto&a,const auto&b){return a.first!=b.first?a.first<b.first:a.second<b.second;});
  Stage&s=st[0];s.clear();s.room(v.size());s.c=v.size();for(size_t i=0;i<v.size();i++){for(int j=0;j<4;j++)s.m[j][i]=v[i].second.a[j];s.kz[i]=v[i].first;}s.upto=KNOWN;
  if(left/q>KNOWN){go(0,fr,r,left);return false;}
  const size_t e=s.end(left/q);for(size_t i=0;i<e;i++){const int z=s.kz[i]&31;const ll l=left-(s.kz[i]>>5);if(r-z>(q-1)*M||r-z<q-1)continue;ix[0]=i;cl[0]=s.at(i);const P4 g=cut(fr,cl[0]);nodes[0]++;
   if(q==2){if(golomb(g)){cl[1]=g;win(2);}continue;}go(1,g,r-z,l);}
  return wins>f0;}
};
int main(int c,char**v){if(c<8||!getenv("WT")){fprintf(stderr,"usage: WT=.. dec2 n M D cases rest THREADS lists..\n");return 2;}n=atoi(v[1]);M=atoi(v[2]);D=atoi(v[3]);const int T=atoi(v[6]);
 if(n>255||M>31||T<1)return 2;vector<int> W;{stringstream s(getenv("WT"));string z;while(getline(s,z,','))W.push_back(stoi(z));if(W.size()!=42)return 2;}
 vector<int> w(n+1);for(int x=1;x<=n;x++){const int d=min(x-1,n-x),h=(n-1)/2;w[x]=W[(80*d+h)/(2*h)];}
 struct R{int key,z;P4 p,lo;bool fl;};vector<R> L;KNOWN=1<<20;int s=M;
 for(int i=7;i<c;i++,s--){FILE*f=fopen(v[i],"rb");unsigned char h[32];if(!f||fread(h,1,32,f)!=32||memcmp(h,"SID2",4)||h[4]!=s||h[5]!=n){fprintf(stderr,"%s: not the list of size %d\n",v[i],s);return 2;}
  const int C=h[6]+256*h[7];KNOWN=min(KNOWN,C+D*(M-s));ll N,g=0;memcpy(&N,h+8,8);unsigned char b[32];while(fread(b,1,32,f)==32){R r;r.p=r.lo={{0,0,0,0}};int q=0;for(int j=0;j<s;j++){const int x=b[2+j];if(x<1||x>n||(j&&x<=b[1+j]))return 3;q+=w[x];r.p.a[(x-1)>>6]|=1ull<<((x-1)&63);r.lo.a[(n-x)>>6]|=1ull<<((n-x)&63);}
   if(q>C||!golomb(r.p)){fprintf(stderr,"bad set\n");return 3;}r.key=q+D*(M-s);r.z=s;r.fl=r.lo<r.p;if(!r.fl)r.lo=r.p;L.push_back(r);g++;}fclose(f);if(g!=N){fprintf(stderr,"short list\n");return 3;}}
 if(s>0)KNOWN=min(KNOWN,D*(M-s)-1);L.erase(remove_if(L.begin(),L.end(),[](const R&r){return r.key>KNOWN;}),L.end());
 auto two=[&](const P4&p){int x[256];points(p,x);return (size_t)(x[0]-1)*n+x[1]-1;};AT.assign((size_t)n*n+1,0);for(auto&r:L)AT[two(r.p)+1]++;for(size_t i=0;i<(size_t)n*n;i++)AT[i+1]+=AT[i];
 {vector<unsigned> q(AT.begin(),AT.end()-1);TP.resize(L.size());TK.resize(L.size());for(auto&r:L){const size_t h=q[two(r.p)]++;TP[h]=r.p;TK[h]=r.key*32+r.z;}}printf("dec2 [%d] M %d D %d known %d sets %zu\n",n,M,D,KNOWN,L.size());fflush(stdout);vector<R>().swap(L);
 struct C{int q;ll left;P4 p;};vector<C> cs;{ifstream f(v[4]);string l;while(getline(f,l)){stringstream s(l);C a;char b;if(!(s>>a.q>>a.left>>b)||b!='|')return 3;a.p={{0,0,0,0}};int x;ll cost=0;int m=0;while(s>>x){if(x<1||x>n)return 3;a.p.a[(x-1)>>6]|=1ull<<((x-1)&63);cost+=w[x];m++;}
   if(cost+(ll)D*(a.q*M-m)!=a.left||a.q<2){fprintf(stderr,"wrong line\n");return 3;}cs.push_back(a);}}
 OP=fopen(v[5],"w");if(!OP)return 3;atomic<size_t> nx{0};ll cn[24][3]={{0}},N=0;vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{Run*r=new Run;ll my[24][3]={{0}};for(;;){const size_t i=nx++;if(i>=cs.size())break;const ll o=r->opens;const bool y=r->line(cs[i].q,cs[i].left,cs[i].p);my[cs[i].q][y?1:r->opens>o?2:0]++;}
   lock_guard<mutex> g(mx);for(int q=0;q<24;q++)for(int j=0;j<3;j++)cn[q][j]+=my[q][j];for(ll x:r->nodes)N+=x;delete r;});for(auto&t:th)t.join();if(fclose(OP))return 3;
 for(int q=0;q<24;q++)if(cn[q][0]+cn[q][1]+cn[q][2])printf("q %d: no %lld yes %lld undecided %lld\n",q,cn[q][0],cn[q][1],cn[q][2]);printf("DONE cases %zu nodes %lld splits %lld\n",cs.size(),N,(ll)found);return 0;}
