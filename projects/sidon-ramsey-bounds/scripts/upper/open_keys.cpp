// open_keys.cpp -- decides the nodes that excl.cpp left open, with the keys: do the points split into q Sidon sets whose keys sum to left?
// Line: "q left | x1 x2 ..". left is redundant (cost of the points + D*(M*q - points)); it is checked.
// One of the q sets has a key of at most left/q; every set with such a key is tried as the next class, in order of the keys. The lists have the format
// and meaning of excl.cpp, normally with higher limits than there, and are complete up to the key CL. If left/q > CL, either the next class is
// listed, or all q keys are above CL and so in a narrow window; then all Sidon sets with such a key that contain the middle point are made
// on the spot (window()). Without lists CL = -1 and everything is made on the spot.
// BIG="B K1 rulers K2 rulers .." (environment, optional): all rulers with more than B marks (format of open_rulers.cpp); if none fits into the points of a line,
// all its classes have at most B points.
// usage: open_keys n M D threads file maxsets [list..]   WT = weights as in excl.cpp   maxsets: 0 = no limit, -1 = lists only
// output: SPLIT lines, counts, RESULT; the undecided lines go to file.und; with maxsets = -1 not the lines
// but what is left of them after the listed sets: a line has no split if none of its remainders has one. TIMES=1: also the answer and the time of every line
#include <bits/stdc++.h>
using namespace std;typedef unsigned __int128 m128;typedef long long ll;
static int n,M,D,wt[257],CL=-1;struct Rec{array<uint64_t,4> m;int key,sz;};static vector<Rec> LS;static vector<array<uint64_t,4>> BG;static int BB; // BG: all Sidon sets of [n] with more than BB points
struct Cand{m128 m;int key;};
static inline int pc(m128 x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static inline int top(m128 x){return (uint64_t)(x>>64)?127-__builtin_clzll((uint64_t)(x>>64)):63-__builtin_clzll((uint64_t)x);}
static inline int lo(m128 x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
// The lists are sorted by the three least points; IX[a][b][c] = first set with least points a, b, c. So only sets whose three least points are among
// the points of a line are looked at.
static vector<uint32_t> IX;static inline size_t ix(int a,int b,int c){return ((size_t)a*(n+1)+b)*(n+1)+c;}
static size_t head(const Rec&r){int q[3]={0,0,0},c=0;for(int w=0;w<4&&c<3;w++)for(uint64_t f=r.m[w];f&&c<3;f&=f-1)q[c++]=w*64+__builtin_ctzll(f);return ix(q[0],q[1],q[2]);}
static void index(){if(LS.size()>=UINT32_MAX)exit(2);const size_t Z=(size_t)(n+1)*(n+1)*(n+1);IX.assign(Z+1,0);vector<uint32_t> h(LS.size());for(size_t i=0;i<LS.size();i++){if(LS[i].sz<3){fprintf(stderr,"set too small\n");exit(2);}IX[(h[i]=head(LS[i]))+1]++;}
 for(size_t i=0;i<Z;i++)IX[i+1]+=IX[i];vector<uint32_t> at(IX.begin(),IX.end()-1);vector<Rec> o(LS.size());for(size_t i=0;i<LS.size();i++)o[at[h[i]]++]=LS[i];LS.swap(o);}
struct S{int N,p[128],w[128];ll sets,made,lim;bool over;vector<m128> sol; // points numbered from the middle outwards
 bool sidon(m128 F){bitset<257>d;int q[128],c=0;for(;F;F&=F-1){const int x=p[lo(F)];for(int i=0;i<c;i++){const int e=abs(x-q[i]);if(d[e])return false;d[e]=1;}q[c++]=x;}return true;}
 int at[257],B; // B: no Sidon set inside the points of the line has more points
 m128 at2[128][256],mid[128][128]; // at2[v][d]: the points at distance d from v; mid[v][w]: the point half way
 void tables(){memset(at2,0,sizeof at2);memset(mid,0,sizeof mid);for(int v=0;v<N;v++)for(int w=0;w<N;w++)if(v!=w){at2[v][abs(p[v]-p[w])]|=(m128)1<<w;const int m=p[v]+p[w];if(m%2==0&&at[m/2]>=0)mid[v][w]=(m128)1<<at[m/2];}}
 // all Sidon sets of size s made of z[0..c-1] (numbers of points) and s - c points of C, in the order of the numbers. C: the later points that fit;
 // d[0..e-1]: the differences so far. A point does not fit if a difference to a member is known already, or two of its differences agree.
 // lo_, hi_: the cost of the other s - c points must lie between them. The weights do not decrease with the numbers, so the least and the greatest
 // cost of s - c points of C are those of its first and last ones.
 template<class T>bool grow(int s,m128 A,m128 C,int*z,int c,int*d,int e,int lo_,int hi_,T&f){
  if(c==s)return f(A);
  while(pc(C)>=s-c){{int a=0,b=0;m128 y=C;for(int i=c;i<s;i++,y&=y-1)a+=w[lo(y)];if(a>hi_)return false;y=C;for(int i=c;i<s;i++){const int h=top(y);b+=w[h];y^=(m128)1<<h;}if(b<lo_)return false;}
   const int v=lo(C);C&=C-1;m128 E=0;
   if(c+1<s){for(int h=0;h<e;h++)E|=at2[v][d[h]];
    for(int a=0;a<c;a++){const int g=abs(p[v]-p[z[a]]);d[e+a]=g;E|=mid[v][z[a]]|at2[v][g];for(int b=0;b<c;b++)E|=at2[z[b]][g];}}
   E=C&~E;z[c]=v;if(pc(E)>=s-c-1&&grow(s,A|(m128)1<<v,E,z,c+1,d,e+c,lo_-w[v],hi_-w[v],f))return true;}
  return false;}
 vector<string> rest; vector<Cand> cd; // the listed sets inside the points of the line, by key
 bool go(m128 F,int q,ll left,int least){if(pc(F)>q*M)return false;if(q==1){if(!sidon(F))return false;sol.push_back(F);return true;}
  const int t=left/q;if(t<least)return false;
  if(t<=CL){for(const Cand&a:cd){if(a.key>t)break;if(a.key<least||(a.m&~F))continue;sets++;sol.push_back(a.m);if(go(F&~a.m,q-1,left-a.key,a.key))return true;sol.pop_back();}return false;}
  if(lim<0){over=true;string o=to_string(q)+" "+to_string(left)+" |";for(m128 y=F;y;y&=y-1)o+=" "+to_string(p[lo(y)]);rest.push_back(o);return false;}// t > CL. Either the next class is a listed one, or all q classes have keys above CL; then no key is above left - (q-1)*(CL+1).
  for(const Cand&a:cd){if(a.key<least||(a.m&~F))continue;sets++;sol.push_back(a.m);if(go(F&~a.m,q-1,left-a.key,a.key))return true;sol.pop_back();if(over)return false;}
  return window(F,q,left);}
 // all q classes have keys above CL: then the class of the middle point has a key from CL+1 to left - (q-1)*(CL+1), and at least points - (q-1)*B points
 bool window(m128 F,int q,ll left){const int r=pc(F);if(r>q*B)return false;if(q==1){if(!sidon(F))return false;sol.push_back(F);return true;}
  const int tk=min<ll>(left-(ll)(q-1)*(CL+1),1<<28);if(tk<=CL)return false;int x=-1;for(m128 y=F;y;y&=y-1){const int v=lo(y);if(x<0||abs(2*p[v]-n-1)<abs(2*p[x]-n-1))x=v;}
  for(int s=min(B,r);s>=max(1,r-(q-1)*B)&&D*(M-s)<=tk;s--){int z[32],d[400];z[0]=x;
   auto g=[&](m128 A){int key=D*(M-s);for(m128 y=A;y;y&=y-1)key+=w[lo(y)];if(key<=CL||key>tk)return false;if(++made>lim&&lim){over=true;return false;}
    sol.push_back(A);if(window(F&~A,q-1,left-key))return true;sol.pop_back();return over;};
   if(grow(s,(m128)1<<x,F&~((m128)1<<x),z,1,d,0,CL+1-D*(M-s)-w[x],tk-D*(M-s)-w[x],g))return !over;}
  return false;}};
static const bool TM=getenv("TIMES");
int main(int c,char**v){if(c<7)return 2;n=atoi(v[1]);M=atoi(v[2]);D=atoi(v[3]);const int T=atoi(v[4]);const ll lim=atoll(v[6]);const char*e=getenv("WT");if(!e||n>256||M>30){fprintf(stderr,"WT missing or bad size\n");return 2;}
 {int W[42],i=0;stringstream q(e);string z;while(i<42&&getline(q,z,','))W[i++]=stoi(z);if(i!=42)return 2;const int half=max(1,(n-1)/2);for(int x=1;x<=n;x++)wt[x]=W[(int)floor(min(x-1,n-x)*40.0/half+.5)];}
 if(c>7){map<int,int>lm;for(int i=7;i<c;i++){FILE*f=fopen(v[i],"rb");unsigned char h[32];if(!f||fread(h,1,32,f)!=32||memcmp(h,"SID2",4)||h[5]!=n||h[4]>M||lm.count(h[4])){fprintf(stderr,"bad list %s\n",v[i]);return 2;}
   const int K=h[4],C=h[6]|h[7]<<8;uint64_t N;memcpy(&N,h+8,8);lm[K]=C;unsigned char r[32];for(uint64_t j=0;j<N;j++){if(fread(r,1,32,f)!=32){fprintf(stderr,"short list %s\n",v[i]);return 2;}Rec a{{0,0,0,0},0,K};int cost=0;
    for(int x=0;x<K;x++){const int y=r[2+x];if(y<1||y>n||(x&&y<=r[1+x])){fprintf(stderr,"bad set\n");return 2;}a.m[y>>6]|=1ull<<(y&63);cost+=wt[y];}if(cost>C||cost!=(r[0]|r[1]<<8)){fprintf(stderr,"bad cost, other weights?\n");return 2;}a.key=cost+D*(M-K);LS.push_back(a);}
   if(fgetc(f)!=EOF){fprintf(stderr,"long list\n");return 2;}fclose(f);}
  int s=M;CL=1<<29;for(;lm.count(s);s--)CL=min(CL,lm[s]+D*(M-s));if((int)lm.size()!=M-s){fprintf(stderr,"a size is missing\n");return 2;}CL=min(CL,D*(M-s)-1);
  index();printf("lists: %zu sets, complete to key %d\n",LS.size(),CL);}
 if(const char*e=getenv("BIG")){stringstream q(e);q>>BB;int K;string f;while(q>>K>>f){ifstream h(f,ios::binary);string d((istreambuf_iterator<char>(h)),{});if(!h||d.empty()||d.size()%K||K<=BB){fprintf(stderr,"bad BIG\n");return 2;}
   for(size_t j=0;j<d.size();j+=K){const unsigned char*r=(const unsigned char*)&d[j];for(int o=1;o+r[K-1]<=n;o++){array<uint64_t,4>m={0,0,0,0},w=m;for(int a=0;a<K;a++){const int x=o+r[a],y=o+r[K-1]-r[a];m[x>>6]|=1ull<<(x&63);w[y>>6]|=1ull<<(y&63);}BG.push_back(m);BG.push_back(w);}}}
  printf("big sets: %zu\n",BG.size());}
 ifstream in(v[5]);if(!in)return 2;ofstream UN(string(v[5])+".und");vector<string>L;string l;while(getline(in,l))L.push_back(l);atomic<size_t>nx{0};mutex mu;map<int,array<ll,3>>R;ll N=0;vector<thread>th;
 for(int i=0;i<T;i++)th.emplace_back([&]{unique_ptr<S> zp(new S);S&z=*zp;z.lim=lim;for(;;){const size_t j=nx++;if(j>=L.size())break;const auto t0=chrono::steady_clock::now();stringstream s(L[j]);int q;ll left;string b;s>>q>>left>>b;vector<int>P;int x;while(s>>x)P.push_back(x);
   ll W=0;for(int y:P)W+=wt[y];if(b!="|"||P.size()>128||W+(ll)D*(M*q-(ll)P.size())!=left){fprintf(stderr,"bad line %zu\n",j+1);exit(3);}
   sort(P.begin(),P.end(),[](int a,int b){const int x=abs(2*a-n-1),y=abs(2*b-n-1);return x!=y?x<y:a<b;});for(size_t i=1;i<P.size();i++)if(wt[P[i]]<wt[P[i-1]]){fprintf(stderr,"weights must not decrease away from the middle\n");exit(3);}z.N=P.size();for(int i=0;i<z.N;i++)z.p[i]=P[i],z.w[i]=wt[P[i]];z.sets=z.made=0;memset(z.at,-1,sizeof z.at);for(int i=0;i<z.N;i++)z.at[z.p[i]]=i;z.tables();z.over=false;z.sol.clear();
   z.cd.clear();z.rest.clear();if(CL>=0){array<uint64_t,4>no={~0ull,~0ull,~0ull,~0ull};int*at=z.at;for(int i=0;i<z.N;i++)no[z.p[i]>>6]&=~(1ull<<(z.p[i]&63));
    int o[128];copy(z.p,z.p+z.N,o);sort(o,o+z.N);for(int e=0;e<z.N;e++)for(int f=e+1;f<z.N;f++)for(int g=f+1;g<z.N;g++){const size_t t=ix(o[e],o[f],o[g]);for(uint32_t k=IX[t];k<IX[t+1];k++){const Rec&a=LS[k];
     if(!((a.m[0]&no[0])|(a.m[1]&no[1])|(a.m[2]&no[2])|(a.m[3]&no[3]))){Cand y{0,a.key};for(int w=0;w<4;w++)for(uint64_t f=a.m[w];f;f&=f-1)y.m|=(m128)1<<at[w*64+__builtin_ctzll(f)];z.cd.push_back(y);}}}
    sort(z.cd.begin(),z.cd.end(),[](const Cand&a,const Cand&b){return a.key!=b.key?a.key<b.key:a.m<b.m;});}
   z.B=M;if(!BG.empty()){z.B=BB;array<uint64_t,4>no={~0ull,~0ull,~0ull,~0ull};for(int i=0;i<z.N;i++)no[z.p[i]>>6]&=~(1ull<<(z.p[i]&63));for(auto&a:BG)if(!((a[0]&no[0])|(a[1]&no[1])|(a[2]&no[2])|(a[3]&no[3]))){z.B=M;break;}}
   const m128 F=z.N==128?~(m128)0:((m128)1<<z.N)-1;const int r=z.go(F,q,left,0)?1:z.over?2:0;lock_guard<mutex>g(mu);R[q][r]++;N+=z.sets+z.made;if(TM){printf("LINE %zu q %d points %d result %s seconds %.2f sets %lld made %lld\n",j+1,q,z.N,r==1?"yes":r?"undecided":"no",chrono::duration<double>(chrono::steady_clock::now()-t0).count(),z.sets,z.made);fflush(stdout);}
   if(r==1){printf("SPLIT line %zu",j+1);for(m128 A:z.sol){vector<int>o;for(;A;A&=A-1)o.push_back(z.p[lo(A)]);sort(o.begin(),o.end());printf(" |");for(int y:o)printf(" %d",y);}puts("");fflush(stdout);}if(r==2){if(lim<0)for(auto&o:z.rest)UN<<o<<"\n";else UN<<L[j]<<"\n";}}});
 for(auto&t:th)t.join();for(auto&a:R)printf("q %d: no %lld, yes %lld, undecided %lld\n",a.first,a.second[0],a.second[1],a.second[2]);UN.close();if(!UN){perror("und");return 3;}printf("RESULT lines %zu sets %lld\n",L.size(),N);}
