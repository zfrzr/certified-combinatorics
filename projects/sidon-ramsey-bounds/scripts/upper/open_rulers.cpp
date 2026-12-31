// open_rulers.cpp -- decides the nodes that excl.cpp left open, without costs and without the lists of excl.cpp.
// Line: "q left | x1 x2 .." (left is ignored). Do the points split into q Sidon sets?
// Input: ALL Sidon sets of [n] with more than B points, as files of Golomb rulers (K bytes per ruler, first mark 0; mirror images and shifts are added).
// Either a class is one of these big sets (tried in the order of their numbers), or all classes have at most B points. Then q*B - points places stay
// free, which is very few: every class has at least B - (q*B - points) points. With 4 or more classes: all Sidon sets of such a size through the
// middle point are tried (sets()). With 3 or fewer: point by point, next the point that fits the fewest classes; empty classes are interchangeable.
// usage: open_rulers n B threads file [K rulers.bin].. ; the K must be B+1, .., largest size of a Sidon set of [n]      output: SPLIT lines, counts, RESULT
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u;typedef long long ll;typedef unsigned __int128 m128;
static int n,B;struct Big{array<u,4> m;};static vector<Big> G;
static inline int pc(m128 x){return __builtin_popcountll((u)x)+__builtin_popcountll((u)(x>>64));}
static inline int lo(m128 x){return (u)x?__builtin_ctzll((u)x):64+__builtin_ctzll((u)(x>>64));}
struct S{int p[128],N,at[257];vector<m128> big,sol;ll nodes=0,bigs=0,made=0;
 struct C{m128 in,bad;int c;bitset<257> d;}; // class: its points, the points it cannot take, size, differences
 bool fill(m128 F,int q,vector<C>&cl){nodes++;if(!F){for(auto&c:cl)sol.push_back(c.in);return true;}
  int cap=0,emp=-1,fit[20];for(int i=0;i<q;i++){if(!cl[i].c&&emp<0)emp=i;fit[i]=min(B-cl[i].c,pc(F&~cl[i].bad));cap+=fit[i];}
  if(cap<pc(F))return false;
  int best=99,bp=-1,bt=-1;for(m128 f=F;f;f&=f-1){const int v=lo(f);int k=0,t=0;for(int i=0;i<q;i++){if(!cl[i].c&&i!=emp)continue;if(fit[i]>0&&!(cl[i].bad>>v&1))k++;else t+=cl[i].c;}
   if(k<best||(k==best&&t>bt)){best=k;bt=t;bp=v;}if(!k)return false;}
  const m128 E=F&~((m128)1<<bp);
  for(int i=0;i<q;i++){if((!cl[i].c&&i!=emp)||fit[i]<=0||(cl[i].bad>>bp&1))continue;const C old=cl[i];C&c=cl[i];
   int z[32],m=0;for(m128 y=c.in;y;y&=y-1)z[m++]=p[lo(y)];for(int a=0;a<m;a++)c.d[abs(p[bp]-z[a])]=1;z[m++]=p[bp];c.in|=(m128)1<<bp;c.c++;
   for(m128 y=E&~c.bad;y;y&=y-1){const int v=lo(y);int g[32];bool ok=true;for(int a=0;a<m&&ok;a++){g[a]=abs(p[v]-z[a]);ok=!c.d[g[a]];for(int b=0;b<a&&ok;b++)ok=g[a]!=g[b];}if(!ok)c.bad|=(m128)1<<v;}
   if(fill(E,q,cl))return true;cl[i]=old;}
  return false;}
 m128 at2[128][256],mid[128][128]; // at2[v][d]: the points at distance d from v; mid[v][w]: the point half way
 void tables(){memset(at2,0,sizeof at2);memset(mid,0,sizeof mid);for(int v=0;v<N;v++)for(int w=0;w<N;w++)if(v!=w){at2[v][abs(p[v]-p[w])]|=(m128)1<<w;const int m=p[v]+p[w];if(m%2==0&&at[m/2]>=0)mid[v][w]=(m128)1<<at[m/2];}}
 // all Sidon sets of size s made of z[0..c-1] (numbers of points) and s - c points of C, in the order of the numbers. C: the later points that fit;
 // d[0..e-1]: the differences so far. A point does not fit if a difference to a member is known already, or two of its differences agree.
 template<class T>bool grow(int s,m128 A,m128 C,int*z,int c,int*d,int e,T&f){nodes++;
  if(c==s)return f(A);
  while(pc(C)>=s-c){const int v=lo(C);C&=C-1;m128 E=0;
   if(c+1<s){for(int h=0;h<e;h++)E|=at2[v][d[h]];
    for(int a=0;a<c;a++){const int g=abs(p[v]-p[z[a]]);d[e+a]=g;E|=mid[v][z[a]]|at2[v][g];for(int b=0;b<c;b++)E|=at2[z[b]][g];}}
   E=C&~E;z[c]=v;if(pc(E)>=s-c-1&&grow(s,A|(m128)1<<v,E,z,c+1,d,e+c,f))return true;}
  return false;}
 bool sets(m128 F,int q){const int slack=q*B-pc(F);if(slack<0)return false;if(!q)return !F;if(q<=3){vector<C> cl(q);return fill(F,q,cl);}
  int x=-1;for(m128 y=F;y;y&=y-1){const int v=lo(y);if(x<0||abs(2*p[v]-n-1)<abs(2*p[x]-n-1))x=v;}
  for(int s=B;s>=max(1,B-slack);s--){int z[32],d[400];z[0]=x;auto f=[&](m128 A){made++;sol.push_back(A);if(sets(F&~A,q-1))return true;sol.pop_back();return false;};
   if(grow(s,(m128)1<<x,F&~((m128)1<<x),z,1,d,0,f))return true;}
  return false;}
 bool go(m128 F,int q,size_t from){ // big sets with numbers >= from may still be used
  for(size_t i=from;q>0&&i<big.size();i++)if(!(big[i]&~F)){bigs++;sol.push_back(big[i]);if(go(F&~big[i],q-1,i+1))return true;sol.pop_back();}
  if(pc(F)>q*B)return false;return sets(F,q);}};
int main(int c,char**v){if(c<5||c%2==0)return 2;n=atoi(v[1]);B=atoi(v[2]);const int T=atoi(v[3]);if(n>255||B>24)return 2;
 for(int i=5;i<c;i+=2){const int K=atoi(v[i]);if(K!=B+1+(i-5)/2){fprintf(stderr,"sizes must be B+1, B+2, ..\n");return 2;}ifstream f(v[i+1],ios::binary);if(!f)return 2;string d((istreambuf_iterator<char>(f)),{});if(d.empty()||d.size()%K)return 2;
  set<array<u,4>> s;for(size_t j=0;j<d.size();j+=K){int r[32];bitset<257> e;for(int a=0;a<K;a++){r[a]=(unsigned char)d[j+a];for(int b=0;b<a;b++){const int g=r[a]-r[b];if(g<=0||e[g]){fprintf(stderr,"not a ruler\n");return 2;}e[g]=1;}}if(r[0])return 2;
   for(int o=1;o+r[K-1]<=n;o++){array<u,4>m={0,0,0,0},w=m;for(int a=0;a<K;a++){const int x=o+r[a],y=o+r[K-1]-r[a];m[x>>6]|=1ull<<(x&63);w[y>>6]|=1ull<<(y&63);}s.insert(m);s.insert(w);}}
  printf("%d points: %zu sets\n",K,s.size());for(auto&m:s)G.push_back({m});}
 ifstream in(v[4]);if(!in)return 2;vector<string>L;string l;while(getline(in,l))L.push_back(l);atomic<size_t>nx{0};mutex mu;map<int,array<ll,2>>R;ll N=0,M=0,Z=0;vector<thread>th;
 for(int i=0;i<T;i++)th.emplace_back([&]{unique_ptr<S> zp(new S);S&z=*zp;for(;;){const size_t j=nx++;if(j>=L.size())break;stringstream s(L[j]);int q;ll left;string b;s>>q>>left>>b;int x;z.N=0;memset(z.at,-1,sizeof z.at);array<u,4>no={~0ull,~0ull,~0ull,~0ull};
   while(s>>x){if(z.N==128||x<1||x>n||b!="|"||q>20){fprintf(stderr,"bad line %zu\n",j+1);exit(3);}z.p[z.N++]=x;no[x>>6]&=~(1ull<<(x&63));}
   sort(z.p,z.p+z.N,[](int a,int b){const int x=abs(2*a-n-1),y=abs(2*b-n-1);return x!=y?x<y:a<b;});
   for(int i=0;i<z.N;i++)z.at[z.p[i]]=i;
   z.tables();z.big.clear();z.sol.clear();for(const Big&a:G)if(!((a.m[0]&no[0])|(a.m[1]&no[1])|(a.m[2]&no[2])|(a.m[3]&no[3]))){m128 y=0;for(int w=0;w<4;w++)for(u f=a.m[w];f;f&=f-1)y|=(m128)1<<z.at[w*64+__builtin_ctzll(f)];z.big.push_back(y);}
   const bool r=z.go(z.N==128?~(m128)0:((m128)1<<z.N)-1,q,0);lock_guard<mutex>g(mu);R[q][r]++;
   if(r){printf("SPLIT line %zu",j+1);for(m128 A:z.sol){printf(" |");for(;A;A&=A-1)printf(" %d",z.p[lo(A)]);}puts("");}}
  lock_guard<mutex>g(mu);N+=z.nodes;M+=z.bigs;Z+=z.made;});
 for(auto&t:th)t.join();
 for(auto&a:R)printf("q %d: no %lld, yes %lld\n",a.first,a.second[0],a.second[1]);
 printf("RESULT lines %zu nodes %lld big sets used %lld others made %lld\n",L.size(),N,M,Z);}
