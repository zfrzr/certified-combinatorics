// gencat n T out K1:cap1 K2:cap2 ... : all Sidon K-subsets of [n] of tent cost <= cap, for several K, both mirror images.
// out.K.bin: records of 24 bytes (points 1..n as bits 0..n-1 of three 64-bit words), sorted by (cost, mask). out.K.txt: complete table "cost count" of all K-subsets. out.K.cap: the cap and the number of all K-subsets (-1: not counted).
// K:capc (letter c after the cap): only the sets of cost <= cap, no table: points are added from the centre outwards, so each later point costs at least as much
//   as the last one, the t-th point is at least G[t]/2 from the centre (t points of a Sidon set span at least G[t]),
//   and of t points at distance >= d one side has at least t/2, so the last of them is at distance >= d + G[ceil(t/2)]. For low caps.
// Ruler search: rulers_fast.cpp (one of each mirror pair of rulers, both written).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
static const int G[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246,283};
struct B{u a,b,c,d;};
static inline B shr1(B x,int s){while(s>=64){x={x.b,x.c,x.d,0};s-=64;} if(!s)return x;int t=64-s;return{x.a>>s|x.b<<t,x.b>>s|x.c<<t,x.c>>s|x.d<<t,x.d>>s};}
static inline B shl1(B x,int s){while(s>=64){x={0,x.a,x.b,x.c};s-=64;} if(!s)return x;int t=64-s;return{x.a<<s,x.b<<s|x.a>>t,x.c<<s|x.b>>t,x.d<<s|x.c>>t};}
static inline B O(B x,B y){return{x.a|y.a,x.b|y.b,x.c|y.c,x.d|y.d};}
static const int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
struct M3{u w[3];bool operator<(const M3&o)const{return w[2]!=o.w[2]?w[2]<o.w[2]:w[1]!=o.w[1]?w[1]<o.w[1]:w[0]<o.w[0];}};
static int w[300],K,L,H,np=20000,Kmax,n;static mutex mu;static vector<vector<M3>> Bk;static vector<long long> HG;static atomic<long long> nextp{0};
struct Run{int part;long long pid=0;int m[20];vector<long long> h=vector<long long>(2101);vector<pair<int,M3>> buf;
void flush(){lock_guard<mutex>g(mu);for(auto&x:buf)Bk[x.first].push_back(x.second);buf.clear();}
void put(const int*r,int S){for(int o=1;o+S<=n;o++){int q=0;for(int i=0;i<K;i++)q+=w[r[i]+o];h[q]++;if(q<=Kmax){M3 z={{0,0,0}};for(int i=0;i<K;i++){int x=r[i]+o-1;z.w[x>>6]|=1ull<<(x&63);}buf.push_back({q,z});}}if(buf.size()>1<<16)flush();}
void out(){int S=m[K-1];if(m[H-1]>=S-m[K-H])return;put(m,S);int r[20];for(int i=0;i<K;i++)r[i]=S-m[K-1-i];put(r,S);}
void go(int i,B list,B dist,B comp){ if(i==min(5,K-2)&&(pid++%np)!=part)return; int pos=m[i-1],r=K-i,mx=L-pos-G[r];
 {int s=0,c=0;const u*w=(const u*)&dist;for(int q=0;q<4&&c<r-1;q++){u f=~w[q];if(!q)f&=~1ull;while(f&&c<r-1){s+=q*64+__builtin_ctzll(f);f&=f-1;c++;}}mx=min(mx,L-pos-s);}
 if(i<H)mx=min(mx,(L-1)/2-G[H-i]-pos); else mx=min(mx,L-pos);
 if(i<=K-H&&i>=H)mx=min(mx,L-m[H-1]-1-pos-(i<K-H?1:0));
 if(mx<1)return; const u*w=(const u*)&comp;
 for(int q=0;q*64<=mx;q++){u f=~w[q];if(!q)f&=~1ull;while(f){int g=q*64+__builtin_ctzll(f);f&=f-1;if(g>mx)return;m[i]=pos+g;if(i+1==K){out();continue;}
  B l=list;l.a|=1;l=shl1(l,g);l.a&=~1ull;B d=O(dist,l);go(i+1,l,d,O(shr1(comp,g),d));}}}
};
struct Cheap{static vector<int> ord;static int tail[21][192],lim[21][2102];static M3 in[193]; // tail[k][i]: least cost of points k+1..K if point k+1 is ord[i]; lim[k][b]: number of i with tail[k][i] <= b; in[i]: ord[0..i-1]
 struct S{M3 bad,D,R;}; // bad: points that repeat a difference; D: bit d for each difference d, R: bit 191-d
 int p[20];M3 P={{0,0,0}};vector<pair<int,M3>> buf;
 void flush(){lock_guard<mutex>g(mu);for(auto&x:buf)Bk[x.first].push_back(x.second);buf.clear();}
 static void up(M3&o,const M3&a,int s){int q=s>>6,r=s&63;if(!r){for(int i=2;i>=q;i--)o.w[i]|=a.w[i-q];return;}for(int i=2;i>q;i--)o.w[i]|=a.w[i-q]<<r|a.w[i-q-1]>>(64-r);o.w[q]|=a.w[0]<<r;}
 static void dn(M3&o,const M3&a,int s){int q=s>>6,r=s&63;if(!r){for(int i=0;i+q<3;i++)o.w[i]|=a.w[i+q];return;}for(int i=0;i+q<2;i++)o.w[i]|=a.w[i+q]>>r|a.w[i+q+1]<<(64-r);o.w[2-q]|=a.w[2]>>r;}
 static void set(M3&o,int b){o.w[b>>6]|=1ull<<(b&63);}
 S add(int k,int x,const S&s){S z=s;M3 D={{0,0,0}},R=D;for(int i=0;i<k;i++){int d=abs(x-p[i]);set(D,d);set(R,191-d);if(!((x+p[i])&1))set(z.bad,(x+p[i])/2);}
  for(int q=0;q<3;q++){z.D.w[q]|=D.w[q];z.R.w[q]|=R.w[q];}for(int i=0;i<k;i++){up(z.bad,D,p[i]);dn(z.bad,R,191-p[i]);}up(z.bad,z.D,x);dn(z.bad,z.R,191-x);p[k]=x;return z;}
 void go(int k,int from,int cost,const S&s){int e=lim[k][Kmax-cost];if(e<=from)return;M3 c;int cnt=0;for(int q=0;q<3;q++)cnt+=__builtin_popcountll(c.w[q]=in[e].w[q]&~in[from].w[q]&~s.bad.w[q]);
  if(k==K-1){for(int q=0;q<3;q++)for(u t=c.w[q];t;t&=t-1){int x=q*64+__builtin_ctzll(t);M3 z=P;set(z,x);buf.push_back({cost+w[x+1],z});}if(buf.size()>=4096)flush();return;}
  if(!cnt)return;for(int q=0;q<3;q++)for(u t=c.w[q];t;t&=t-1){int x=q*64+__builtin_ctzll(t);S z=add(k,x,s);M3 o=P;set(P,x);go(k+1,pos[x]+1,cost+w[x+1],z);P=o;}}
 static int pos[192];};
vector<int> Cheap::ord;int Cheap::tail[21][192],Cheap::lim[21][2102],Cheap::pos[192];M3 Cheap::in[193];
int main(int c,char**v){if(c<5){fprintf(stderr,"usage: gencat n threads out K:cap ...\n");return 2;}n=atoi(v[1]);int T=atoi(v[2]);L=n-1;if(n<4||n>192||T<1)return 2;
 int half=max(1,(n-1)/2);for(int x=1;x<=n;x++)w[x]=U42[(int)floor(min(x-1,n-x)*40.0/half+0.5)];
 for(int a=4;a<c;a++){bool cut=v[a][strlen(v[a])-1]=='c';if(sscanf(v[a],"%d:%d",&K,&Kmax)!=2||K<4||K>20||Kmax<0)return 2;Kmax=min(Kmax,2100);H=K/2;Bk.assign(Kmax+1,{});HG.assign(2101,0);nextp=0;
  vector<thread>th;if(cut){typedef Cheap Q;Q::ord.clear();for(int x=0;x<n;x++)Q::ord.push_back(x);stable_sort(Q::ord.begin(),Q::ord.end(),[](int x,int y){return abs(2*x-n+1)<abs(2*y-n+1);});
   Q::in[0]={{0,0,0}};for(int i=0;i<n;i++){Q::pos[Q::ord[i]]=i;Q::in[i+1]=Q::in[i];Q::set(Q::in[i+1],Q::ord[i]);}
   auto at=[](int d2){int r=1<<20;for(int x=0;x<n;x++)if(abs(2*x-n+1)>=d2)r=min(r,w[x+1]);return r;}; // least cost at distance >= d2/2
   for(int k=0;k<K;k++){for(int i=0;i<n;i++){long long q=0;int d2=abs(2*Q::ord[i]-n+1);for(int t=1;t<=K-k;t++)q+=at(max(G[k+t],d2+2*G[(t+1)/2]));Q::tail[k][i]=min(q,1ll<<20);}
    for(int b=0;b<=Kmax;b++)Q::lim[k][b]=upper_bound(Q::tail[k],Q::tail[k]+n,b)-Q::tail[k];}
   for(int t=0;t<T;t++)th.emplace_back([]{for(;;){long long q=nextp++;if(q>=(long long)n*n)return;int i=q/n,j=q%n;if(j<=i)continue;Q r;int a=Q::ord[i],b=Q::ord[j],c=w[a+1]+w[b+1];if(c>Kmax)continue;Q::S z={{{0,0,0}},{{0,0,0}},{{0,0,0}}};z=r.add(0,a,z);z=r.add(1,b,z);Q::set(r.P,a);Q::set(r.P,b);r.go(2,j+1,c,z);r.flush();}});}
  else for(int t=0;t<T;t++)th.emplace_back([]{for(;;){long long p=nextp++;if(p>=np)return;Run r;r.part=p;r.m[0]=0;r.go(1,{0,0,0,0},{0,0,0,0},{0,0,0,0});r.flush();lock_guard<mutex>g(mu);for(int i=0;i<=2100;i++)HG[i]+=r.h[i];}});
  for(auto&t:th)t.join();string b=string(v[3])+"."+to_string(K);FILE*f=fopen((b+".bin").c_str(),"wb");size_t N=0;for(auto&z:Bk){sort(z.begin(),z.end());N+=z.size();fwrite(z.data(),24,z.size(),f);}fclose(f);
  long long s=0;if(!cut)for(auto h:HG)s+=h;f=fopen((b+".cap").c_str(),"w");fprintf(f,"%d %lld\n",Kmax,cut?-1:s);fclose(f);s=0;if(cut){printf("[%d] %d-sets of cost <= %d: %zu\n",n,K,Kmax,N);fflush(stdout);continue;}f=fopen((b+".txt").c_str(),"w");for(int i=0;i<=2100;i++)if(HG[i]){fprintf(f,"%d %lld\n",i,HG[i]);s+=HG[i];}fclose(f);printf("[%d] %d-sets: %lld, of cost <= %d: %zu\n",n,K,s,Kmax,N);fflush(stdout);}
}
