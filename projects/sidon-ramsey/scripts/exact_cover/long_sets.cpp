// long_sets.cpp -- rulers_fast.cpp with another output: all Sidon K-subsets of [n] of span Lmin..n-1 and of cost <= Kmax
// under the weights of leaf_cost.h (CostCat::U), for pack_v3 --cost with a ruler table that stops at Lmin - 1.
// usage: long_sets K n Lmin Kmax threads out     out: "n K Lmin Kmax count", then one set per line: cost marks..
// The program also prints the number of rulers per length (compare with rulers_fast) and the least cost found.
// Only rulers whose first K/2 marks span less than their last K/2 marks are searched; the mirror image is written with
// each. The two spans are different differences of one ruler, so exactly one of a ruler and its mirror qualifies.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
static const int G[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246,283};
struct B{u a,b,c,d;};
static inline B shr1(B x,int s){while(s>=64){x={x.b,x.c,x.d,0};s-=64;} if(!s)return x;int t=64-s;return{x.a>>s|x.b<<t,x.b>>s|x.c<<t,x.c>>s|x.d<<t,x.d>>s};}
static inline B shl1(B x,int s){while(s>=64){x={0,x.a,x.b,x.c};s-=64;} if(!s)return x;int t=64-s;return{x.a<<s,x.b<<s|x.a>>t,x.c<<s|x.b>>t,x.d<<s|x.c>>t};}
static inline B O(B x,B y){return{x.a|y.a,x.b|y.b,x.c|y.c,x.d|y.d};}
static const int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static int w[300],K,L,H,np,Lmin,Kmax,n;static mutex mu;static vector<pair<int,vector<int>>> sets;static long long tot[256];static int least=1<<28;static atomic<long long> nextp{0};
struct Run{int part;long long pid=0,cnt[256]={0};int mn=1<<28;int m[20];
void put(const int*r,int S){for(int o=1;o+S<=n;o++){int q=0;for(int i=0;i<K;i++)q+=w[r[i]+o];mn=min(mn,q);if(q<=Kmax){vector<int>v(r,r+K);for(int&x:v)x+=o;lock_guard<mutex>g(mu);sets.push_back({q,v});}}}
void out(){int S=m[K-1];if(m[H-1]>=S-m[K-H])return;cnt[S]+=2;if(S<Lmin)return;put(m,S);int r[20];for(int i=0;i<K;i++)r[i]=S-m[K-1-i];put(r,S);}
void go(int i,B list,B dist,B comp){ if(i==5&&(pid++%np)!=part)return; int pos=m[i-1],r=K-i,mx=L-pos-G[r];
 {int s=0,c=0;const u*w=(const u*)&dist;for(int q=0;q<4&&c<r-1;q++){u f=~w[q];if(!q)f&=~1ull;while(f&&c<r-1){s+=q*64+__builtin_ctzll(f);f&=f-1;c++;}}mx=min(mx,L-pos-s);}
 if(i<H){mx=min(mx,(L-1)/2-G[H-i]-pos);} // m[H-1] <= (L-1)/2
 else {mx=min(mx,L-pos-0);}
 if(i<=K-H) {/* second half span > m[H-1]: m[K-H] <= L-m[H-1]-1 */ if(i>=H) mx=min(mx,L-m[H-1]-1-pos-(i<K-H?1:0));}
 if(mx<1)return; const u*w=(const u*)&comp;
 for(int q=0;q*64<=mx;q++){u f=~w[q];if(!q)f&=~1ull;while(f){int g=q*64+__builtin_ctzll(f);f&=f-1;if(g>mx)return;m[i]=pos+g;if(i+1==K){out();continue;}
  B l=list;l.a|=1;l=shl1(l,g);l.a&=~1ull;B d=O(dist,l);go(i+1,l,d,O(shr1(comp,g),d));}}}
};
int main(int c,char**v){if(c<7){fprintf(stderr,"usage: long_sets K n Lmin Kmax threads out\n");return 2;}K=atoi(v[1]);n=atoi(v[2]);L=n-1;Lmin=atoi(v[3]);Kmax=atoi(v[4]);int T=atoi(v[5]);if(K<6||K>20||L>255){fprintf(stderr,"need 6 <= K <= 20 and n <= 256\n");return 2;}
 H=K/2;np=64*T;int half=max(1,(n-1)/2);for(int x=1;x<=n;x++)w[x]=U42[(int)floor(min(x-1,n-x)*40.0/half+0.5)];
 vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([]{for(;;){long long p=nextp++;if(p>=np)return;Run*r=new Run;r->part=p;r->m[0]=0;r->go(1,{0,0,0,0},{0,0,0,0},{0,0,0,0});lock_guard<mutex>g(mu);for(int i=0;i<256;i++)tot[i]+=r->cnt[i];least=min(least,r->mn);delete r;}});for(auto&t:th)t.join();
 sort(sets.begin(),sets.end());FILE*f=fopen(v[6],"w");fprintf(f,"%d %d %d %d %zu\n",n,K,Lmin,Kmax,sets.size());for(auto&s:sets){fprintf(f,"%d",s.first);for(int x:s.second)fprintf(f," %d",x);fprintf(f,"\n");}fclose(f);
 long long a=0,b=0;for(int l=0;l<=L;l++){if(l<Lmin)a+=tot[l];else{b+=tot[l];printf("length %d: %lld rulers\n",l,tot[l]);}}printf("rulers shorter than %d: %lld, from %d on: %lld; least cost of a long set %d; %zu of cost <= %d\n",Lmin,a,Lmin,b,least,sets.size(),Kmax);}
