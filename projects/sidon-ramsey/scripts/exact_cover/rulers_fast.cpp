// Enumerates all K-mark Golomb rulers of length <= Lmax (<= 255), both reflections, one ruler per line.
// usage: rulers_fast K Lmax part nparts out   (the union over part = 0..nparts-1 is complete)
// Only rulers whose first K/2 marks span less than their last K/2 marks are searched; the mirror image is written with
// each. The two spans are different differences of one ruler, so exactly one of a ruler and its mirror qualifies.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
static const int G[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246,283};
struct B{u a,b,c,d;};
static inline B shr1(B x,int s){while(s>=64){x={x.b,x.c,x.d,0};s-=64;} if(!s)return x;int t=64-s;return{x.a>>s|x.b<<t,x.b>>s|x.c<<t,x.c>>s|x.d<<t,x.d>>s};}
static inline B shl1(B x,int s){while(s>=64){x={0,x.a,x.b,x.c};s-=64;} if(!s)return x;int t=64-s;return{x.a<<s,x.b<<s|x.a>>t,x.c<<s|x.b>>t,x.d<<s|x.c>>t};}
static inline B O(B x,B y){return{x.a|y.a,x.b|y.b,x.c|y.c,x.d|y.d};}
int K,L,H,part,np;long long pid=0,cnt[256];int m[20];FILE*f;
void out(){int S=m[K-1]; if(m[H-1]>=S-m[K-H])return; cnt[S]+=2; for(int i=0;i<K;i++)fprintf(f,"%d%c",m[i],i+1<K?' ':'\n'); for(int i=K-1;i>=0;i--)fprintf(f,"%d%c",S-m[i],i?' ':'\n');}
void go(int i,B list,B dist,B comp){ if(i==5&&(pid++%np)!=part)return; int pos=m[i-1],r=K-i,mx=L-pos-G[r];
 {int s=0,c=0;const u*w=(const u*)&dist;for(int q=0;q<4&&c<r-1;q++){u f=~w[q];if(!q)f&=~1ull;while(f&&c<r-1){s+=q*64+__builtin_ctzll(f);f&=f-1;c++;}}mx=min(mx,L-pos-s);}
 if(i<H){mx=min(mx,(L-1)/2-G[H-i]-pos);} // m[H-1] <= (L-1)/2
 else {mx=min(mx,L-pos-0);}
 if(i<=K-H) {/* second half span > m[H-1]: m[K-H] <= L-m[H-1]-1 */ if(i>=H) mx=min(mx,L-m[H-1]-1-pos-(i<K-H?1:0));}
 if(mx<1)return; const u*w=(const u*)&comp;
 for(int q=0;q*64<=mx;q++){u f=~w[q];if(!q)f&=~1ull;while(f){int g=q*64+__builtin_ctzll(f);f&=f-1;if(g>mx)return;m[i]=pos+g;if(i+1==K){out();continue;}
  B l=list;l.a|=1;l=shl1(l,g);l.a&=~1ull;B d=O(dist,l);go(i+1,l,d,O(shr1(comp,g),d));}}}
int main(int c,char**v){if(c<6){fprintf(stderr,"usage: rulers_fast K Lmax part nparts out\n");return 2;}K=atoi(v[1]);L=atoi(v[2]);if(K<6||K>20||L>255){fprintf(stderr,"need 6 <= K <= 20 and Lmax <= 255\n");return 2;}part=atoi(v[3]);np=atoi(v[4]);f=fopen(v[5],"w");H=K/2;m[0]=0;go(1,{0,0,0,0},{0,0,0,0},{0,0,0,0});fclose(f);long long t=0;for(int l=0;l<=L;l++)t+=cnt[l];printf("part %d total %lld\n",part,t);}
