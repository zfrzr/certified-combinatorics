// cat_lists.cpp -- all Sidon K-subsets of [n] of cost <= Kmax, K up to 19, in the format SID2: 32-byte header ("SID2", K, n, limit, number),
// then 32 bytes per set: cost as two bytes, low byte first, then the K points in increasing order, zero filled. Not sorted.
// A prefix of a ruler is dropped when no offset can give a set of cost <= Kmax (see the comment in go), so the counts of sets above Kmax are incomplete.
// WT=u0,..,u41 (environment): other point weights in place of the table U42 (all >= 0).
// PLO, PST from the environment: only the parts PLO, PLO+PST, .. of 20000 (to time a run, or to cut it into pieces).
// The program also prints the least cost found.
// Only rulers whose first K/2 marks span less than their last K/2 marks are searched; the mirror image is written with
// each. The two spans are different differences of one ruler, so exactly one of a ruler and its mirror qualifies.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
static const int G[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246,283};
struct B{u a,b,c,d;};
static inline B shr1(B x,int s){while(s>=64){x={x.b,x.c,x.d,0};s-=64;} if(!s)return x;int t=64-s;return{x.a>>s|x.b<<t,x.b>>s|x.c<<t,x.c>>s|x.d<<t,x.d>>s};}
static inline B shl1(B x,int s){while(s>=64){x={0,x.a,x.b,x.c};s-=64;} if(!s)return x;int t=64-s;return{x.a<<s,x.b<<s|x.a>>t,x.c<<s|x.b>>t,x.d<<s|x.c>>t};}
static inline B O(B x,B y){return{x.a|y.a,x.b|y.b,x.c|y.c,x.d|y.d};}
static int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static FILE*OUTF;static long long nrec=0;static int w[300],K,L,H,np,Lmin,Kmax,n;static int nlo,nhi,wb[8][300];static const int HC=2001;static long long* HG;static mutex mu;static vector<pair<int,vector<int>>> sets;static long long tot[256];static int least=1<<28;static atomic<long long> nextp{0};
static int wR[600],RBT[20][600];  // wR[x]: least weight at positions x..n; RBT[r][x] = sum over a = 1..r of wR[x + G[a+1]]
static long long pruned[20];static atomic<long long> nr2{0};
static long long env(const char*k,long long d){const char*v=getenv(k);return v?atoll(v):d;}static const long long PLO=env("PLO",0),PST=env("PST",1);
struct Run{int part;short P[20][304];int smin[20];long long npr[20]={0};long long pid=0,cnt[256]={0};int mn=1<<28;int m[20];long long* h=(long long*)calloc(8*HC,8);
vector<unsigned char> buf;
void put(const int*r,int S){const int*ww=wb[0];long long*hh=h;for(int o=1;o+S<=n;o++){int q=0;for(int i=0;i<K;i++)q+=ww[r[i]+o];hh[q]++;if(q<=Kmax){unsigned char e[32]={0};e[0]=q&255;e[1]=q>>8;for(int i=0;i<K;i++)e[2+i]=r[i]+o;buf.insert(buf.end(),e,e+32);nr2++;}}}
void out(){int S=m[K-1];if(m[H-1]>=S-m[K-H])return;cnt[S]+=2;put(m,S);int r[20];for(int i=0;i<K;i++)r[i]=S-m[K-1-i];put(r,S);}
void go(int i,B list,B dist,B comp){ if(i==5&&(pid++%np)!=part)return; int pos=m[i-1],r=K-i,mx=L-pos-G[r];
 {int sm=pos+G[r+1];if(i>1&&smin[i-1]>sm)sm=smin[i-1];smin[i]=sm;const int omax=n-sm;if(omax<1)return;
  const short*pp=P[i-1];short*pc=P[i];const int*ww=wb[0]+pos;const int*rb=RBT[r]+pos;int best=1<<20;
  for(int o=1;o<=omax;o++){const int v=pp[o]+ww[o];pc[o]=(short)v;const int z=v+rb[o];if(z<best)best=z;}
  if(best>Kmax){npr[i]++;return;}}
 {int s=0,c=0;const u*w=(const u*)&dist;for(int q=0;q<4&&c<r-1;q++){u f=~w[q];if(!q)f&=~1ull;while(f&&c<r-1){s+=q*64+__builtin_ctzll(f);f&=f-1;c++;}}mx=min(mx,L-pos-s);}
 if(i<H){mx=min(mx,(L-1)/2-G[H-i]-pos);} // m[H-1] <= (L-1)/2
 else {mx=min(mx,L-pos-0);}
 if(i<=K-H) {/* second half span > m[H-1]: m[K-H] <= L-m[H-1]-1 */ if(i>=H) mx=min(mx,L-m[H-1]-1-pos-(i<K-H?1:0));}
 if(mx<1)return; const u*w=(const u*)&comp;
 for(int q=0;q*64<=mx;q++){u f=~w[q];if(!q)f&=~1ull;while(f){int g=q*64+__builtin_ctzll(f);f&=f-1;if(g>mx)return;m[i]=pos+g;if(i+1==K){out();continue;}
  B l=list;l.a|=1;l=shl1(l,g);l.a&=~1ull;B d=O(dist,l);go(i+1,l,d,O(shr1(comp,g),d));}}}
};
int main(int c,char**v){if(getenv("WT")){stringstream q(getenv("WT"));string z;int i=0;while(i<42&&getline(q,z,','))U42[i++]=stoi(z);if(i!=42){fprintf(stderr,"WT needs 42 numbers\n");return 2;}}if(c<6){fprintf(stderr,"usage: cat_lists K n Kmax threads out.sid2 : all Sidon K-subsets of [n] of cost <= Kmax\n");return 2;}
 K=atoi(v[1]);n=atoi(v[2]);Kmax=atoi(v[3]);int T=atoi(v[4]);nlo=nhi=n;L=n-1;if(K<6||K>19||L>254||n<2){fprintf(stderr,"bad arguments\n");return 2;}
 OUTF=fopen(v[5],"wb");if(!OUTF){perror(v[5]);return 2;}{unsigned char z[32]={0};fwrite(z,1,32,OUTF);}
 H=K/2;np=20000;HG=(long long*)calloc(8*HC,8);
 for(int b=nlo;b<=nhi;b++){int half=max(1,(b-1)/2);for(int x=1;x<=b;x++)wb[b-nlo][x]=U42[(int)floor(min(x-1,b-x)*40.0/half+0.5)];}
 for(int x=0;x<600;x++)wR[x]=1<<14;for(int x=n;x>=1;x--)wR[x]=min(x<n?wR[x+1]:(1<<14),wb[0][x]);wR[0]=wR[1];
 for(int r=0;r<20;r++)for(int x=0;x<600;x++){long long s=0;for(int a=1;a<=r;a++){int y=x+G[a+1];s+=(y<600?wR[y]:(1<<14));}RBT[r][x]=(int)min(s,(long long)(1<<20));}
 vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([]{for(;;){long long p=PLO+PST*nextp++;if(p>=np)return;Run*r=new Run;r->part=p;r->m[0]=0;memset(r->P[0],0,sizeof(r->P[0]));r->go(1,{0,0,0,0},{0,0,0,0},{0,0,0,0});lock_guard<mutex>g(mu);fwrite(r->buf.data(),1,r->buf.size(),OUTF);vector<unsigned char>().swap(r->buf);for(int i=0;i<256;i++)tot[i]+=r->cnt[i];for(int i=0;i<20;i++)pruned[i]+=r->npr[i];for(int i=0;i<8*HC;i++)HG[i]+=r->h[i];free(r->h);delete r;}});
 for(auto&t:th)t.join();
 nrec=nr2;{unsigned char h[32]={'S','I','D','2',(unsigned char)K,(unsigned char)n,(unsigned char)(Kmax&255),(unsigned char)(Kmax>>8)};memcpy(h+8,&nrec,8);fseek(OUTF,0,SEEK_SET);fwrite(h,1,32,OUTF);if(fclose(OUTF)){perror("list");return 3;}}
 {long long s2=0,sk=0;int least=-1;for(int q=0;q<HC;q++){long long x=HG[q];if(x){s2+=x;if(q<=Kmax)sk+=x;if(least<0)least=q;}}long long rl=0;for(int l=0;l<=n-1;l++)rl+=tot[l];
  printf("[%d]: cost-bounded search: %lld Sidon %d-sets of cost <= %d written (%lld by the cost table), least cost %d; %lld rulers reached (of length <= %d), %lld sets of any cost seen\n",n,nrec,K,Kmax,sk,least,rl,n-1,s2);
  printf("subtrees cut by the cost bound, by number of marks placed:");for(int i=1;i<20;i++)if(pruned[i])printf(" %d:%lld",i,pruned[i]);printf("\n");}
 return 0;}
