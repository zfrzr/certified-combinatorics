// cat_sets_q.cpp -- cat_sets.cpp with a cost bound in the ruler search (a prefix is dropped when no offset can give a set of cost <= Kmax;
// see the comment in go). The counts of sets above Kmax are then incomplete. Below, the header of cat_sets.cpp:
// cat_sets.cpp -- hist_sets.cpp with another output: the list of all Sidon K-subsets of [n] of cost <= Kmax, as 16-byte records
// (cost as two bytes, low byte first, then the K points in increasing order, zero filled). Usage: cat_sets K n Kmax threads out.bin
// The file starts with a 16-byte header: "SIDC", K, n, Kmax (two bytes), number of records (eight bytes). Below, the header of long_sets.cpp:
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
static FILE*OUTF;static long long nrec=0;static int w[300],K,L,H,np,Lmin,Kmax,n;static int nlo,nhi,wb[8][300];static const int HC=2001;static long long* HG;static mutex mu;static vector<pair<int,vector<int>>> sets;static long long tot[256];static int least=1<<28;static atomic<long long> nextp{0};
static int wR[600],RBT[16][600];  // wR[x]: least weight at positions x..n; RBT[r][x] = sum over a = 1..r of wR[x + G[a+1]]
static long long pruned[16];
static short wRs[600];
struct Run{int part;short P[16][304];int smin[16];int lowv[16][16];long long npr[16]={0};long long pid=0,cnt[256]={0};int mn=1<<28;int m[20];long long* h=(long long*)calloc(8*HC,8);
vector<unsigned char> buf;
void put(const int*r,int S){const int*ww=wb[0];long long*hh=h;for(int o=1;o+S<=n;o++){int q=0;for(int i=0;i<K;i++)q+=ww[r[i]+o];hh[q]++;if(q<=Kmax){size_t z=buf.size();buf.resize(z+16,0);buf[z]=q&255;buf[z+1]=q>>8;for(int i=0;i<K;i++)buf[z+2+i]=r[i]+o;}}}
void out(){int S=m[K-1];if(m[H-1]>=S-m[K-H])return;cnt[S]+=2;put(m,S);int r[20];for(int i=0;i<K;i++)r[i]=S-m[K-1-i];put(r,S);}
void go(int i,B list,B dist,B comp){ if(i==5&&(pid++%np)!=part)return; int pos=m[i-1],r=K-i,mx=L-pos-G[r];
 {int*lw=lowv[i];const int*lp=lowv[i-1];for(int j=i;j<K;j++){const int a=pos+G[j-i+2];lw[j]=(i>1&&lp[j]>a)?lp[j]:a;}
  int sm=lw[K-1];if(i>1&&smin[i-1]>sm)sm=smin[i-1];smin[i]=sm;const int omax=n-sm;if(omax<1)return;
  const short*pp=P[i-1];short*pc=P[i];const int*ww=wb[0]+pos;short acc[304];
  for(int o=1;o<=omax;o++){const short v=(short)(pp[o]+ww[o]);pc[o]=v;acc[o]=v;}
  for(int j=i;j<K;j++){const short*q=wRs+lw[j];for(int o=1;o<=omax;o++)acc[o]=(short)(acc[o]+q[o]);}
  short best=32767;for(int o=1;o<=omax;o++)best=min(best,acc[o]);
  if(best>Kmax){npr[i]++;return;}}
 {int s=0,c=0;const u*w=(const u*)&dist;for(int q=0;q<4&&c<r-1;q++){u f=~w[q];if(!q)f&=~1ull;while(f&&c<r-1){s+=q*64+__builtin_ctzll(f);f&=f-1;c++;}}mx=min(mx,L-pos-s);}
 if(i<H){mx=min(mx,(L-1)/2-G[H-i]-pos);} // m[H-1] <= (L-1)/2
 else {mx=min(mx,L-pos-0);}
 if(i<=K-H) {/* second half span > m[H-1]: m[K-H] <= L-m[H-1]-1 */ if(i>=H) mx=min(mx,L-m[H-1]-1-pos-(i<K-H?1:0));}
 if(mx<1)return; const u*w=(const u*)&comp;
 for(int q=0;q*64<=mx;q++){u f=~w[q];if(!q)f&=~1ull;while(f){int g=q*64+__builtin_ctzll(f);f&=f-1;if(g>mx)return;m[i]=pos+g;if(i+1==K){out();continue;}
  B l=list;l.a|=1;l=shl1(l,g);l.a&=~1ull;B d=O(dist,l);go(i+1,l,d,O(shr1(comp,g),d));}}}
};
int main(int c,char**v){if(c<6){fprintf(stderr,"usage: cat_sets K n Kmax threads out.bin : all Sidon K-subsets of [n] of cost <= Kmax\n");return 2;}
 K=atoi(v[1]);n=atoi(v[2]);Kmax=atoi(v[3]);int T=atoi(v[4]);nlo=nhi=n;L=n-1;if(K<6||K>14||L>254||n<2){fprintf(stderr,"bad arguments\n");return 2;}
 OUTF=fopen(v[5],"wb");if(!OUTF){perror(v[5]);return 2;}{unsigned char hd[16]={'S','I','D','C',(unsigned char)K,(unsigned char)n,(unsigned char)(Kmax&255),(unsigned char)(Kmax>>8)};fwrite(hd,1,16,OUTF);}
 H=K/2;np=64*T;HG=(long long*)calloc(8*HC,8);
 for(int b=nlo;b<=nhi;b++){int half=max(1,(b-1)/2);for(int x=1;x<=b;x++)wb[b-nlo][x]=U42[(int)floor(min(x-1,b-x)*40.0/half+0.5)];}
 for(int x=0;x<600;x++)wR[x]=1<<14;for(int x=n;x>=1;x--)wR[x]=min(x<n?wR[x+1]:(1<<14),wb[0][x]);wR[0]=wR[1];
 for(int r=0;r<16;r++)for(int x=0;x<600;x++){long long s=0;for(int a=1;a<=r;a++){int y=x+G[a+1];s+=(y<600?wR[y]:(1<<14));}RBT[r][x]=(int)min(s,(long long)(1<<20));}
 for(int x=0;x<600;x++)wRs[x]=(short)min(wR[x],2000);
 vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([]{for(;;){long long p=nextp++;if(p>=np)return;Run*r=new Run;r->part=p;r->m[0]=0;memset(r->P[0],0,sizeof(r->P[0]));r->go(1,{0,0,0,0},{0,0,0,0},{0,0,0,0});lock_guard<mutex>g(mu);fwrite(r->buf.data(),1,r->buf.size(),OUTF);nrec+=r->buf.size()/16;vector<unsigned char>().swap(r->buf);for(int i=0;i<256;i++)tot[i]+=r->cnt[i];for(int i=0;i<16;i++)pruned[i]+=r->npr[i];for(int i=0;i<8*HC;i++)HG[i]+=r->h[i];free(r->h);delete r;}});
 for(auto&t:th)t.join();
 fseek(OUTF,8,SEEK_SET);fwrite(&nrec,8,1,OUTF);fclose(OUTF);
 {long long s2=0,sk=0;int least=-1;for(int q=0;q<HC;q++){long long x=HG[q];if(x){s2+=x;if(q<=Kmax)sk+=x;if(least<0)least=q;}}long long rl=0;for(int l=0;l<=n-1;l++)rl+=tot[l];
  printf("[%d]: cost-bounded search: %lld Sidon %d-sets of cost <= %d written (%lld by the cost table), least cost %d; %lld rulers reached (of length <= %d), %lld sets of any cost seen\n",n,nrec,K,Kmax,sk,least,rl,n-1,s2);
  printf("subtrees cut by the cost bound, by number of marks placed:");for(int i=1;i<16;i++)if(pruned[i])printf(" %d:%lld",i,pruned[i]);printf("\n");}
 return 0;}
