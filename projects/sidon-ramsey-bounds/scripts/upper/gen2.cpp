// gen2.cpp -- second list program, written separately from cat_lists.cpp: all Sidon sets of K points in [n] with cost <= C.
// A ruler (first mark 0) grows mark by mark; cost[o] is the cost of the marks so far when mark 0 is the point o. The search goes on only while some o
// leaves room for a set of cost <= C: lb[r][x] = least cost of r more points right of the point x, the a-th at least G[a+1] away, and all r of them at least
// G[..] left of the last one. Mirror images: the ruler with the middle part nearer to the left end is searched, both images are written.
// usage: WT=42 weights gen2 K n C out.sid2 [PART PARTS]
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;
static const int G[]={0,0,1,3,6,11,17,25,34,44,55,72,85,106,127,151,177,199,216,246};
static int K,n,C,w[260],lb[20][260];static vector<array<unsigned char,32>> out;static u part=0,parts=1,cnt=0,nodes=0;static const int INF=30000;
static int a[20];static short cost[20][260];static bool used[260];
static void emit(){const int S=a[K-1];for(int f=0;f<2;f++){int r[20];for(int i=0;i<K;i++)r[i]=f?S-a[K-1-i]:a[i];
  for(int o=1;o+S<=n;o++){int c=0;for(int i=0;i<K;i++)c+=w[o+r[i]];if(c>C)continue;array<unsigned char,32> e{};e[0]=c&255;e[1]=c>>8;for(int i=0;i<K;i++)e[2+i]=o+r[i];out.push_back(e);}}}
// i marks are placed
static void go(int i){const int p=a[i-1],r=K-i;const short*q=cost[i-1];short*z=cost[i];nodes++;
 // least sum of the r-1 smallest unused gaps after the next one: the marks behind need at least that much room
 int s=0,c=0;for(int g=1;c<r-1;g++)if(!used[g])s+=g,c++;s=max(s,G[r]);const int H=K/2;
 int top=n-1-p-s;if(i<=H-1)top=min(top,(n-2)/2-G[H-i]-p); // mark H-1 lies left of the middle of the ruler
 if(i>=H&&i<=K-H)top=min(top,n-2-a[H-1]-p-(i<K-H?G[K-H-i+1]:0)); // mark K-H is more than a[H-1] away from the last one
 for(int g=1;g<=top;g++){if(used[g])continue;const int x=p+g;bool ok=true;int j=0;for(;j<i;j++)if(used[x-a[j]]){ok=false;break;}if(!ok)continue;
  if(i+1==K){if(a[H-1]>=x-a[K-H])continue;a[i]=x;emit();continue;}
  const int m=n-x;int best=INF;const int*l=lb[r-1]+x;const int*ww=w+x;for(int o=1;o<=m;o++){const int v=q[o]+ww[o];z[o]=v;const int t=v+l[o];best=t<best?t:best;}
  if(best>C)continue;if(i==4&&(cnt++*0x9E3779B97F4A7C15ull>>20)%parts!=part)continue;
  a[i]=x;for(j=0;j<i;j++)used[x-a[j]]=true;go(i+1);for(j=0;j<i;j++)used[x-a[j]]=false;}}
int main(int c,char**v){if(c<5||!getenv("WT")){fprintf(stderr,"usage: WT=.. gen2 K n C out [PART PARTS]\n");return 2;}K=atoi(v[1]);n=atoi(v[2]);C=atoi(v[3]);if(c>6)part=atoll(v[5]),parts=atoll(v[6]);
 if(K<6||K>17||n>255||C<0||C>2000)return 2;int W[42],i=0;{stringstream s(getenv("WT"));string z;while(i<42&&getline(s,z,','))W[i++]=stoi(z);if(i!=42)return 2;}
 for(int x=1;x<=n;x++){const int d=min(x-1,n-x),h=(n-1)/2;w[x]=W[(80*d+h)/(2*h)];}
 // lb: for each last point y the a-th of r points lies in [x+G[a+1], y-G[r-a+1]]
 for(int r=0;r<20;r++)for(int x=0;x<260;x++)lb[r][x]=r?INF:0;
 for(int r=1;r<K;r++)for(int x=1;x<=n;x++)for(int y=x+G[r+1];y<=n;y++){int s=0;for(int b=1;b<=r&&s<INF;b++){int m=INF;for(int t=x+G[b+1];t<=y-G[r-b+1];t++)m=min(m,w[t]);s+=m;}lb[r][x]=min(lb[r][x],min(s,INF));}
 a[0]=0;for(int o=1;o<=n;o++)cost[0][o]=w[o];go(1);
 FILE*f=fopen(v[4],"wb");if(!f)return 3;unsigned char h[32]={'S','I','D','2',(unsigned char)K,(unsigned char)n,(unsigned char)(C&255),(unsigned char)(C>>8)};long long N=out.size();memcpy(h+8,&N,8);fwrite(h,1,32,f);for(auto&e:out)fwrite(e.data(),1,32,f);if(fclose(f))return 3;
 printf("gen2 K %d n %d C %d part %llu/%llu sets %lld nodes %llu\n",K,n,C,part,parts,N,nodes);return 0;}
