// Enumerate all Golomb rulers with K marks and length <= Lmax (marks 0..L), both reflections.
// usage: rulers K Lmax [outfile]   (outfile: one ruler per line, marks space separated)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
static int K, Lmax; static long long cnt[256];
static const int G[] = {0,0,1,3,6,11,17,25,34,44,55,72,85,106,127}; // optimal Golomb lengths by #marks (known values)
static int marks[20]; static FILE* out;
static inline u128 bit(int d){ return (u128)1<<d; }
// D: used differences; F: forbidden next positions = U_j (m_j + D)
static void dfs(int i, u128 D, u128 F){
  int last = marks[i-1];
  if(i==K){ cnt[last]++; if(out){ for(int j=0;j<K;j++) fprintf(out,"%d%c",marks[j],j+1<K?' ':'\n'); } return; }
  int r = K - i; // marks still to place (including next)
  // gap bound: remaining r gaps are distinct differences not in D: sum of r smallest unused
  int s=0,c=0; for(int d=1;c<r && d<128;d++) if(!(D&bit(d))){s+=d;c++;}
  int lim = Lmax - max(G[r], s - 0); // last + (sum of r gaps) <= Lmax  -> next x <= Lmax - (sum of r-1 smallest)... use safe bound below
  // safe: x - last is one gap, remaining r-1 gaps sum >= sum of r-1 smallest unused, and x + G[r] <= Lmax
  int s1=0; c=0; for(int d=1;c<r-1 && d<128;d++) if(!(D&bit(d))){s1+=d;c++;}
  int xmax = min(Lmax - G[r], Lmax - s1); (void)lim;
  for(int x=last+1; x<=xmax; x++){
    if(F & bit(x)) continue;
    u128 ND=0; for(int j=0;j<i;j++) ND|=bit(x-marks[j]);
    u128 D2=D|ND; u128 F2=0; marks[i]=x;
    for(int j=0;j<=i;j++) F2|= (D2<<marks[j]);
    dfs(i+1,D2,F2);
  }
}
int main(int argc,char**argv){ K=atoi(argv[1]); Lmax=atoi(argv[2]); out = argc>3? fopen(argv[3],"w"):nullptr;
  if(Lmax>=127){fprintf(stderr,"Lmax too big\n");return 1;}
  marks[0]=0; dfs(1,0,0); long long tot=0;
  for(int L=0;L<=Lmax;L++) if(cnt[L]){ tot+=cnt[L]; printf("L=%d rulers=%lld cum=%lld\n",L,cnt[L],tot);} 
  if(out) fclose(out); }
