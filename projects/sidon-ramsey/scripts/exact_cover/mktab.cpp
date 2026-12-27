// mktab K Lmax out.bin : all K-mark Golomb rulers (marks 0..L, L <= Lmax, both reflections) as u128 masks,
// grouped (CSR) by key (L, m1, m_{K-2}); binary: magic, K, Lmax, count, offsets[128^3+1] (u64), masks[count].
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef uint64_t u64;
static int K, Lmax; static const int G[] = {0,0,1,3,6,11,17,25,34,44,55,72,85,106,127};
static int mk[20]; static vector<pair<uint32_t,u128>> all;
static inline u128 bit(int d){ return (u128)1<<d; }
static void dfs(int i, u128 D, u128 F){
  if(i==K){ u128 m=0; for(int j=0;j<K;j++) m|=bit(mk[j]); all.push_back({(uint32_t)((mk[K-1]*128+mk[1])*128+mk[K-2]), m}); return; }
  int last=mk[i-1], r=K-i; int s1=0,c=0; for(int d=1;c<r-1&&d<128;d++) if(!(D&bit(d))){s1+=d;c++;}
  int xmax=min(Lmax-G[r], Lmax-s1);
  for(int x=last+1;x<=xmax;x++){ if(F&bit(x)) continue; u128 ND=0; for(int j=0;j<i;j++) ND|=bit(x-mk[j]);
    u128 D2=D|ND, F2=0; mk[i]=x; for(int j=0;j<=i;j++) F2|=(D2<<mk[j]); dfs(i+1,D2,F2); }
}
int main(int argc,char**argv){ K=atoi(argv[1]); Lmax=atoi(argv[2]); if(K<3||Lmax>126){fprintf(stderr,"bad args\n");return 1;}
  mk[0]=0; dfs(1,0,0);
  sort(all.begin(),all.end(),[](auto&a,auto&b){ return a.first!=b.first? a.first<b.first : a.second<b.second; });
  vector<u64> off((size_t)128*128*128+1,0); for(auto&p:all) off[p.first+1]++; for(size_t i=0;i+1<off.size();i++) off[i+1]+=off[i];
  FILE*f=fopen(argv[3],"wb"); u64 hdr[4]={0x5349444f4e544142ULL,(u64)K,(u64)Lmax,(u64)all.size()}; fwrite(hdr,8,4,f); fwrite(off.data(),8,off.size(),f);
  for(auto&p:all) fwrite(&p.second,16,1,f); fclose(f);
  long long cnt[128]={0}; for(auto&p:all) cnt[p.first>>14]++; long long cum=0; for(int L=0;L<128;L++) if(cnt[L]){cum+=cnt[L]; printf("L=%d rulers=%lld cum=%lld\n",L,cnt[L],cum);} }
