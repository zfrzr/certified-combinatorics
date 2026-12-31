// cmpsets A.bin B.sid2: same family of sets? A: gencat (24-byte masks, point x = bit x-1), B: SID2 (32-byte records, points from byte 2).
#include <bits/stdc++.h>
using namespace std;typedef array<uint64_t,3> M;
int main(int c,char**v){vector<M>a,b;FILE*f=fopen(v[1],"rb");if(!f)return 2;M m;while(fread(&m,24,1,f)==1)a.push_back(m);fclose(f);
 f=fopen(v[2],"rb");unsigned char r[32];if(!f||fread(r,1,32,f)!=32||memcmp(r,"SID2",4))return 2;int K=r[4],n=r[5];while(fread(r,1,32,f)==32){m={0,0,0};for(int i=0;i<K;i++){int x=r[2+i]-1;m[x>>6]|=1ull<<(x&63);}b.push_back(m);}
 sort(a.begin(),a.end());sort(b.begin(),b.end());bool da=adjacent_find(a.begin(),a.end())!=a.end(),db=adjacent_find(b.begin(),b.end())!=b.end();
 printf("[%d] %d-sets: %zu and %zu, repeats %d %d: %s\n",n,K,a.size(),b.size(),da,db,a==b?"SAME SETS":"DIFFERENT");return a==b?0:1;}
