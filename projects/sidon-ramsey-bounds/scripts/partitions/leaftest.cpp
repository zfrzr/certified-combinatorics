// leaftest: the functions of leaf.h against plain programs, on random sets of points. Build: g++ -std=c++20 -O2 -fopenmp -DW=w leaftest.cpp
//   weights: the numbers of solutions of a + b = c + d and of 3-term progressions, by counting;
//   split: is there a partition into Q Sidon sets, by plain backtracking (SYM=1: into Q/2 sets and their mirror images); every partition found is checked.
#include "leaf.h"
static bool sidonSet(const vector<int>&v){set<int> d;for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)if(!d.insert(abs(v[i]-v[j])).second)return false;return true;}
static vector<int> points(const B&b){vector<int> v;for(int x=1;x<=n;x++)if(b.t(x))v.push_back(x);return v;}
struct Plain{vector<int> p;vector<vector<int>> c;vector<vector<char>> d; // d[j]: the differences used in class j
  bool rec(size_t i){ // p: the points still to be placed from i on; in the symmetric case one point of each pair
    if(i==p.size())return true;
    for(size_t j=0;j<c.size();j++){const bool open=c[j].empty();
      for(int s=0;s<=SYM;s++){const int x=s?n+1-p[i]:p[i];size_t a=0;
        for(;a<c[j].size()&&!d[j][abs(x-c[j][a])];a++)d[j][abs(x-c[j][a])]=1;
        if(a==c[j].size()){c[j].push_back(x);if(rec(i+1))return true;c[j].pop_back();}
        while(a--)d[j][abs(x-c[j][a])]=0;}
      if(open)break;}
    return false;}
  Plain(const vector<int>&q,int k):p(q),c(k),d(k,vector<char>(64*W)){}};
int main(){
  Rng g{88172645463325252ull};int fail=0;long yes[2]={0},no[2]={0};
  for(int t=0;t<3000&&!fail;t++){
    SYM=t%2;const int Q=SYM?4:3;const int most=64*W-2;n=t%6<2?most-g.in(3):24+g.in(most-24);if(SYM)n&=~1;
    // points close together, at a random place of the board (or around its middle), so that both answers occur
    const int span=min(n,SYM?26+2*g.in(6):20+g.in(14)),size=SYM?10+g.in(5):15+g.in(8),lo=SYM?(n-span)/2+1:1+g.in(n-span+1);B R;
    for(int i=0;i<200&&R.pc()<(SYM?2*size:size);i++){const int x=lo+g.in(span);R.s(x);if(SYM)R.s(n+1-x);}
    const vector<int> p=points(R);
    double w4[64*W],w3[64*W],e4,e3;weights(R,w4,w3,e4,e3);int f3=0,f4=0;
    for(size_t a=0;a<p.size();a++)for(size_t b=a+1;b<p.size();b++)for(size_t c=a+1;c<p.size();c++){const int d=p[a]+p[b]-p[c];if(d==p[c])f3++;else if(d>p[c]&&d<=n&&R.t(d)&&c<b)f4++;}
    if(e3!=f3||e4!=f4){printf("FAIL weights: %g %g, want %d %d\n",e4,e3,f4,f3);fail=1;}
    vector<int> half;for(int x:p)if(!SYM||x<=n/2)half.push_back(x);
    const bool want=Plain(half,SYM?Q/2:Q).rec(0);
    Leaf L;const bool got=L.split(R,Q,1L<<40);(got?yes:no)[SYM]++;
    if(got!=want){printf("FAIL split: n %d SYM %d, %zu points: %d, want %d\n",n,SYM,p.size(),got,want);fail=1;}
    if(got){B u,z;bool ok=(int)L.res.size()==Q;for(const B&b:L.res){for(int i=0;i<W;i++){z.a[i]|=u.a[i]&b.a[i];u.a[i]|=b.a[i];}ok&=sidonSet(points(b));}
      if(SYM)for(const B&b:L.res){const B m=mir(b);ok&=!b.any()||count(L.res.begin(),L.res.end(),m)==1;}
      if(!ok||z.any()||!(u==R)){puts("FAIL split: not a partition of the points");fail=1;}}
  }
  printf("W = %d: %ld sets with a split, %ld without; symmetric: %ld with, %ld without\n",W,yes[0],no[0],yes[1],no[1]);
  if(!fail&&min({yes[0],no[0],yes[1],no[1]})<100){puts("FAIL: too few cases of one kind");fail=1;}
  puts(fail?"FAIL":"PASS");return fail;}
