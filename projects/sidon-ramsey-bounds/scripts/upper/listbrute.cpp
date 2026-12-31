// listbrute n K cap OUT: all Sidon K-subsets of [n] of cost <= cap, by plain extension point by point without any bound (test of gencat.cpp and cat_lists.cpp).
// OUT: one set a line, sorted. Prints the number of Sidon K-subsets of any cost and of cost <= cap.
#include <bits/stdc++.h>
using namespace std;
int n,K,cap,w[300];long long all=0;vector<int> c;bool d[300];vector<vector<int>> S;
void go(int from,int cost){
  if((int)c.size()==K){all++;if(cost<=cap)S.push_back(c);return;}
  for(int x=from;x<=n;x++){
    size_t i=0;while(i<c.size()&&!d[x-c[i]])i++;   // new differences x - c[i] are distinct from each other
    if(i<c.size())continue;
    for(int y:c)d[x-y]=true;
    c.push_back(x);go(x+1,cost+w[x]);c.pop_back();
    for(int y:c)d[x-y]=false;
  }
}
int main(int argc,char**v){
  if(argc!=5){fprintf(stderr,"usage: listbrute n K cap OUT\n");return 2;}
  n=atoi(v[1]);K=atoi(v[2]);cap=atoi(v[3]);
  const int u[41]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0};
  for(int x=1;x<=n;x++){const int h=(n-1)/2,m=min(x-1,n-x);w[x]=u[(80*m+h)/(2*h)];} // floor(40 m / h + 1/2) in integers
  go(1,0);sort(S.begin(),S.end());ofstream f(v[4]);
  for(auto&s:S){for(int x:s)f<<x<<' ';f<<'\n';}
  printf("%lld %zu\n",all,S.size());
}
