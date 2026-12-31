// mixbrute n: number of partitions of [n] into 4 Sidon sets up to reflection, by sizes; plain backtracking (test of mix.cpp).
#include <bits/stdc++.h>
using namespace std;int n;map<string,long long> H;vector<vector<int>> c;
void go(int x){if(x>n){string s;vector<int>z;for(auto&a:c)z.push_back(a.size());sort(z.rbegin(),z.rend());for(int y:z)s+=to_string(y)+" ";H[s]++;vector<vector<int>>p=c,q=c;for(auto&a:q){for(int&y:a)y=n+1-y;sort(a.begin(),a.end());}sort(p.begin(),p.end());sort(q.begin(),q.end());if(p==q)H[s]++;return;}
 auto ok=[&](vector<int>&a){set<int>d;vector<int>b=a;b.push_back(x);for(size_t i=0;i<b.size();i++)for(size_t j=0;j<i;j++)if(!d.insert(b[i]-b[j]).second)return false;return true;};
 for(size_t i=0;i<c.size();i++)if(ok(c[i])){c[i].push_back(x);go(x+1);c[i].pop_back();}
 if(c.size()<4){c.push_back({x});go(x+1);c.pop_back();}}
int main(int a,char**v){n=atoi(v[1]);int m=4;go(1);long long t=0;for(auto&h:H){int k=count(h.first.begin(),h.first.end(),' ');if(k==m){printf("%s: %lld\n",h.first.c_str(),h.second/2);t+=h.second/2;}}printf("total 4 classes %lld\n",t);}
