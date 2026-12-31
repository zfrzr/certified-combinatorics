// openbrute FILE: for every line "q left | x1 x2 .." 1 if the points split into q Sidon sets, else 0. Point by point, without any bound (test of open_*.cpp).
#include <bits/stdc++.h>
using namespace std;
int q;vector<int> p;vector<vector<int>> c;vector<array<bool,300>> d;
bool rec(size_t i){
  if(i==p.size())return true;
  for(int j=0;j<q;j++){
    size_t a=0;while(a<c[j].size()&&!d[j][p[i]-c[j][a]])a++;   // increasing points: the differences to p[i] are distinct
    if(a==c[j].size()){
      for(int y:c[j])d[j][p[i]-y]=true;
      c[j].push_back(p[i]);if(rec(i+1))return true;c[j].pop_back();
      for(int y:c[j])d[j][p[i]-y]=false;
    }
    if(c[j].empty())break;
  }
  return false;
}
int main(int,char**v){
  ifstream f(v[1]);string l,bar;long left;
  while(getline(f,l)){stringstream s(l);s>>q>>left>>bar;p.clear();for(int x;s>>x;)p.push_back(x);sort(p.begin(),p.end());c.assign(q,{});d.assign(q,{});puts(rec(0)?"1":"0");}
}
