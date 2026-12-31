// pack.cpp -- choices of F disjoint short rulers on [n] with many points, for anneal.cpp and anneal2.cpp (CHOICES=file). Annealing: leave out 1 to 3 of the F sets, list all
// placements that fit in the free points, put back the best disjoint ones (with noise). Value: PT * points - cost (cost of mirror.cpp).
// usage: pack n F seconds threads seed KEEP OUT DIR/alg19 DIR/alg20 ..   env: CMAX largest cost of a set (60), PT (150), T (60). OUT: one choice a line, sets divided by /
// Build: g++ -std=c++20 -O3 -march=native -fopenmp -DW=7 pack.cpp -o pack
#include "leaf.h"
static const int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
struct S{B b;float v;};
static bool hit(const B&a,const B&b){u z=0;for(int i=0;i<W;i++)z|=a.a[i]&b.a[i];return z;}
int main(int c,char**a){if(c<9){puts("usage: pack n F seconds threads seed KEEP OUT alg..");return 2;}n=atoi(a[1]);const int F=atoi(a[2]);const double sec=atof(a[3]);const int th=atoi(a[4]);const u seed=atoll(a[5]);const size_t keep=atoll(a[6]);
  auto ev=[](const char*s,double d){const char*e=getenv(s);return e?atof(e):d;};const double CM=ev("CMAX",60),PT=ev("PT",150),T0=ev("T",60);if(n>=64*W||F<3||F>20)return 2;
  vector<double> w(n+1);double mean=0;for(int x=1;x<=n;x++)mean+=(w[x]=U42[(int)floor(min(x-1,n-x)*40.0/((n-1)/2)+.5)])/n;
  vector<S> P;for(int f=8;f<c;f++){ifstream in(a[f]);string l;while(getline(in,l)){stringstream z(l);vector<int> r;int x;while(z>>x)r.push_back(x);if(r.empty())continue;
      for(int t=1;t+r.back()<=n;t++){double q=0;for(int y:r)q+=w[y+t]-mean;if(q>CM)continue;S s;for(int y:r)s.b.s(y+t);s.v=PT*r.size()-q;P.push_back(s);}}}
  sort(P.begin(),P.end(),[](const S&x,const S&y){return x.v!=y.v?x.v>y.v:memcmp(&x.b,&y.b,sizeof(B))<0;});P.erase(unique(P.begin(),P.end(),[](const S&x,const S&y){return x.b==y.b;}),P.end());
  const size_t N=P.size();fprintf(stderr,"%zu placements\n",N);vector<array<u,W>> M(N);for(size_t i=0;i<N;i++)for(int j=0;j<W;j++)M[i][j]=P[i].b.a[j];
  t0=now();map<array<u,W>,pair<double,vector<int>>> best;double floorv=-1e9;long long mv=0;
  #pragma omp parallel num_threads(th)
  {Rng g{seed*1000003+omp_get_thread_num()*7919+12345};for(int i=0;i<9;i++)g.next();vector<int> cur,fit;B occ;double val=0;double T=T0;long long my=0;
    auto fits=[&](const B&o){fit.clear();for(size_t i=0;i<N;i++){const u*m=M[i].data();if((m[3]&o.a[3])|(m[2]&o.a[2])|(m[4]&o.a[4]))continue;u z=0;for(int j=0;j<W;j++)z|=m[j]&o.a[j];if(!z)fit.push_back(i);}};
    double tcyc=now();
    while(now()-t0<sec){my++;
      if(now()-tcyc>30){cur.clear();occ=B();val=0;tcyc=now();} // new start every 30 s, cooling inside
      T=T0*max(.15,1-(now()-tcyc)/25);
      const int have=cur.size();int r=have<F?min(have,g.in(2)):1+g.in(3);B o=occ;vector<int> rest=cur;for(int i=0;i<r;i++){const int j=g.in(rest.size());for(int q=0;q<W;q++)o.a[q]&=~P[rest[j]].b.a[q];rest[j]=rest.back();rest.pop_back();}
      if(have==0){const int i=(int)(g.f()*g.f()*N);rest.push_back(i);for(int q=0;q<W;q++)o.a[q]|=P[i].b.a[q];}
      fits(o);const int need=min(F-(int)rest.size(),have<F?r+1:r);
      // best disjoint choice of up to `need` sets, noisy values, few branches
      vector<pair<double,int>> cand;for(int i:fit)cand.push_back({P[i].v+T*-log(-log(g.f()+1e-12)+1e-12),i});const size_t lim=min<size_t>(cand.size(),400);partial_sort(cand.begin(),cand.begin()+lim,cand.end(),greater<>());cand.resize(lim);
      double bv=0;vector<int> bs,ch;function<void(size_t,const B&,double)> go=[&](size_t from,const B&oo,double v){const int d=ch.size();if(d>(int)bs.size()||(d==(int)bs.size()&&v>bv)){bs=ch;bv=v;}if(d==need)return;int br=0;
        for(size_t i=from;i<cand.size()&&br<(d==0?60:12);i++){if((int)bs.size()==need&&v+(need-d)*cand[i].first<=bv)return;if(hit(P[cand[i].second].b,oo))continue;br++;B p=oo;for(int q=0;q<W;q++)p.a[q]|=P[cand[i].second].b.a[q];ch.push_back(cand[i].second);go(i+1,p,v+cand[i].first);ch.pop_back();}};
      go(0,o,0);vector<int> nx=rest;for(int i:bs)nx.push_back(i);double nv=0;for(int i:nx)nv+=P[i].v;if((int)nx.size()<have)continue;
      if((int)nx.size()>have||nv>=val||g.f()<exp((nv-val)/T)){cur=nx;val=nv;occ=B();for(int i:cur)for(int q=0;q<W;q++)occ.a[q]|=P[i].b.a[q];
        if((int)cur.size()==F){
          #pragma omp critical
          {if(val>floorv||best.size()<keep){array<u,W> k;copy(occ.a,occ.a+W,k.begin());best.emplace(k,make_pair(val,cur));if(best.size()>2*keep){vector<double> v;for(auto&q:best)v.push_back(q.second.first);nth_element(v.begin(),v.begin()+keep,v.end(),greater<>());floorv=v[keep];for(auto it=best.begin();it!=best.end();)it=it->second.first<floorv?best.erase(it):next(it);}}}
        }}}
    #pragma omp atomic
    mv+=my;}
  vector<pair<double,vector<int>>> R;for(auto&q:best)R.push_back(q.second);sort(R.rbegin(),R.rend());if(R.size()>keep)R.resize(keep);FILE*o=fopen(a[7],"w");map<int,int> h;
  for(auto&q:R){int p=0;for(size_t i=0;i<q.second.size();i++){int z[64*W],m=pts(P[q.second[i]].b,z);p+=m;for(int j=0;j<m;j++)fprintf(o,"%d ",z[j]);fputs(i+1<q.second.size()?"/ ":"\n",o);}h[p]++;}fclose(o);
  fprintf(stderr,"%lld moves, %zu choices of %d sets, best value %.0f; points:number",mv,R.size(),F,R.empty()?0:R[0].first);for(auto&q:h)fprintf(stderr," %d:%d",q.first,q.second);fputs("\n",stderr);}
