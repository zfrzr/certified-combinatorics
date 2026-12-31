// mirror.cpp -- splits of [n] into k Sidon sets equal to their mirror image under x -> n+1-x (n, k even). Some
// classes are fixed (short rulers with more marks than the average class), the next ones come from lists of rulers, the last four classes
// (two and their mirror images) are found exactly by leaf.h. One line of the file FIXED is one choice of fixed classes, "cost : x1 x2 .. / y1 y2 ..", given
// as points of the board; their mirror images are classes too. For every line all families of listed sets with total cost <= TOT are made (at most SEC
// seconds), and those with score >= CUT are solved from the best down, at most MAXS of them. Lines are worked on in parallel. Stops at the first split.
// usage: MIX=a:b KMAX=x:y TOT=t CUT=c SEC=s MAXS=m mirror n k seconds threads FIXED K:rulers.bin [K:rulers.bin ..]
//   Lists: 16-bit marks (ruler_bin.py). Build: g++ -O3 -ffast-math -march=native -fopenmp -DW=w, n < 64 w.
//   k odd: the classes come in mirror pairs but for the last three, which are found by leaf.h without symmetry.
//   MIX: number of sets from each list, a+b+.. = k/2 - 2 - (fixed classes per line); KMAX: largest cost of a set of each list; TOT includes the fixed classes.
#include "leaf.h"
static const int U42[42]={100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static const int HW=(W+1)/2; // words of a folded set (x and n+1-x are one bit)
struct Ls{vector<u> a[HW];vector<int> id;size_t n=0;void need(size_t m){if(id.size()<m+16){m+=m/4+16;for(auto&v:a)v.resize(m);id.resize(m);}}};
static size_t filt(const Ls&s,size_t from,const u*q,Ls&o){o.need(s.n-from);size_t m=0;__m512i Q[HW];for(int v=0;v<HW;v++)Q[v]=_mm512_set1_epi64(q[v]);
  for(size_t j=from;j<s.n;j+=8){__m512i x[HW],t=_mm512_setzero_si512();for(int v=0;v<HW;v++){x[v]=_mm512_loadu_si512(&s.a[v][j]);t=_mm512_ternarylogic_epi64(t,x[v],Q[v],0xf8);} // t |= x & Q
    __mmask8 g=_mm512_testn_epi64_mask(t,t);if(s.n-j<8)g&=(1u<<(s.n-j))-1;if(!g)continue;for(int v=0;v<HW;v++)_mm512_storeu_si512(&o.a[v][m],_mm512_maskz_compress_epi64(g,x[v]));
    _mm256_storeu_si256((__m256i*)&o.id[m],_mm256_maskz_compress_epi32(g,_mm256_loadu_si256((const __m256i*)&s.id[j])));m+=__builtin_popcount(g);}return o.n=m;}
static vector<B> sets;static vector<unsigned char> kind;static vector<float> cost;static double TOT=1e9,CUT=-7,SEC=5;static size_t MAXS=50;static long long NODES=100000000;static int J,h;static vector<int> mix,ks; // ks[d]: list of the d-th class
static size_t first(const Ls&s,int d){if(d>=J)return 0;size_t i=0,e=s.n;while(i<e){const size_t m=(i+e)/2;if(kind[s.id[m]]<ks[d])i=m+1;else e=m;}return i;} // first member of s that may be class d
static void take2(B&R,const B&A){const B m=mir(A);for(int i=0;i<W;i++)R.a[i]&=~(A.a[i]|m.a[i]);}
struct Fix{double c;vector<B> cl;u m[HW];};struct Fam{double sc;int ch[12];};
struct Th{const Fix*fx;B R0;vector<Fam> fam;Ls l[16];int ch[16];long long made=0,solved=0,cap=0;double top=-1e9;map<int,long long> hist;Leaf L;
  B rest(const int*c){B R=R0;for(int i=0;i<J;i++)take2(R,sets[c[i]]);return R;}
  void end(){made++;const double sc=score(rest(ch),LQ);top=max(top,sc);hist[(int)floor(-sc*4)]++;if(sc>=CUT){Fam f;f.sc=sc;copy(ch,ch+J,f.ch);fam.push_back(f);}}
  // c: cost of the classes before d. The sets of a list come in order of cost, so all later ones cost at least as much as the current one.
  bool rec(const Ls&s,int d,double stop,double c){double tail=c;int same=0;for(int j=d;j<J;j++){if(ks[j]==ks[d]){same++;continue;}const size_t i=first(s,j);if(i==s.n)return true;tail+=cost[s.id[i]];}
    for(size_t i=first(s,d);i<s.n;i++){ch[d]=s.id[i];if(kind[ch[d]]!=ks[d]||tail+same*cost[ch[d]]>TOT)return true;if(d==J-1){end();continue;}
      u q[HW];for(int v=0;v<HW;v++)q[v]=s.a[v][i];if(filt(s,max(i+1,first(s,d+1)),q,l[d+1])>=(size_t)(J-1-d)&&!rec(l[d+1],d+1,stop,c+cost[ch[d]]))return false;if(done||now()>stop)return false;}return true;}
  bool run(const Fix&f,const Ls&A,double tend){fx=&f;R0=B();for(int x=1;x<=n;x++)R0.s(x);for(const B&b:f.cl)take2(R0,b);fam.clear();filt(A,0,f.m,l[0]);const bool full=rec(l[0],0,min(tend,now()+SEC),f.c);
    sort(fam.begin(),fam.end(),[](const Fam&x,const Fam&y){return x.sc>y.sc;});if(fam.size()>MAXS)fam.resize(MAXS);
    for(const Fam&g:fam){if(done||now()>tend)break;solved++;const bool y=L.split(rest(g.ch),LQ,NODES);cap+=L.nodes>L.lim;
      if(y){vector<B> cl;for(const B&b:f.cl){cl.push_back(b);cl.push_back(mir(b));}for(int i=0;i<J;i++){cl.push_back(sets[g.ch[i]]);cl.push_back(mir(sets[g.ch[i]]));}cl.insert(cl.end(),L.res.begin(),L.res.end());out(cl);}}
    return full;}};
int main(int c,char**a){if(c<7){puts("usage: mirror n k seconds threads FIXED K:rulers.bin ..");return 2;}
  n=atoi(a[1]);k=atoi(a[2]);const double sec=atof(a[3]);const int th=atoi(a[4]);SYM=k%2==0;LQ=SYM?4:3;G=SYM?1.4:1.25;auto ev=[](const char*s,double d){const char*e=getenv(s);return e?atof(e):d;};G=ev("G",G);TOT=ev("TOT",TOT);CUT=ev("CUT",CUT);SEC=ev("SEC",SEC);MAXS=ev("MAXS",MAXS);NODES=ev("NODES",NODES);
  auto nums=[](const char*e){vector<double> v;if(e){stringstream s(e);string t;while(getline(s,t,':'))v.push_back(stod(t));}return v;};const vector<double> km=nums(getenv("KMAX"));for(double x:nums(getenv("MIX")))mix.push_back(x);
  for(size_t i=0;i<mix.size();i++)for(int j=0;j<mix[i];j++)ks.push_back(i);J=ks.size();h=n/2;if(n%2||n>=64*W||J<1||J>12||(int)mix.size()>c-6){puts("bad arguments");return 2;}
  vector<double> w(n+1);double mean=0;for(int x=1;x<=n;x++)mean+=(w[x]=U42[(int)floor(min(x-1,n-x)*40.0/((n-1)/2)+.5)])/n;t0=now();
  vector<Fix> F;{ifstream f(a[5]);string line;while(getline(f,line)){Fix q{0,{},{}};stringstream s(line.substr(line.find(':')+1));string l;while(getline(s,l,'/')){stringstream z(l);int x;vector<int> p;set<int> df;B b;
      while(z>>x){if(x<1||x>n){puts("bad point in FIXED");return 2;}for(int y:p)if(!df.insert(abs(x-y)).second){puts("a fixed class is not a Sidon set");return 2;}p.push_back(x);b.s(x);q.c+=w[x]-mean;x=min(x,n+1-x)-1;if(q.m[x>>6]>>(x&63)&1){puts("fixed classes or mirror images meet");return 2;}q.m[x>>6]|=1ull<<(x&63);}q.cl.push_back(b);}
    if((int)q.cl.size()+J!=(k-LQ)/2){puts("MIX and the fixed classes must add up to (k-LQ)/2");return 2;}F.push_back(q);}}
  Ls A;for(int f=6;f<c;f++){int K;char fn[500];if(sscanf(a[f],"%d:%499s",&K,fn)!=2)return 2;FILE*P=fopen(fn,"rb");if(!P){perror(fn);return 2;}vector<unsigned short> r(K);set<array<u,HW>> seen;struct E{float q;array<u,HW> m;B s;};vector<E> cs;const double kmax=f-6<(int)km.size()?km[f-6]:1e9;
    while(fread(r.data(),2,K,P)==(size_t)K){int i=0;while(i<K&&r[i]==r[K-1]-r[K-1-i])i++;if(i<K&&r[i]>r[K-1]-r[K-1-i])continue; // one of a ruler and its mirror image
      for(int t=1;t+r[K-1]<=n;t++){array<u,HW> m{};int pc=0;double q=0;B s;for(int j=0;j<K;j++){const int x=r[j]+t,y=min(x,n+1-x)-1;m[y>>6]|=1ull<<(y&63);q+=w[x]-mean;s.s(x);}
        if(q>kmax||([&]{for(u z:m)pc+=__builtin_popcountll(z);return pc;}())<K||!seen.insert(m).second)continue;cs.push_back({(float)q,m,s});}}
    fclose(P);stable_sort(cs.begin(),cs.end(),[](const E&x,const E&y){return x.q<y.q;});for(const E&e:cs){A.need(A.n+1);for(int v=0;v<HW;v++)A.a[v][A.n]=e.m[v];A.id[A.n++]=sets.size();sets.push_back(e.s);kind.push_back(f-6);cost.push_back(e.q);}fprintf(stderr,"%zu sets of %d points\n",cs.size(),K);}
  vector<Th> T(th);const double tl=now(),tend=tl+sec;int did=0,cut=0;
  #pragma omp parallel for num_threads(th) schedule(dynamic,1)
  for(size_t i=0;i<F.size();i++){if(done||now()>tend)continue;const bool full=T[omp_get_thread_num()].run(F[i],A,tend);
    #pragma omp critical
    {did++;cut+=!full;}}
  if(!done)printf("NONE n=%d k=%d\n",n,k);long long m=0,s=0,p=0;double top=-1e9;map<int,long long> H;for(auto&t:T){m+=t.made;s+=t.solved;p+=t.cap;top=max(top,t.top);for(auto&q:t.hist)H[q.first]+=q.second;}
  fprintf(stderr,"%d of %zu choices (%d cut short), %.0f s after %.0f s of loading, leaves %lld solved %lld capped %lld top score %.2f; scores",did,F.size(),cut,now()-tl,tl-t0,m,s,p,top);int z=0;for(auto&q:H)if(z++<10)fprintf(stderr," %.2f:%lld",-q.first/4.,q.second);fputs("\n",stderr);}
