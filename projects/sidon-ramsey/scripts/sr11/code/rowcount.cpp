// rowcount.cpp TASK MOD REM: leaves of a task of 3x14 + 8x13 of [146], counted under two numberings of its rows
//   A: every later 14-set disjoint from the task's set gets a number      B: only those that are disjoint from at least one other such set
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u; static const int n = 146; struct M3 { u a, b, c; }; struct E { int span; M3 m; };
static bool meets(const M3& x, const M3& y) { return (x.a & y.a) | (x.b & y.b) | (x.c & y.c); }
static void put(M3& m, int p) { (p < 64 ? m.a : p < 128 ? m.b : m.c) |= 1ull << (p & 63); } static bool has(const M3& m, int p) { return (p < 64 ? m.a >> p : p < 128 ? m.b >> (p - 64) : m.c >> (p - 128)) & 1; }
int main(int ac, char** av) {
  int t = atoi(av[2]), MOD = atoi(av[3]), REM = atoi(av[4]); vector<E> S; FILE* fp = fopen(av[1], "r"); char line[4096];
  while (fgets(line, sizeof line, fp)) { vector<int> v; char *p = line, *q; for (;;) { long x = strtol(p, &q, 10); if (q == p) break; v.push_back((int)x); p = q; } if (v.size() != 14) continue; int lo = v[0]; for (int& x : v) x -= lo; if (v.back() > n - 1) continue; for (int off = 1; off <= n - v.back(); off++) { E e; e.span = v.back(); e.m = {0, 0, 0}; for (int x : v) put(e.m, x + off); S.push_back(e); } }
  sort(S.begin(), S.end(), [](const E& x, const E& y) { return x.span != y.span ? x.span < y.span : x.m.c != y.m.c ? x.m.c < y.m.c : x.m.b != y.m.b ? x.m.b < y.m.b : x.m.a < y.m.a; });
  vector<int> task; for (int i = 0; i < (int)S.size(); i++) { if (S[i].span * 3 > 3 * (n - 1) - 6) break; M3 r = {0, 0, 0}, m = S[i].m; for (int p = 1; p <= n; p++) if (has(m, p)) put(r, n + 1 - p); if (r.c != m.c ? r.c < m.c : r.b != m.b ? r.b < m.b : r.a < m.a) continue; task.push_back(i); }
  const E A = S[task[t]]; vector<int> P; for (int x = task[t] + 1; x < (int)S.size(); x++) if (!meets(S[x].m, A.m)) P.push_back(x);
  const int N = P.size(); vector<int> later(N), deg(N); vector<M3> Q(N); for (int i = 0; i < N; i++) Q[i] = S[P[i]].m;
  #pragma omp parallel for schedule(dynamic, 64)
  for (int i = 0; i < N; i++) { int c = 0, d = 0; for (int j = 0; j < N; j++) if (j != i && !meets(Q[i], Q[j])) { d++; if (j > i) c++; } later[i] = c; deg[i] = d; }
  long tot = 0, rows = 0, la = 0, ra = 0, lb = 0, rb = 0; int kb = 0, zero = 0; for (int i = 0; i < N; i++) { tot += later[i]; rows += later[i] > 0; if (i % MOD == REM && later[i]) la += later[i], ra++; if (deg[i]) { if (kb % MOD == REM && later[i]) lb += later[i], rb++; kb++; } else zero++; }
  printf("task %d span %d: %d later sets avoid it, %d of them without any partner; rows with leaves %ld, leaves %ld; class %d mod %d: numbering A rows %ld leaves %ld, numbering B rows %ld leaves %ld\n", t, A.span, N, zero, rows, tot, REM, MOD, ra, la, rb, lb);
}
