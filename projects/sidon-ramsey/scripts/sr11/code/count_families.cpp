// count_families.cpp -- how many families of a pairwise disjoint Sidon M-sets of [n] are there, task by task?
//
// Counting only: no short class is looked at, no cost, no search for a split. The numbers are compared with the "leaves" that the solver logs
// per task: a solver run that missed a family, or met one twice, shows a different number. No code is shared with the solver; the order below is
// the only thing taken from it (it decides which family belongs to which task):
//   sets     every shift, by 1 .. n - L, of every ruler of the file whose last mark L is at most n - 1; sorted by span, then by the point set read
//            as a number (point p is bit p)
//   tasks    the sets s with span(s) * a <= a (n - 1) - a (a - 1) that are not above their mirror image; numbered from 0 in list order
//   family   the task's set A and a - 1 sets after A in list order, all pairwise disjoint
//
// How it counts: below a set the later sets that are disjoint from it are numbered anew, and for every point a bit row says which of them hold
// that point. The sets that avoid set i are then the rows' complement, 512 sets at a time, and the last set of a family is never listed, only
// counted (population count). Up to FEW sets are compared pair by pair instead; from FEW to ROWS sets every set gets one row that names the
// later sets it avoids, and a family is a chain of ANDs of such rows.
// One cut (NOCUT=1 switches it off): a pairwise disjoint sets have a different left ends and a different right ends in [n], so their spans sum to at
// most ROOM = a (n - 1) - a (a - 1). The sets of a family come in order of span, so if the next one has span L and `left` sets are still to come with
// it, all of them have span L or more, and nothing is lost by stopping where (spans so far) + left * L > ROOM.
//
// usage: count_families n M rulers.txt a OUT [THREADS]        environment: STEP, OFF (only tasks t with t % STEP == OFF), TLO, THI (only TLO <= t < THI)
//   OUT gets one line "task set families" per finished task, in the order in which they end; tasks that OUT holds already are not counted again,
//   so a stopped run goes on where it was. Lines that start with '#' are comments. At the end the total goes to stdout.
// build: g++ -O3 -march=native -std=c++17 -pthread -o count_families count_families.cpp        (-DPLAIN: without the AVX-512 code, for comparison)
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__) && !defined(PLAIN)
#include <immintrin.h>
#define VEC 1
#endif
using namespace std;
typedef unsigned long long u64;
struct Set { u64 w[3]; };                       // point p = bit p, 1 <= p <= n < 192
static const int FEW = 20, ROWS = 8192;
static int n, M, a;
static vector<Set> S;                           // all sets in list order
static vector<unsigned char> pts;               // their points, M each
static vector<int> span_;                       // their spans, ascending
static long long ROOM;                          // see above
static u64 FROM[512][8];                        // FROM[k]: the bits k .. 511 of a block

static bool meet(const Set& x, const Set& y) { return ((x.w[0] & y.w[0]) | (x.w[1] & y.w[1]) | (x.w[2] & y.w[2])) != 0; }
static bool below(const Set& x, const Set& y) { for (int q = 2; q >= 0; q--) if (x.w[q] != y.w[q]) return x.w[q] < y.w[q]; return false; }
static Set mirror(const Set& x) { Set r{{0, 0, 0}}; for (int p = 1; p <= n; p++) if (x.w[p >> 6] >> (p & 63) & 1) { int q = n + 1 - p; r.w[q >> 6] |= 1ULL << (q & 63); } return r; }

struct Level {                                  // m sets, numbered 0 .. m-1 in list order, and a bit row of W words for every point
  vector<int> id; vector<u64> row, all; int m = 0, W = 0;
  void build() {
    m = (int)id.size(); W = (m + 511) / 512 * 8; row.assign((size_t)(n + 1) * W, 0); all.assign(W, 0);
    for (int i = 0; i < m; i++) { const unsigned char* p = &pts[(size_t)id[i] * M]; const u64 b = 1ULL << (i & 63); const int v = i >> 6; all[v] |= b; for (int q = 0; q < M; q++) row[(size_t)p[q] * W + v] |= b; } }
};
struct Counter {
  Level lev[16]; vector<u64> keep[16]; vector<int> small[16];
  // the sets j > i of level L that avoid set i: how many; with KEEP their bits go to C
  template <bool KEEP> static long long later(const Level& L, int i, u64* C) {
    const unsigned char* p = &pts[(size_t)L.id[i] * M]; const int W = L.W, b = (i + 1) >> 9; const u64* r[32]; for (int q = 0; q < M; q++) r[q] = &L.row[(size_t)p[q] * W];
    long long c = 0;
    for (int v = b * 8; v < W; v += 8) {
#ifdef VEC
      __m512i o = _mm512_loadu_si512(r[0] + v); for (int q = 1; q < M; q++) o = _mm512_or_si512(o, _mm512_loadu_si512(r[q] + v));
      __m512i x = _mm512_andnot_si512(o, _mm512_loadu_si512(&L.all[v])); if (v == b * 8) x = _mm512_and_si512(x, _mm512_loadu_si512(FROM[(i + 1) & 511]));
      c += _mm512_reduce_add_epi64(_mm512_popcnt_epi64(x)); if (KEEP) _mm512_storeu_si512(C + v, x);
#else
      for (int j = 0; j < 8; j++) { u64 o = 0; for (int q = 0; q < M; q++) o |= r[q][v + j]; u64 x = L.all[v + j] & ~o; if (v == b * 8) x &= FROM[(i + 1) & 511][j]; c += __builtin_popcountll(x); if (KEEP) C[v + j] = x; }
#endif
    }
    return c; }
  // families of `left` pairwise disjoint sets out of the c sets id[0..c-1], pair by pair
  long long few(int left, const int* id, int c, int depth) {                  // (no cut here: these are few)
    long long t = 0; vector<int>& N = small[depth]; if ((int)N.size() < FEW) N.resize(FEW);
    for (int i = 0; i + left <= c; i++) { int k = 0; const Set& s = S[id[i]];
      if (left == 2) { for (int j = i + 1; j < c; j++) t += !meet(s, S[id[j]]); continue; }
      for (int j = i + 1; j < c; j++) if (!meet(s, S[id[j]])) N[k++] = id[j];
      if (k >= left - 1) t += few(left - 1, N.data(), k, depth + 1); }
    return t; }
  // a level of at most ROWS sets: avoid row i = the sets j > i that avoid set i; a family is then a chain of ANDs of such rows
  vector<u64> avoid; vector<u64> X[16];
  const int* cid = nullptr;                                                   // the list positions of the sets of that level
  // families of `left` >= 2 sets among the sets of x (no bit before word `from`); sum = the spans of the sets chosen so far
  long long chain(int left, const u64* x, int W, int from, int depth, long long sp) {
    long long t = 0; vector<u64>& Z = X[depth]; if (left > 2 && (int)Z.size() < W) Z.resize(W);
#ifdef VEC
    __m512i sum = _mm512_setzero_si512();
#endif
    for (int v = from; v < W; v++) for (u64 y = x[v]; y; y &= y - 1) { const int i = (v << 6) + __builtin_ctzll(y), L = span_[cid[i]]; if (sp + (long long)left * L > ROOM) { v = W; break; }
      const u64* r = &avoid[(size_t)i * W]; const int b0 = v & ~7;
      if (left == 2) {
#ifdef VEC
        for (int b = b0; b < W; b += 8) sum = _mm512_add_epi64(sum, _mm512_popcnt_epi64(_mm512_and_si512(_mm512_loadu_si512(x + b), _mm512_loadu_si512(r + b))));
#else
        for (int j = b0; j < W; j++) t += __builtin_popcountll(x[j] & r[j]);
#endif
        continue; }
      u64* z = Z.data(); int c = 0; for (int j = b0; j < W; j++) { z[j] = x[j] & r[j]; c += __builtin_popcountll(z[j]); }
      if (c >= left - 1) t += chain(left - 1, z, W, b0, depth + 1, sp + L); }
#ifdef VEC
    t += _mm512_reduce_add_epi64(sum);
#endif
    return t; }
  // families of `left` >= 2 pairwise disjoint sets of level L
  long long families(int left, const Level& L, int depth, long long sp) {
    long long t = 0; if (L.m < left) return 0;
    if (left == 2) { for (int i = 0; i < L.m; i++) t += later<false>(L, i, nullptr); return t; }
    if (L.m <= ROWS) { avoid.assign((size_t)L.m * L.W, 0); for (int i = 0; i < L.m; i++) later<true>(L, i, &avoid[(size_t)i * L.W]);
      cid = L.id.data(); return chain(left, L.all.data(), L.W, 0, 0, sp); }
    vector<u64>& C = keep[depth]; if ((int)C.size() < L.W) C.resize(L.W); Level& Y = lev[depth + 1];
    for (int i = 0; i + left <= L.m; i++) { const int s = span_[L.id[i]]; if (sp + (long long)left * s > ROOM) break;
      const long long c = later<true>(L, i, C.data()); if (c < left - 1) continue;
      Y.id.clear(); for (int v = ((i + 1) >> 9) * 8; v < L.W; v++) for (u64 x = C[v]; x; x &= x - 1) Y.id.push_back(L.id[(v << 6) + __builtin_ctzll(x)]);
      if (c <= FEW) t += few(left - 1, Y.id.data(), (int)c, 0); else { Y.build(); t += families(left - 1, Y, depth + 1, sp + s); } }
    return t; }
  long long task(int ia) {                      // the families whose first set is S[ia]
    if (a == 1) return 1;
    Level& X = lev[0]; X.id.clear(); for (int j = ia + 1; j < (int)S.size(); j++) if (!meet(S[ia], S[j])) X.id.push_back(j);
    if (a == 2) return (long long)X.id.size();
    X.build(); return families(a - 1, X, 0, span_[ia]); }
};
int main(int argc, char** argv) {
  if (argc < 6) { fprintf(stderr, "usage: count_families n M rulers.txt a OUT [THREADS]\n"); return 2; }
  n = atoi(argv[1]); M = atoi(argv[2]); a = atoi(argv[4]); const string out = argv[5]; const int T = argc > 6 ? atoi(argv[6]) : 4;
  auto env = [](const char* k, long long d) { const char* v = getenv(k); return v ? atoll(v) : d; };
  const long long step = env("STEP", 1), off = env("OFF", 0), tlo = env("TLO", 0), thi = env("THI", 1LL << 60);
  if (n < 1 || n > 190 || M < 1 || M > 32 || a < 1 || a > 14) { fprintf(stderr, "count_families: numbers out of range\n"); return 2; }
  for (int k = 0; k < 512; k++) for (int j = 0; j < 8; j++) FROM[k][j] = j * 64 >= k ? ~0ULL : (j + 1) * 64 <= k ? 0 : ~0ULL << (k & 63);
  FILE* f = fopen(argv[3], "r"); if (!f) { fprintf(stderr, "count_families: cannot open %s\n", argv[3]); return 2; }
  vector<pair<int, Set>> A; vector<int> v(M); long long rulers = 0;
  while (true) { int got = 0; while (got < M && fscanf(f, "%d", &v[got]) == 1) got++; if (got < M) { if (got) { fprintf(stderr, "count_families: the last ruler is cut off\n"); return 2; } break; }
    if (v[0] != 0 || !is_sorted(v.begin(), v.end())) { fprintf(stderr, "count_families: a ruler does not start with 0 or is not sorted\n"); return 2; }
    { vector<char> seen(v[M - 1] + 1, 0); for (int i = 0; i < M; i++) for (int j = i + 1; j < M; j++) { int d = v[j] - v[i]; if (d == 0 || seen[d]) { fprintf(stderr, "count_families: a line of the file is no ruler\n"); return 2; } seen[d] = 1; } }
    if (v[M - 1] > n - 1) continue;
    rulers++; for (int o = 1; o + v[M - 1] <= n; o++) { Set s{{0, 0, 0}}; for (int x : v) s.w[(x + o) >> 6] |= 1ULL << ((x + o) & 63); A.push_back({v[M - 1], s}); } }
  fclose(f);
  sort(A.begin(), A.end(), [](const pair<int, Set>& x, const pair<int, Set>& y) { return x.first != y.first ? x.first < y.first : below(x.second, y.second); });
  for (size_t i = 1; i < A.size(); i++) if (!memcmp(&A[i].second, &A[i - 1].second, sizeof(Set))) { fprintf(stderr, "count_families: a set occurs twice\n"); return 2; }
  vector<int> tasks; const long long room = (long long)a * (n - 1) - (long long)a * (a - 1);
  ROOM = getenv("NOCUT") ? 1LL << 60 : room;
  for (auto& x : A) { S.push_back(x.second); span_.push_back(x.first); for (int p = 1; p <= n; p++) if (x.second.w[p >> 6] >> (p & 63) & 1) pts.push_back((unsigned char)p); }
  for (int i = 0; i < (int)A.size(); i++) if ((long long)A[i].first * a <= room && !below(mirror(S[i]), S[i])) tasks.push_back(i);
  vector<long long> done(tasks.size(), -1); long long had = 0;
  if (FILE* g = fopen(out.c_str(), "r")) { char l[256]; long long t, s, c; while (fgets(l, sizeof l, g)) if (l[0] != '#' && strchr(l, '\n') && sscanf(l, "%lld %lld %lld", &t, &s, &c) == 3) {
      if (t < 0 || t >= (long long)tasks.size() || tasks[t] != s || (done[t] >= 0 && done[t] != c)) { fprintf(stderr, "count_families: %s holds a line that does not belong to this count: %s", out.c_str(), l); return 2; } had += done[t] < 0; done[t] = c; } fclose(g); }
  FILE* o = fopen(out.c_str(), "a"); if (!o) { fprintf(stderr, "count_families: cannot write %s\n", out.c_str()); return 2; }
  printf("# count_families n=%d M=%d a=%d step=%lld off=%lld: rulers %lld, sets %zu, tasks %zu, %lld of them counted before, %d threads\n", n, M, a, step, off, rulers, S.size(), tasks.size(), had, T); fflush(stdout);
  if (!had) fprintf(o, "\n# count_families n=%d M=%d a=%d: rulers %lld, sets %zu, tasks %zu; task set families\n", n, M, a, rulers, S.size(), tasks.size());
  atomic<size_t> next(0); mutex mu; const auto t0 = chrono::steady_clock::now(); vector<thread> th;
  for (int q = 0; q < T; q++) th.emplace_back([&] { Counter* K = new Counter;
    for (size_t t; (t = next++) < tasks.size();) { if (done[t] >= 0 || (long long)t % step != off || (long long)t < tlo || (long long)t >= thi) continue;
      const long long c = K->task(tasks[t]); lock_guard<mutex> g(mu); done[t] = c; fprintf(o, "%zu %d %lld\n", t, tasks[t], c); fflush(o); }
    delete K; });
  for (auto& t : th) t.join();
  long long tot = 0, k = 0; for (size_t t = 0; t < tasks.size(); t++) if (done[t] >= 0) tot += done[t], k++;
  printf("# counted %lld of %zu tasks, families %lld, %.1f s\n", k, tasks.size(), tot, chrono::duration<double>(chrono::steady_clock::now() - t0).count());
  return ferror(o) || fclose(o) ? 3 : 0;
}
