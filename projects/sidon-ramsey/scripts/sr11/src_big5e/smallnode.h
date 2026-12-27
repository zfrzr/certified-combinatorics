// smallnode.h -- complete decision of a node with few classes left: can a set U of at most 64 points be split into a Sidon sets of tA points and b Sidon
// sets of tB points (tA > tB)? Used in place of the general solver where the rule with the cost lists hands a node over (--smallnodes).
//
// Method. Every point has a weight >= 0; the cost of a set is the sum of its weights; W = cost of U. "First type": the tA-sets as long as a > 0, then the tB-sets;
// k = number of its classes left.
//   one class left:    is U a Sidon set?
//   two classes left:  struct Assign, a search by points: every point goes to one of the two classes.
//   three or more:     let T be the cheapest class of the first type. If a > 0 its cost is at most x = (W - b loB) / a, where loB is a lower bound for the cost of every
//                      Sidon tB-subset of U; if a = 0 it is at most x = W / b. Every Sidon subset of U of the first size with cost at most x is tried as T: those of cost
//                      <= cK come from the caller (known[]), the others from a direct search. What remains is a node with one class less, in which every class of the
//                      first type costs at least cost(T) (and, if T came from known[], stands after T in it or costs more than cK).
// Direct search of all Sidon t-subsets with cost in [lo, hi]: struct Halves (joins two halves of the point set); struct Band (depth first, point by point) finds
// the same sets by another program and is used for comparison and where Halves does not apply. Nothing here depends on how the node was reached.
// Test switch cut >= 0: only the first cut sets of every direct search are used. Then the decision is NOT complete; it exists for the negative control only.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
namespace smallnode {
// ---- Assign: two (or more) classes, search by points. Per class: D = the differences used, one bit each; N(q) = the differences from q to the members, for every point q.
// q cannot join a class if two of its differences are equal or one of them is in D. A point with one possible class is placed at once; a class whose possible points just
// fill it takes them all; otherwise a point with the fewest possible classes is tried in each of them (of several empty classes of one size only the first).
typedef uint64_t u64;
struct Cls { u64 D[3]; u64 blk, mem; int r, size; alignas(64) u64 N[3][64]; };
struct Assign {
  int m = 0, nc = 0, pos[64], nv = 0; alignas(64) u64 P[64][3][64];   // P[p][w][q] = word w of the one-bit set {|pos p - pos q|}
  u64 nodes = 0, forced = 0; u64 sol[8]; Cls st[70][6], tmp; 
  void setup(const int* x, int mm) { m = mm; nv = (m + 7) >> 3; for (int i = 0; i < m; i++) pos[i] = x[i]; for (int p = 0; p < m; p++) { for (int w = 0; w < 3; w++) for (int q = 0; q < nv * 8; q++) P[p][w][q] = 0; for (int q = 0; q < m; q++) if (q != p) { const int d = pos[p] > pos[q] ? pos[p] - pos[q] : pos[q] - pos[p]; P[p][d >> 6][q] |= 1ULL << (d & 63); } } }
  // class c takes p (which must not be blocked); written to o
  inline void add(const Cls& c, int p, Cls& o) const {
    for (int w = 0; w < 3; w++) o.D[w] = c.D[w] | c.N[w][p];
    const __m512i d0 = _mm512_set1_epi64((long long)o.D[0]), d1 = _mm512_set1_epi64((long long)o.D[1]), d2 = _mm512_set1_epi64((long long)o.D[2]); u64 b = 0;
    for (int v = 0; v < nv; v++) { const __m512i a0 = _mm512_load_si512(c.N[0] + 8 * v), a1 = _mm512_load_si512(c.N[1] + 8 * v), a2 = _mm512_load_si512(c.N[2] + 8 * v), p0 = _mm512_load_si512(P[p][0] + 8 * v), p1 = _mm512_load_si512(P[p][1] + 8 * v), p2 = _mm512_load_si512(P[p][2] + 8 * v);
      const __m512i n0 = _mm512_or_si512(a0, p0), n1 = _mm512_or_si512(a1, p1), n2 = _mm512_or_si512(a2, p2); _mm512_store_si512(o.N[0] + 8 * v, n0); _mm512_store_si512(o.N[1] + 8 * v, n1); _mm512_store_si512(o.N[2] + 8 * v, n2);
      __m512i t = _mm512_and_si512(a0, p0); t = _mm512_ternarylogic_epi64(t, a1, p1, 0xF8); t = _mm512_ternarylogic_epi64(t, a2, p2, 0xF8); t = _mm512_ternarylogic_epi64(t, n0, d0, 0xF8); t = _mm512_ternarylogic_epi64(t, n1, d1, 0xF8); t = _mm512_ternarylogic_epi64(t, n2, d2, 0xF8);
      b |= (u64)_mm512_test_epi64_mask(t, t) << (8 * v); }
    o.blk = c.blk | b; o.mem = c.mem | 1ULL << p; o.r = c.r - 1; o.size = c.size; }
  bool rec(int lev, u64 Fr) {   // st[lev] = classes of this node; changed in place while points are forced
    Cls* c = st[lev]; nodes++;
    for (;;) {
      if (!Fr) { for (int j = 0; j < nc; j++) sol[j] = c[j].mem; return true; }
      u64 a[6], ones = 0, twos = 0, thr = 0; int full = -1; for (int j = 0; j < nc; j++) { a[j] = c[j].r > 0 ? Fr & ~c[j].blk : 0; const int k = __builtin_popcountll(a[j]); if (k < c[j].r) return false; if (k == c[j].r && k) full = j; thr |= twos & a[j]; twos |= ones & a[j]; ones |= a[j]; }
      if (ones != Fr) return false; int p, j; const u64 one = ones & ~twos;
      if (one) { p = __builtin_ctzll(one); for (j = 0; !(a[j] >> p & 1); j++) {} }
      else if (full >= 0) { j = full; p = __builtin_ctzll(a[j]); }
      else {   // branch: a point with the fewest classes, and of these one that is possible in the fullest class
        u64 T = Fr & ~thr; if (!T) T = Fr; { int bj = -1, br = 99; for (int i = 0; i < nc; i++) if (c[i].r > 0 && (T & a[i]) && c[i].r < br) { br = c[i].r; bj = i; } T &= a[bj]; } p = __builtin_ctzll(T);
        Cls* o = st[lev + 1]; bool seen[70] = {false};
        for (int i = 0; i < nc; i++) if (a[i] >> p & 1) { if (!c[i].mem) { if (seen[c[i].size]) continue; seen[c[i].size] = true; } for (int q = 0; q < nc; q++) if (q != i) cp(o[q], c[q]); add(c[i], p, o[i]); if (rec(lev + 1, Fr & ~(1ULL << p))) return true; }
        return false; }
      forced++; add(c[j], p, tmp); cp(c[j], tmp); Fr &= ~(1ULL << p); } }
  inline void cp(Cls& o, const Cls& c) const { o.D[0] = c.D[0]; o.D[1] = c.D[1]; o.D[2] = c.D[2]; o.blk = c.blk; o.mem = c.mem; o.r = c.r; o.size = c.size; for (int w = 0; w < 3; w++) for (int v = 0; v < nv; v++) _mm512_store_si512(o.N[w] + 8 * v, _mm512_load_si512(c.N[w] + 8 * v)); }
  bool run(const int* x, int mm, const int* sz, int k) { setup(x, mm); nc = k; for (int j = 0; j < k; j++) { Cls& c = st[0][j]; c.D[0] = c.D[1] = c.D[2] = c.blk = c.mem = 0; c.r = c.size = sz[j]; memset(c.N, 0, sizeof c.N); } return rec(0, mm == 64 ? ~0ULL : (1ULL << mm) - 1); }
};
// ---- Band: all Sidon t-subsets of U with cost in [lo, hi], depth first in the order of falling weight. For every point q later in the order N(q) holds the differences to
// the chosen points; q stays possible iff they are pairwise different and none of them is used already. Bounds: cost with the r heaviest / lightest possible points to come.
struct Band {
  int m = 0, nv = 0, t = 0, lo = 0, hi = 0, pos[64], w[64]; alignas(64) u64 P[64][3][64]; u64 plane[7]; u64 nodes = 0, tests = 0; std::vector<u64> out; std::vector<int> cost;
  struct alignas(64) Lev { u64 N[3][64]; } lev[16];
  // x: points in any order, wx: their weights
  void setup(const int* x, const int* wx, int mm) { m = mm; nv = (m + 7) >> 3; int id[64]; for (int i = 0; i < m; i++) id[i] = i; std::stable_sort(id, id + m, [&](int a, int b) { return wx[a] > wx[b]; }); memset(plane, 0, sizeof plane);
    for (int i = 0; i < m; i++) { pos[i] = x[id[i]]; w[i] = wx[id[i]]; for (int b = 0; b < 7; b++) if (w[i] >> b & 1) plane[b] |= 1ULL << i; }
    for (int p = 0; p < m; p++) { for (int k = 0; k < 3; k++) memset(P[p][k], 0, nv * 64); for (int q = 0; q < m; q++) if (q != p) { const int d = pos[p] > pos[q] ? pos[p] - pos[q] : pos[q] - pos[p]; P[p][d >> 6][q] |= 1ULL << (d & 63); } } }
  inline int sum(u64 M) const { int s = 0; for (int b = 0; b < 7; b++) s += __builtin_popcountll(M & plane[b]) << b; return s; }
  static inline u64 lowest(u64 C, int r) { return _pdep_u64((1ULL << r) - 1, C); }                                             // the r first (heaviest) of C
  static inline u64 highest(u64 C, int c, int r) { return C & ~_pdep_u64((1ULL << (c - r)) - 1, C); }                          // the r last (lightest) of C, c = |C|
  // k points chosen (F, cost cur, differences D), C = possible later points, r >= 2 still to choose
  void rec(int k, u64 F, int cur, u64 D0, u64 D1, u64 D2, u64 C, int r) {
    const Lev& L = lev[k]; Lev& O = lev[k + 1];
    for (u64 y = C; y; y &= y - 1) {
      const int p = __builtin_ctzll(y); const u64 rest = y & (y - 1); const int c = __builtin_popcountll(rest); if (c < r - 1) return; const int cp = cur + w[p];
      if (cp + sum(lowest(rest, r - 1)) < lo) return;                          // later p are lighter: no child can reach lo
      if (cp + sum(highest(rest, c, r - 1)) > hi) continue;
      nodes++; const u64 E0 = D0 | L.N[0][p], E1 = D1 | L.N[1][p], E2 = D2 | L.N[2][p]; const __m512i d0 = _mm512_set1_epi64((long long)E0), d1 = _mm512_set1_epi64((long long)E1), d2 = _mm512_set1_epi64((long long)E2); u64 bl = 0;
      for (int v = (p + 1) >> 3; v < nv; v++) { const __m512i a0 = _mm512_load_si512(L.N[0] + 8 * v), a1 = _mm512_load_si512(L.N[1] + 8 * v), a2 = _mm512_load_si512(L.N[2] + 8 * v), p0 = _mm512_load_si512(P[p][0] + 8 * v), p1 = _mm512_load_si512(P[p][1] + 8 * v), p2 = _mm512_load_si512(P[p][2] + 8 * v);
        const __m512i n0 = _mm512_or_si512(a0, p0), n1 = _mm512_or_si512(a1, p1), n2 = _mm512_or_si512(a2, p2); _mm512_store_si512(O.N[0] + 8 * v, n0); _mm512_store_si512(O.N[1] + 8 * v, n1); _mm512_store_si512(O.N[2] + 8 * v, n2);
        __m512i s = _mm512_and_si512(a0, p0); s = _mm512_ternarylogic_epi64(s, a1, p1, 0xF8); s = _mm512_ternarylogic_epi64(s, a2, p2, 0xF8); s = _mm512_ternarylogic_epi64(s, n0, d0, 0xF8); s = _mm512_ternarylogic_epi64(s, n1, d1, 0xF8); s = _mm512_ternarylogic_epi64(s, n2, d2, 0xF8); bl |= (u64)_mm512_test_epi64_mask(s, s) << (8 * v); }
      u64 C2 = rest & ~bl; const int c2 = __builtin_popcountll(C2); if (c2 < r - 1) continue;
      if (r == 2) { for (; C2; C2 &= C2 - 1) { const int q = __builtin_ctzll(C2), cc = cp + w[q]; if (cc >= lo && cc <= hi) { out.push_back(F | 1ULL << p | 1ULL << q); cost.push_back(cc); } } continue; }
      if (cp + sum(lowest(C2, r - 1)) < lo || cp + sum(highest(C2, c2, r - 1)) > hi) continue;
      rec(k + 1, F | 1ULL << p, cp, E0, E1, E2, C2, r - 1); } }
  int run(int tt, int l, int h) { t = tt; lo = l; hi = h; out.clear(); cost.clear(); memset(&lev[0], 0, sizeof(Lev)); if (hi >= lo && m >= t) rec(0, 0, 0, 0, 0, 0, m == 64 ? ~0ULL : (1ULL << m) - 1, t); return (int)out.size(); }
};
// ---- Halves: the same sets by joining halves. L = the lower half of the points, R = the upper half. T = P u Q with P inside L and Q inside R is a Sidon set iff P and Q
// are Sidon sets and (1) no difference of P is a difference of Q, (2) no q in Q has a difference q - p (p in P) that is a difference of P, (3) no p in P has a
// difference q - p (q in Q) that is a difference of Q. (Two equal differences of T lie both in P, both in Q, one in each: (1); one across and one in P: (2); one across and
// one in Q: (3); or both across, and then q - p = q' - p' gives q - q' = p - p': (1).) All Sidon subsets of L and of R are listed by size and cost, each with its
// differences (two words) and the points of the other half that (2) or (3) exclude; then every P is compared with every Q of size t - |P| whose cost brings the sum into [lo, hi].
struct Halves {
  static constexpr int CM = 1664;                 // costs must stay below this
  int m = 0, nv = 0, h = 0, t = 0, lo = 0, hi = 0, cur = 0, mx[2] = {0, 0}, pos[64], w[64]; alignas(64) u64 P0[64][64], P1[64][64]; struct alignas(64) Lev { u64 a[64], b[64]; } lev[17];
  u64 nodes = 0, vec = 0, sets = 0; u64 side[2] = {0, 0};
  struct Raw { std::vector<u64> d0, d1, mx; std::vector<int> c; size_t n = 0; } raw[17];
  std::vector<u64> out; std::vector<int> cost;
  void setup(const int* x, const int* wx, int mm) { m = mm; nv = (m + 7) >> 3; int id[64]; for (int i = 0; i < m; i++) id[i] = i; std::sort(id, id + m, [&](int a, int b) { return x[a] < x[b]; }); for (int i = 0; i < m; i++) { pos[i] = x[id[i]]; w[i] = wx[id[i]]; } h = m / 2;
    for (int p = 0; p < m; p++) { memset(P0[p], 0, nv * 64); memset(P1[p], 0, nv * 64); for (int q = 0; q < m; q++) if (q != p) { const int d = pos[p] > pos[q] ? pos[p] - pos[q] : pos[q] - pos[p]; if (d < 64) P0[p][q] = 1ULL << d; else if (d < 128) P1[p][q] = 1ULL << (d - 64); } }   // a difference above 127 occurs in no half
    const u64 all = m == 64 ? ~0ULL : (1ULL << m) - 1; side[0] = (1ULL << h) - 1; side[1] = all & ~side[0]; }
  // the differences inside a half must fit in two words, and every cost must be below CM
  static bool fits(const int* x, const int* wx, int mm, int tt) { if (mm < 2 || mm > 64 || tt > 16) return false; int y[64], s = 0; for (int i = 0; i < mm; i++) { y[i] = x[i]; s = std::max(s, wx[i]); } std::sort(y, y + mm); const int g = mm / 2; return y[g - 1] - y[0] <= 127 && y[mm - 1] - y[g] <= 127 && s * tt < CM; }
  // F: k chosen points of one half, D their differences, C: later points of the same half that keep the Sidon property, X: points of the other half excluded by (2) or (3)
  void dfs(int k, u64 F, u64 D0, u64 D1, u64 C, u64 X, int c) {
    nodes++; keep(k, F, D0, D1, X, c);
    if (k >= t || !C) return; const Lev& L = lev[k]; Lev& O = lev[k + 1];
    for (u64 y = C; y; y &= y - 1) { const int p = __builtin_ctzll(y); const u64 E0 = D0 | L.a[p], E1 = D1 | L.b[p]; const __m512i e0 = _mm512_set1_epi64((long long)E0), e1 = _mm512_set1_epi64((long long)E1); u64 bl = 0;
      for (int v = 0; v < nv; v++) { const __m512i a = _mm512_or_si512(_mm512_load_si512(L.a + 8 * v), _mm512_load_si512(P0[p] + 8 * v)), b = _mm512_or_si512(_mm512_load_si512(L.b + 8 * v), _mm512_load_si512(P1[p] + 8 * v)); _mm512_store_si512(O.a + 8 * v, a); _mm512_store_si512(O.b + 8 * v, b);
        const __m512i z = _mm512_ternarylogic_epi64(_mm512_and_si512(a, e0), b, e1, 0xF8); bl |= (u64)_mm512_test_epi64_mask(z, z) << (8 * v); }
      dfs(k + 1, F | 1ULL << p, E0, E1, y & (y - 1) & ~bl, bl & side[1 - cur], c + w[p]); } }
  inline void keep(int k, u64 F, u64 D0, u64 D1, u64 X, int c) { Raw& r = raw[k]; if (r.n == r.c.size()) { const size_t z = r.n * 2 + 256; r.d0.resize(z); r.d1.resize(z); r.mx.resize(z); r.c.resize(z); } r.d0[r.n] = D0; r.d1[r.n] = D1; r.mx[r.n] = F | X; r.c[r.n++] = c; if (k > mx[cur]) mx[cur] = k; }
  // the sets of one half by size, each size in the order of cost: off[s][c] = number of sets of cost < c
  struct Sorted { std::vector<u64> d0, d1, mx; int off[CM + 1], from = 0, to = 0; };   // costs lie in [from, to)
  Sorted srt[2][17];
  void half(int z) { cur = z; mx[z] = 0; for (int k = 0; k <= t; k++) raw[k].n = 0; memset(&lev[0], 0, sizeof(Lev)); dfs(0, 0, 0, 0, side[z], 0, 0);
    for (int s = 0; s <= mx[z]; s++) { Raw& r = raw[s]; Sorted& q = srt[z][s]; int cn[CM + 1]; memset(cn, 0, sizeof cn); for (size_t i = 0; i < r.n; i++) cn[r.c[i]]++; int a = 0; q.from = CM; q.to = 0; for (int c = 0; c < CM; c++) { q.off[c] = a; if (cn[c]) { if (c < q.from) q.from = c; q.to = c + 1; } const int d = cn[c]; cn[c] = a; a += d; } q.off[CM] = a;
      if (q.d0.size() < r.n + 8) { const size_t g = r.n + r.n / 2 + 8; q.d0.resize(g); q.d1.resize(g); q.mx.resize(g); } for (size_t i = 0; i < r.n; i++) { const int j = cn[r.c[i]]++; q.d0[j] = r.d0[i]; q.d1[j] = r.d1[i]; q.mx[j] = r.mx[i]; } } }
  void join() { for (int k = std::max(0, t - mx[1]); k <= std::min(t, mx[0]); k++) { const Sorted &A = srt[0][k], &B = srt[1][t - k];
      for (int c = A.from; c < A.to; c++) { const int a0 = A.off[c], a1 = A.off[c + 1], l = std::max(lo - c, 0), g = std::min(hi - c, CM - 1); if (a0 == a1 || l > g) continue; const int b0 = B.off[l], b1 = B.off[g + 1]; if (b0 >= b1) continue;
        const u64 *q0 = B.d0.data(), *q1 = B.d1.data(), *qx = B.mx.data(); const unsigned last = (b1 - b0) & 7 ? (1u << ((b1 - b0) & 7)) - 1 : 0xFF; vec += (u64)(a1 - a0) * ((b1 - b0 + 7) >> 3);
        for (int a = a0; a < a1; a++) { const __m512i d0 = _mm512_set1_epi64((long long)A.d0[a]), d1 = _mm512_set1_epi64((long long)A.d1[a]), x = _mm512_set1_epi64((long long)A.mx[a]);
          for (int i = b0; i < b1; i += 8) { __m512i z = _mm512_and_si512(_mm512_loadu_si512(q0 + i), d0); z = _mm512_ternarylogic_epi64(z, _mm512_loadu_si512(qx + i), x, 0xF8); z = _mm512_ternarylogic_epi64(z, _mm512_loadu_si512(q1 + i), d1, 0xF8);
            unsigned f = _mm512_testn_epi64_mask(z, z); if (__builtin_expect(f != 0, 0)) { if (b1 - i < 8) f &= last; for (; f; f &= f - 1) { const u64 T = (A.mx[a] & side[0]) | (qx[i + __builtin_ctz(f)] & side[1]); out.push_back(T); cost.push_back(costR(T)); } } } } } } }
  int costR(u64 M) const { int s = 0; for (; M; M &= M - 1) s += w[__builtin_ctzll(M)]; return s; }
  int run(int tt, int l, int g) { t = tt; lo = l; hi = std::min(g, CM - 1); out.clear(); cost.clear(); if (hi < lo || m < t) return 0; half(1); half(0); join(); sets += out.size(); return (int)out.size(); }
};
// ---- the recursion
struct Known { u64 m; int c; };                            // a set of the first type: bit i = point x[i]; its cost
struct Node {
  int tA = 13, tB = 12; const int* wt = nullptr;           // wt[p] = weight of point number p
  long long cut = -1; bool both = false, differ = false;   // cut: test switch, see above; both: every direct search by both programs; differ: they once found different sets
  static constexpr int MAXN = 5;                           // classes at most
  Assign two; Band band; Halves hv; std::vector<Known> kn[MAXN + 1], fd[MAXN + 1], f2;
  long long nSearch = 0, nSet = 0, nKnown = 0, nTwo = 0, nBand = 0;   // direct searches, sets they found, listed sets tried, nodes with two classes, searches by Band alone
  static bool sidon(const int* x, int m) { u64 D[4] = {0, 0, 0, 0}; for (int i = 1; i < m; i++) for (int j = 0; j < i; j++) { const int d = x[i] > x[j] ? x[i] - x[j] : x[j] - x[i]; if (D[d >> 6] >> (d & 63) & 1) return false; D[d >> 6] |= 1ULL << (d & 63); } return true; }
  static bool before(const Known& p, const Known& q) { return p.c != q.c ? p.c < q.c : p.m < q.m; }
  // all Sidon t-subsets of x[0 .. m-1] (rising) with cost in [lo, hi], in the order (cost, mask)
  void byBand(const int* x, const int* wx, int m, int t, int lo, int hi, std::vector<Known>& o) { o.clear(); band.setup(x, wx, m); const int c = band.run(t, lo, hi); int at[64]; for (int i = 0; i < m; i++) at[i] = (int)(std::lower_bound(x, x + m, band.pos[i]) - x);
    for (int i = 0; i < c; i++) { u64 M = 0; for (u64 z = band.out[i]; z; z &= z - 1) M |= 1ULL << at[__builtin_ctzll(z)]; o.push_back({M, band.cost[i]}); } std::sort(o.begin(), o.end(), before); }
  void search(const int* x, int m, int t, int lo, int hi, std::vector<Known>& o) {
    int wx[64]; for (int i = 0; i < m; i++) wx[i] = wt[x[i]]; nSearch++; const bool h = Halves::fits(x, wx, m, t);
    if (h) { o.clear(); hv.setup(x, wx, m); const int c = hv.run(t, lo, hi); for (int i = 0; i < c; i++) o.push_back({hv.out[i], hv.cost[i]}); std::sort(o.begin(), o.end(), before); } else { nBand++; byBand(x, wx, m, t, lo, hi, o); }
    if (h && both) { byBand(x, wx, m, t, lo, hi, f2); bool same = f2.size() == o.size(); for (size_t i = 0; same && i < o.size(); i++) same = f2[i].m == o[i].m && f2[i].c == o[i].c; if (!same) differ = true; }
    nSet += (long long)o.size(); if (cut >= 0 && (long long)o.size() > cut) o.resize((size_t)cut); }
  // x[0 .. m-1]: the points, rising; W: their cost; known[0 .. nk-1]: all Sidon sets of the first type inside U with cost <= cK that may be a class, in the order of the
  // caller's list; loB: a lower bound for the cost of every tB-class
  bool run(const int* x, int m, int W, int a, int b, const Known* known, int nk, int cK, int loB, int lev = 0) {
    const int n = a + b; if (m != a * tA + b * tB || m > 64 || n > MAXN || n < 1) { fprintf(stderr, "smallnode: %d points for %d + %d classes\n", m, a, b); abort(); }
    if (n == 1) return sidon(x, m);
    if (n == 2) { const int sz[2] = {a ? tA : tB, b ? tB : tA}; nTwo++; return two.run(x, m, sz, 2); }
    const int t = a ? tA : tB, k = a ? a : b, rest = a ? W - b * loB : W; if (rest < 0) return false;
    const int lim = rest / k, a2 = a ? a - 1 : 0, b2 = a ? b : b - 1; const u64 all = m == 64 ? ~0ULL : (1ULL << m) - 1; int y[64];
    for (int i = 0; i < nk && known[i].c <= lim; i++) { const u64 T = known[i].m, R = all & ~T; nKnown++; int q = 0; for (u64 z = R; z; z &= z - 1) y[q++] = x[__builtin_ctzll(z)];
      std::vector<Known>& K = kn[lev]; K.clear(); if (n > 3 && k > 1) { for (int j = i + 1; j < nk; j++) if (!(known[j].m & T)) K.push_back({_pext_u64(known[j].m, R), known[j].c}); }
      if (run(y, q, W - known[i].c, a2, b2, K.data(), (int)K.size(), k > 1 ? cK : loB - 1, loB, lev + 1)) return true; }
    if (lim <= cK) return false;
    std::vector<Known>& F = fd[lev]; search(x, m, t, cK + 1, lim, F);
    for (size_t i = 0; i < F.size(); i++) { int q = 0; for (u64 z = all & ~F[i].m; z; z &= z - 1) y[q++] = x[__builtin_ctzll(z)];
      if (run(y, q, W - F[i].c, a2, b2, nullptr, 0, k > 1 ? F[i].c - 1 : loB - 1, loB, lev + 1)) return true; }
    return false; }
};
}
