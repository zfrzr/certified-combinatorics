// rb.cpp -- second search for a whole shape: is [n] a union of pairwise disjoint Sidon sets of the given sizes (up to NK different sizes)? It counts the splits it meets; "count 0" at the end of a full run = none.
// It shares no code with the solver (pack_v3). Input: for every size a list of ALL Sidon sets of [n] with that many points and cost <= KL (cat_sets), or no list (sizes under 10).
// Rule: a node has cl[t] classes of kind t left on weight W. For numbers x[t] with sum cl[t] x[t] > W, some class of some kind t costs less than x[t], so it is a listed set below x[t]. These sets are tried one after
//   the other, kind by kind, each time without the ones tried before. The x[t] are chosen so that few sets have to be tried; any choice is right. The class sizes 14, 13, 12 .. are treated alike from the first class on.
// Mirror images: at the root a set is skipped when its mirror image was tried before. If a split exists, take it and its mirror image and look at the first set of each in the order of the trials; the earlier one is not
//   skipped, and the search finds the split there.
// Lists at a node: the sets of each kind that may still be used, in order of cost, filled only as far as the node or a node below it asks for them (ext). A level is filled from the level above, the root from the short
//   lists (cost <= K). Where these end (rest): the sets up to KL of the free points, read from the files once for the whole branch at depth 3 when it is worth it; or, with at most GENR classes left, all sets of the free
//   points that can be used at all, by a search (Gen); or, with two classes left, the points one by one (Rem).
// Depth 0 to 2: sets are three words (point x is bit x - 1), from depth 3 on two words (the free points of the branch are numbered again; the order of the sets stays the same). The top 16 bits of the last word are the cost.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <atomic>
using namespace std; typedef uint64_t u; typedef unsigned __int128 uu;
#ifdef KINDS
static const int NK = KINDS;
#else
static const int NK = 6;
#endif
static const int CONV = 3, U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static const u HM = (1ull << 48) - 1; static const long long INF = 1 << 24;
static const int GOL[16] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151};          // least length of a Golomb ruler with so many marks
#ifdef KINDS
static constexpr int nk = KINDS;          // compiled for one number of kinds: faster
#else
static int nk;
#endif
static int n, sz[NK], cnt0[NK], K[NK], KL[NK], wt[320], leastCost[16]; static bool sym = true; static double tlim = 1e18; static clock_t tstart; static bool aborted; static long long tick;
template<int W> struct Msk { u w[W]; }; 
struct Prev { u w[3]; int form; };          // the last set of a kind that is used up: form 0 none, 3 three words, 2 two words (numbering of the branch), 1 all listed sets up to the cost in w[0]
struct Stat { long long nodes[24], scan[24], tests, weight, none, tries, gen, genSets, rem, remSteps, loadE; double genSec, remSec, eSec; }; static Stat st;
static inline int cst(u h) { return (int)(h >> 48); }
static inline double now() { return (double)clock() / CLOCKS_PER_SEC; }
static inline bool timeUp() { if ((++tick & 1023) == 0 && tlim < 1e17 && (double)(clock() - tstart) / CLOCKS_PER_SEC > tlim) aborted = true; return aborted; }
static inline size_t upper(const u* h, size_t a, size_t b, long long c) { size_t s = 1; while (a + s < b && cst(h[a + s]) <= c) { a += s; s *= 2; } b = min(b, a + s); while (a < b) { const size_t m = (a + b) / 2; if (cst(h[m]) <= c) a = m + 1; else b = m; } return a; }          // first index whose cost exceeds c
template<int W> static inline size_t keep(u* const* L, size_t from, size_t to, const Msk<3>& m, u* const* out) {          // the sets that avoid m
  __m512i vm[W]; for (int i = 0; i < W; i++) vm[i] = _mm512_set1_epi64((long long)m.w[i]); size_t k = 0, j = from; __m512i a[W];
  for (; j < to; j += 8) { const __mmask8 in = to - j >= 8 ? 0xff : (__mmask8)((1u << (to - j)) - 1); __m512i t = _mm512_setzero_si512(); for (int i = 0; i < W; i++) { a[i] = _mm512_maskz_loadu_epi64(in, L[i] + j); t = _mm512_or_si512(t, _mm512_and_si512(a[i], vm[i])); }
    const __mmask8 q = _mm512_mask_testn_epi64_mask(in, t, t); for (int i = 0; i < W; i++) { const __m512i c = _mm512_maskz_compress_epi64(q, a[i]); _mm512_storeu_si512((void*)(out[i] + k), c); } k += (size_t)__builtin_popcount((unsigned)q); }
  return k; }
struct Lev {          // the node visited at a depth
  int cl[NK], r, W;          // classes left of each kind, their number, weight of the free points
  Msk<3> used, s;          // points used; the set taken last (two words from depth 3 on)
  u* p[NK][3]; size_t cap[NK], n[NK], src[NK], beg[NK], esrc[NK]; int lim[NK], end[NK], x0[NK];          // lists: complete up to cost lim, can be filled up to end; src: how far the level above has been read; x0: first limit
  Prev P[NK];          // last set of each kind that is used up
}; static Lev lev[16];
static void room(Lev& A, int t, size_t m) { if (m + 16 <= A.cap[t]) return; const size_t c = max<size_t>(1024, 2 * (m + 16)); for (int i = 0; i < 3; i++) { u* q = (u*)aligned_alloc(64, (8 * c + 63) & ~(size_t)63); if (!q) { fprintf(stderr, "no memory\n"); exit(3); } if (A.n[t]) memcpy(q, A.p[t][i], 8 * A.n[t]); free(A.p[t][i]); A.p[t][i] = q; } A.cap[t] = c; }
// ---------- the branch at depth 3: its free points and their numbers ----------
static int R[128], nR, idxOf[320]; static u F3[3], fullLo, fullHi; static int nF0, nF1;
static inline void pack(u a, u b, u c, u& lo, u& hi) { const uu v = (uu)_pext_u64(a, F3[0]) | (uu)_pext_u64(b, F3[1]) << nF0 | (uu)_pext_u64(c & HM, F3[2]) << (nF0 + nF1); lo = (u)v; hi = (u)(v >> 64) | (c & ~HM); }
static void unpack(u lo, u hi, u* w) { w[0] = w[1] = w[2] = 0; for (; lo; lo &= lo - 1) { const int x = R[__builtin_ctzll(lo)] - 1; w[x >> 6] |= 1ull << (x & 63); } for (u h = hi & HM; h; h &= h - 1) { const int x = R[64 + __builtin_ctzll(h)] - 1; w[x >> 6] |= 1ull << (x & 63); } w[2] |= hi & ~HM; }
static bool after(const Prev& P, u lo, u hi) {          // does the set (two words, with its cost) come after P in the order?
  if (P.form == 0) return true; if (P.form == 1) return cst(hi) > (int)P.w[0]; if (P.form == 2) return hi != P.w[1] ? hi > P.w[1] : lo > P.w[0]; u w[3]; unpack(lo, hi, w); for (int i = 2; i >= 0; i--) if (w[i] != P.w[i]) return w[i] > P.w[i]; return false; }
static bool sidonPts(const int* p, int m) { u D[4] = {0, 0, 0, 0}; for (int i = 1; i < m; i++) for (int j = 0; j < i; j++) { const int d = p[i] - p[j]; if (D[d >> 6] >> (d & 63) & 1) return false; D[d >> 6] |= 1ull << (d & 63); } return true; }
#ifdef PLANTED          // test build: a partition of [n] into any sets of the right sizes counts as a split; its classes are put into the lists, and only nodes that belong to it are visited. The count must be 1.
static vector<array<u, 3>> plan; static vector<array<u, 2>> plan2;          // the classes, with their cost in the top bits; those inside the branch at depth 3
static bool on3(const u* w) { for (auto& a : plan) if (a[0] == w[0] && a[1] == w[1] && ((a[2] ^ w[2]) & HM) == 0) return true; return false; }
static bool on2(u lo, u hi) { for (auto& a : plan2) if (a[0] == lo && ((a[1] ^ hi) & HM) == 0) return true; return false; }
static void toBranch() { plan2.clear(); for (auto& a : plan) if (!(a[0] & ~F3[0]) && !(a[1] & ~F3[1]) && !(a[2] & HM & ~F3[2])) { u lo, hi; pack(a[0], a[1], a[2], lo, hi); plan2.push_back({lo, hi}); } }
static int size2(const array<u, 2>& a) { return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1] & HM); }
#define SKIP2(lo, hi) if (!on2(lo, hi)) continue
static bool sidon2(u lo, u hi) { return on2(lo, hi); }
#else
#define SKIP2(lo, hi)
static bool sidon2(u lo, u hi) { int p[130], m = 0; for (; lo; lo &= lo - 1) p[m++] = R[__builtin_ctzll(lo)]; for (; hi; hi &= hi - 1) p[m++] = R[64 + __builtin_ctzll(hi)]; return sidonPts(p, m); }
#endif
// ---------- the points left, one by one: the point with the fewest possible classes first ----------
struct Rem {
  int m = 0, pt[64], ps[64]; long long steps = 0; const Prev* P;
  struct Cls { u own = 0, al = 0, lo = 0, hi = 0; u D[4] = {0, 0, 0, 0}; int k = 0, c = 0, t = 0; int mem[20]; };
  bool fits(const Cls& C, int x) const { u E[4] = {C.D[0], C.D[1], C.D[2], C.D[3]}; for (int q = 0; q < C.k; q++) { const int d = abs(x - C.mem[q]); if (E[d >> 6] >> (d & 63) & 1) return false; E[d >> 6] |= 1ull << (d & 63); } return true; }
  void put(Cls& C, int i) const { const int x = pt[i]; for (int q = 0; q < C.k; q++) { const int d = abs(x - C.mem[q]); C.D[d >> 6] |= 1ull << (d & 63); } C.mem[C.k++] = x; C.own |= 1ull << i; C.c += wt[x]; if (ps[i] < 64) C.lo |= 1ull << ps[i]; else C.hi |= 1ull << (ps[i] - 64);
    u z = 0; if (C.k < sz[C.t]) for (u f = C.al & ~C.own; f; f &= f - 1) { const int y = __builtin_ctzll(f); if (fits(C, pt[y])) z |= 1ull << y; } C.al = z; }
  long long go(u F, Cls* C, int k, int* nw) {          // nw[t]: classes of kind t not opened yet
    steps++; if (timeUp()) return 0; int kinds = 0; for (int t = 0; t < nk; t++) kinds += nw[t] > 0;
    if (!F) { if (kinds) return 0; for (int j = 0; j < k; j++) if (C[j].k != sz[C[j].t] || !after(P[C[j].t], C[j].lo, C[j].hi | (u)C[j].c << 48)) return 0; return 1; }
    for (int j = 0; j < k; j++) if (C[j].k + __builtin_popcountll(C[j].al & F) < sz[C[j].t]) return 0;
    int bn = 99, bi = -1; for (u f = F; f; f &= f - 1) { const int i = __builtin_ctzll(f); int c = kinds; for (int j = 0; j < k; j++) c += C[j].al >> i & 1; if (c < bn) { bn = c; bi = i; if (c <= 1) break; } }
    if (!bn) return 0; long long cnt = 0; const u G = F & ~(1ull << bi);
    for (int j = 0; j < k; j++) if (C[j].al >> bi & 1) { const Cls S = C[j]; put(C[j], bi); cnt += go(G, C, k, nw); C[j] = S; }
    for (int t = 0; t < nk; t++) if (nw[t]) { C[k] = Cls(); C[k].t = t; C[k].al = F; put(C[k], bi); nw[t]--; cnt += go(G, C, k + 1, nw); nw[t]++; }
    return cnt; }
  long long run(u lo, u hi, const int* cl, const Prev* P_) { if (__builtin_popcountll(lo) + __builtin_popcountll(hi) > 64) { fprintf(stderr, "more than 64 points left\n"); exit(3); }
    m = 0; for (; lo; lo &= lo - 1) { ps[m] = __builtin_ctzll(lo); pt[m] = R[ps[m]]; m++; } for (; hi; hi &= hi - 1) { ps[m] = 64 + __builtin_ctzll(hi); pt[m] = R[ps[m]]; m++; }
    P = P_; steps = 0; Cls C[12]; int nw[NK]; for (int t = 0; t < nk; t++) nw[t] = cl[t]; const long long c = go(m == 64 ? ~0ull : (1ull << m) - 1, C, 0, nw); st.remSteps += steps; return c; }
}; static Rem rem_;
// ---------- all Sidon s-subsets of the points X with cost klo < cost <= khi ----------
struct B3 { u w[3]; }; struct Key { u hi, lo; bool operator<(const Key& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; } };
static inline B3 shr(const B3& x, int g) { B3 y; int k = g >> 6; g &= 63; for (int i = 0; i < 3; i++) { const u a = i + k < 3 ? x.w[i + k] : 0, b = i + k + 1 < 3 ? x.w[i + k + 1] : 0; y.w[i] = g ? a >> g | b << (64 - g) : a; } return y; }
static inline B3 shl(const B3& x, int g) { B3 y; int k = g >> 6; g &= 63; for (int i = 2; i >= 0; i--) { const u a = i - k >= 0 ? x.w[i - k] : 0, b = i - k - 1 >= 0 ? x.w[i - k - 1] : 0; y.w[i] = g ? a << g | b >> (64 - g) : a; } return y; }
struct Gen {
  int X[192], w[192], m; int mn[193][16]; int wl[400]; int s, klo, khi, p, LB[16], S[16]; int at[320]; B3 XB; vector<Key>* out; int least = 1 << 28; bool minOnly = false;
  void prep(const int* x, int m_) { m = m_; XB = {{0, 0, 0}}; int up[16], nu = 0; for (int i = 0; i < m; i++) { X[i] = x[i]; w[i] = wt[X[i]]; at[X[i]] = i; XB.w[X[i] >> 6] |= 1ull << (X[i] & 63); } for (int k = 0; k < 16; k++) mn[m][k] = k ? 1 << 20 : 0;
    for (int i = m - 1; i >= 0; i--) { int q = min(nu, 15); for (; q > 0 && up[q - 1] > w[i]; q--) if (q < 15) up[q] = up[q - 1]; if (q < 15) up[q] = w[i]; nu = min(nu + 1, 15); mn[i][0] = 0; for (int k = 1; k < 16; k++) mn[i][k] = k <= nu ? mn[i][k - 1] + up[k - 1] : 1 << 20; }
    for (int y = 0; y < 400; y++) wl[y] = 1 << 20; for (int y = 319, i = m - 1; y >= 0; y--) { wl[y] = wl[y + 1]; while (i >= 0 && X[i] >= y) { wl[y] = min(wl[y], w[i]); i--; } } }          // mn[i][k]: least weight of k points from X[i] on; wl[y]: least weight at a point >= y
  void rec(int k, int i0, int cost, const B3& marks, const B3& dist, const B3& comp, const B3& av) {          // k marks placed, the last one X[i0]; bit g of av: a point of X at distance g to the right of it; bit g of comp: a mark there would repeat a difference
    const int cur = X[i0], r = s - k, T = p + GOL[s]; B3 c; int have = 0; for (int t = 0; t < 3; t++) { c.w[t] = av.w[t] & ~comp.w[t]; have += __builtin_popcountll(c.w[t]); }
    for (int t = 0; t < 3; t++) for (u f = c.w[t]; f; f &= f - 1) { if (have-- < r) return; const int g = 64 * t + __builtin_ctzll(f), z = cur + g, q = at[z], c1 = cost + w[q]; if (r == 1) { if (z >= T && c1 > klo && c1 <= khi) { S[k] = z; least = min(least, c1); if (minOnly) khi = c1 - 1; else put(c1); } continue; }
      if (q + r > m) return; if (c1 + max(mn[q + 1][r - 2], LB[r - 2]) + wl[max(T, z + GOL[r])] > khi) continue; S[k] = z; B3 m2 = shl(marks, g); m2.w[g >> 6] |= 1ull << (g & 63); B3 d2, c2 = shr(comp, g); for (int y = 0; y < 3; y++) { d2.w[y] = dist.w[y] | m2.w[y]; c2.w[y] |= d2.w[y]; } c2.w[0] |= 1; rec(k + 1, q, c1, m2, d2, c2, shr(av, g)); } }
  void put(int c) { u lo = 0, hi = 0; for (int t = 0; t < s; t++) { const int z = idxOf[S[t]]; if (z < 64) lo |= 1ull << z; else hi |= 1ull << (z - 64); } out->push_back({hi | (u)c << 48, lo}); }
  void run(int s_, int klo_, int khi_, vector<Key>* o) { s = s_; klo = klo_; khi = khi_; out = o; const B3 z = {{0, 0, 0}}; if (s < 3) { fprintf(stderr, "Gen: size\n"); exit(3); } for (int i = 0; i + s <= m; i++) { p = X[i]; S[0] = p; if (w[i] + max(mn[i + 1][s - 2], LB[s - 2]) + wl[p + GOL[s]] <= khi) { B3 av = shr(XB, p); av.w[0] &= ~1ull; rec(1, i, w[i], z, z, z, av); } } }
}; static Gen gen_;
static void makeLeast() { static Gen G; int all[192]; for (int x = 1; x <= n; x++) all[x - 1] = x; G.prep(all, n); for (int j = 0; j < 16; j++) G.LB[j] = 0; G.minOnly = true; vector<Key> none; for (int j = 3; j <= 9; j++) { if (GOL[j] > n - 1) { G.LB[j] = G.LB[j - 1]; continue; } G.least = 1 << 28; for (int k = G.LB[j - 1] + 4; G.least == 1 << 28; k += 8) G.run(j, -1, k, &none); G.LB[j] = G.least; } for (int j = 10; j < 16; j++) G.LB[j] = G.LB[9]; for (int j = 0; j < 16; j++) leastCost[j] = gen_.LB[j] = G.LB[j]; }
// ---------- filling the lists ----------
struct Blk { unsigned char x[4]; long long q; };          // consecutive sets of a file with the same four points of least weight
struct Cat { const unsigned char* p = nullptr; long long nrec = 0; int K = 0; vector<Blk> blk; }; static Cat C[NK];
static const size_t OWN = SIZE_MAX; static int RR = 2, GMODE = 2, GENR = 4, MARG = 2; static double EAFTER = 4; static bool haveE; static double slow; static vector<Key> EL[NK];          // EL: the sets of the free points of the branch with K < cost <= KL
static void ext(int d, int t, int c) {          // fills the list of kind t at depth d up to cost c, or as far as possible
  Lev& A = lev[d]; c = min(c, A.end[t]); if (A.lim[t] >= c) return;
  if (d == CONV && haveE && c > K[t]) { ext(d, t, K[t]); const vector<Key>& E = EL[t]; size_t& q = A.esrc[t]; for (; q < E.size() && cst(E[q].hi) <= c; q++) { room(A, t, A.n[t]); A.p[t][0][A.n[t]] = E[q].lo; A.p[t][1][A.n[t]++] = E[q].hi; } A.lim[t] = c; return; }
  Lev& B = lev[d - 1]; ext(d - 1, t, c); const int w = d <= CONV ? 3 : 2; const size_t to = B.n[t] > A.src[t] ? upper(B.p[t][w - 1], A.src[t], B.n[t], c) : A.src[t]; st.scan[d] += (long long)(to - A.src[t]);
  for (size_t a = A.src[t]; a < to; a += 4096) { const size_t b = min(to, a + 4096); room(A, t, A.n[t] + (b - a)); u* o[3] = {A.p[t][0] + A.n[t], A.p[t][1] + A.n[t], A.p[t][2] + A.n[t]};
    if (d < CONV) A.n[t] += keep<3>(B.p[t], a, b, A.s, o); else if (d > CONV) A.n[t] += keep<2>(B.p[t], a, b, A.s, o); else { const size_t m = keep<3>(B.p[t], a, b, A.s, o); for (size_t q = 0; q < m; q++) { u lo, hi; pack(o[0][q], o[1][q], o[2][q], lo, hi); o[0][q] = lo; o[1][q] = hi; } A.n[t] += m; } }
  A.src[t] = to; A.lim[t] = B.lim[t] >= INF && to == B.n[t] ? (int)INF : c; }
static void makeE(int d) {          // reads the longer lists for the branch; the levels CONV .. d can then be filled up to KL
  const double c0 = now(); st.loadE++; bool fr[256] = {false}; for (int i = 0; i < nR; i++) fr[R[i]] = true;
  for (int t = 0; t < nk; t++) { EL[t].clear(); if (!lev[CONV].cl[t] || !C[t].p || KL[t] <= K[t]) continue; vector<Key>& v = EL[t];
    const vector<Blk>& bl = C[t].blk; const size_t nb = bl.empty() ? 1 : bl.size(); for (size_t b = 0; b < nb; b++) { if (!bl.empty() && !(fr[bl[b].x[0]] & fr[bl[b].x[1]] & fr[bl[b].x[2]] & fr[bl[b].x[3]])) continue; const long long qe = b + 1 < nb ? bl[b + 1].q : C[t].nrec;
    for (long long q = bl.empty() ? 0 : bl[b].q; q < qe; q++) { const unsigned char* e = C[t].p + 16 * q; if (!(fr[e[2]] & fr[e[3]] & fr[e[4]] & fr[e[5]])) continue; const int c = e[0] | e[1] << 8; if (c <= K[t] || c > KL[t]) continue; bool ok = true; for (int j = 4; j < sz[t] && ok; j++) ok = fr[e[2 + j]]; if (!ok) continue; u lo = 0, hi = 0; for (int j = 0; j < sz[t]; j++) { const int z = idxOf[e[2 + j]]; if (z < 64) lo |= 1ull << z; else hi |= 1ull << (z - 64); } v.push_back({hi | (u)c << 48, lo}); } }
#ifdef PLANTED
    for (auto& a : plan2) if (size2(a) == sz[t] && cst(a[1]) > K[t] && cst(a[1]) <= KL[t]) v.push_back({a[1], a[0]});
#endif
    sort(v.begin(), v.end()); for (int e = CONV; e <= d; e++) if (lev[e].esrc[t] != OWN) lev[e].end[t] = e == CONV ? KL[t] : lev[e - 1].end[t]; }          // a level can be filled as far as the one above; lists made by Gen stay as they are
  haveE = true; st.eSec += now() - c0; }
// ---------- which sets to try ----------
static inline long long atc(const u* top, size_t ln, bool all, int lim, size_t i) { return i < ln ? cst(top[i]) : all ? INF : lim + 1; }          // least cost of a class when the first i sets are used up
static bool choose(const int* cl, long long W, const u* const* top, const size_t* ln, const bool* all, const int* lim, size_t* ix) {          // ix[t]: number of sets of kind t to try; false: the lists do not reach
  int a[NK], m = 0; for (int t = 0; t < nk; t++) { ix[t] = 0; if (cl[t]) a[m++] = t; }
  if (m == 1) { const int t = a[0]; const size_t j = upper(top[t], 0, ln[t], W / cl[t]); if (ln[t] && cst(top[t][0]) > W / cl[t]) { ix[t] = 0; return true; } if (cl[t] * atc(top[t], ln[t], all[t], lim[t], j) > W) { ix[t] = j; return true; } return false; }
  if (m == 2) { const int s = a[0], t = a[1]; size_t best = SIZE_MAX; for (size_t i = 0; i < best; ) { const long long need = W - cl[s] * atc(top[s], ln[s], all[s], lim[s], i); size_t j = 0; bool ok = true; if (need >= 0) { const long long c = need / cl[t]; j = !ln[t] || cst(top[t][0]) > c ? 0 : upper(top[t], 0, ln[t], c); ok = cl[t] * atc(top[t], ln[t], all[t], lim[t], j) > need; }
      if (ok && i + j < best) { best = i + j; ix[s] = i; ix[t] = j; } if (i >= ln[s]) break; i = upper(top[s], i, ln[s], cst(top[s][i])); } return best != SIZE_MAX; }
  long long sum = 0, at[NK]; double rate[NK]; size_t nx[NK]; auto look = [&](int t) { if (ix[t] >= ln[t]) { rate[t] = 1e300; return; } nx[t] = upper(top[t], ix[t], ln[t], at[t]); const long long b = atc(top[t], ln[t], all[t], lim[t], nx[t]); rate[t] = (double)(nx[t] - ix[t]) / (double)min<long long>(cl[t] * (b - at[t]), max<long long>(1, W + 1 - sum)); };
  for (int q = 0; q < m; q++) { const int t = a[q]; at[t] = atc(top[t], ln[t], all[t], lim[t], 0); sum += cl[t] * at[t]; } for (int q = 0; q < m; q++) look(a[q]);
  while (sum <= W) { int b = -1; for (int q = 0; q < m; q++) if (rate[a[q]] < 1e299 && (b < 0 || rate[a[q]] < rate[b])) b = a[q]; if (b < 0) return false; ix[b] = nx[b]; const long long c = atc(top[b], ln[b], all[b], lim[b], nx[b]); sum += cl[b] * (c - at[b]); at[b] = c; look(b); }
  for (bool more = true; more;) { more = false; for (int q = 0; q < m; q++) { const int t = a[q]; if (!ix[t]) continue; const int c = cst(top[t][ix[t] - 1]); size_t lo = 0, hi = ix[t]; while (lo < hi) { const size_t y = (lo + hi) / 2; if (cst(top[t][y]) < c) lo = y + 1; else hi = y; } if (sum - cl[t] * (at[t] - c) > W) { sum -= cl[t] * (at[t] - c); at[t] = c; ix[t] = lo; more = true; } } }          // take back what is not needed
  return true; }
// sampling: at depth d < 3 only pick[d] children, drawn at random, are visited; estOut = estimated CPU time below the node
static int pick[3] = {0, 0, 0}; static mt19937_64 rng; static double estOut; static vector<array<double, 8>> trace; static double trc[8]; static int splitk = 1, splitme = 0; static long long rootLo = 0, rootHi = LLONG_MAX;
static long long node(int d);
// the first class: the sets to try at the root (without those whose mirror image came before) are numbered from 0; the processes take the next number from a common counter, and write one line for each
static atomic<long long>* queue_; static vector<char> doneBefore; static long long nextNo = -1;
static long long takeNo() { for (;;) { const long long k = queue_->fetch_add(1); if (k >= (long long)doneBefore.size() || !doneBefore[k]) return k; } }
// ---------- depth 3 and more, as long as the lists reach ----------
// Limits from a table: for the classes left (number ci) and the weight W left, tab[ci][W] holds x[t] with sum cl[t] (x[t] + 1) > W; every set of kind t up to cost x[t] is tried. Any such x is right; the table takes those for
// which the whole board has the fewest sets, counted by how many of them fit into the points left.
struct Lim { short x[NK]; }; static vector<vector<Lim>> tab; static int mulc[NK + 1]; static bool TIGHT = true; static vector<double> cum[NK];          // cum[t][c]: sets of kind t with cost <= c on the whole board
static double bias[NK];
static void makeTab(int Wt) {
  mulc[0] = 1; for (int t = 0; t < nk; t++) mulc[t + 1] = mulc[t] * (cnt0[t] + 1); tab.resize(mulc[nk]); const int top = 1400;
  vector<double> den[NK]; for (int t = 0; t < nk; t++) { den[t].assign(top + 2, 0); const int lo = leastCost[min(sz[t], 9)]; for (int c = 0; c <= top; c++) { double a = 0; int m = 0; for (int e = c - 4; e <= c + 4; e++) if (e >= 0 && e <= K[t] && e < (int)cum[t].size()) { a += cum[t][e] - (e ? cum[t][e - 1] : 0); m++; } den[t][c] = c < lo ? 0 : c <= K[t] ? a / max(1, m) + 1e-3 : 1e30; } }
  for (int ci = 1; ci < mulc[nk]; ci++) { int k[NK], pts = 0, r = 0; for (int t = 0; t < nk; t++) { k[t] = ci / mulc[t] % (cnt0[t] + 1); pts += k[t] * sz[t]; r += k[t]; } if (r < 2) continue; double f[NK]; for (int t = 0; t < nk; t++) { f[t] = 1; for (int j = 0; j < sz[t]; j++) f[t] *= max(0.05, (double)(pts - j)) / (n - j); f[t] *= bias[t]; }
    Lim x; long long sum = 0; for (int t = 0; t < nk; t++) { x.x[t] = 0; if (k[t]) { int c = 0; while (c < top && den[t][c + 1] == 0) c++; x.x[t] = (short)c; sum += (long long)k[t] * (c + 1); } } auto& T = tab[ci]; T.resize(Wt + 1); int w = 0; for (; w <= Wt && w < sum; w++) T[w] = x;
    while (w <= Wt) { int b = -1; double bv = 1e300; for (int t = 0; t < nk; t++) if (k[t] && x.x[t] < top) { const double v = den[t][x.x[t] + 1] * f[t] / k[t]; if (v < bv) { bv = v; b = t; } } if (b < 0) break; x.x[b]++; sum += k[b]; for (; w <= Wt && w < sum; w++) T[w] = x; } for (; w <= Wt; w++) { for (int t = 0; t < nk; t++) x.x[t] = 32000; T[w] = x; } } }
static inline size_t filt2(const u* L0, const u* L1, size_t a, size_t b, u slo, u shi, u* o0, u* o1) { const __m512i v0 = _mm512_set1_epi64((long long)slo), v1 = _mm512_set1_epi64((long long)shi); size_t k = 0;
  for (; a < b; a += 8) { const __mmask8 in = b - a >= 8 ? 0xff : (__mmask8)((1u << (b - a)) - 1); const __m512i x = _mm512_maskz_loadu_epi64(in, L0 + a), y = _mm512_maskz_loadu_epi64(in, L1 + a); const __mmask8 q = _mm512_mask_testn_epi64_mask(_mm512_mask_testn_epi64_mask(in, x, v0), y, v1); if (!q) continue;
    _mm512_storeu_si512((void*)(o0 + k), _mm512_maskz_compress_epi64(q, x)); _mm512_storeu_si512((void*)(o1 + k), _mm512_maskz_compress_epi64(q, y)); k += (size_t)__builtin_popcount((unsigned)q); } return k; }
static void lastUsed(int d) {          // the last used-up set of each kind at depth d, from the levels above
  Lev& A = lev[d]; for (int t = 0; t < nk; t++) if (A.cl[t]) { A.P[t] = lev[CONV].P[t]; bool have = false; for (int e = CONV + 1; e <= d; e++) if (lev[e].beg[t]) { const Lev& B = lev[e - 1]; const u lo = B.p[t][0][lev[e].beg[t] - 1], hi = B.p[t][1][lev[e].beg[t] - 1]; if (!have || hi > A.P[t].w[1] || (hi == A.P[t].w[1] && lo > A.P[t].w[0])) { A.P[t].form = 2; A.P[t].w[0] = lo; A.P[t].w[1] = hi; have = true; } } } }
static long long handOver(int d, const int* x, const int* k, int r1, int W1, u slo, u shi, const size_t* beg) {          // the child at depth d + 1 goes to the general search: the lists do not reach
  Lev& A = lev[d]; Lev& N = lev[d + 1]; N.r = r1; N.W = W1; N.s = {{slo, shi, 0}}; N.used = {{A.used.w[0] | slo, A.used.w[1] | shi, 0}};
  for (int z = 0; z < nk; z++) { N.cl[z] = k[z]; N.n[z] = N.esrc[z] = 0; if (!k[z]) continue; N.src[z] = N.beg[z] = beg[z]; N.lim[z] = -1; N.end[z] = A.end[z]; N.x0[z] = min(x[z], A.end[z]); } lastUsed(d + 1); return node(d + 1); }
static long long tight1(int d, int t) {          // one kind left; the list holds the sets to try
  Lev& A = lev[d]; Lev& N = lev[d + 1]; st.nodes[d]++; const size_t m = A.n[t]; const int r1 = A.r - 1; long long cnt = 0; const u *L0 = A.p[t][0], *L1 = A.p[t][1]; st.tries += (long long)m;
  if (r1 == 1) { for (size_t q = 0; q < m; q++) { SKIP2(L0[q], L1[q]); const u flo = fullLo & ~(A.used.w[0] | L0[q]), fhi = (fullHi & ~(A.used.w[1] | L1[q])) | (u)(A.W - cst(L1[q])) << 48; st.tests++; if ((fhi > L1[q] || (fhi == L1[q] && flo > L0[q])) && sidon2(flo, fhi & HM)) cnt++; } return cnt; }
  if (timeUp()) return 0; size_t e = m;
  for (size_t q = 0; q < m; q++) { const u slo = L0[q], shi = L1[q] & HM; const int c = cst(L1[q]), W1 = A.W - c, x = W1 / r1; if (x < c) break; SKIP2(slo, shi);
    if (x > A.lim[t]) { if (x > A.end[t]) { int k[NK] = {0}, xx[NK] = {0}; size_t b[NK] = {0}; k[t] = r1; xx[t] = x; b[t] = q + 1; cnt += handOver(d, xx, k, r1, W1, slo, shi, b); L0 = A.p[t][0]; L1 = A.p[t][1]; e = A.n[t]; continue; } ext(d, t, x); L0 = A.p[t][0]; L1 = A.p[t][1]; e = A.n[t]; }
    while (e > q + 1 && cst(L1[e - 1]) > x) e--;
    room(N, t, e - q); st.scan[d + 1] += (long long)(e - q - 1); const size_t k = filt2(L0, L1, q + 1, e, slo, shi, N.p[t][0], N.p[t][1]); if (!k) { st.weight++; continue; }
    N.r = r1; N.W = W1; N.cl[t] = r1; N.s = {{slo, shi, 0}}; N.used.w[0] = A.used.w[0] | slo; N.used.w[1] = A.used.w[1] | shi; N.n[t] = k; N.src[t] = e; N.beg[t] = q + 1; N.lim[t] = x; N.end[t] = A.end[t]; N.esrc[t] = 0; cnt += tight1(d + 1, t); L0 = A.p[t][0]; L1 = A.p[t][1]; }
  return cnt; }
// ---------- the inner search with bit tables ----------
// The sets of a node at depth d get numbers (their places in the lists); for a set that is taken, a row of bits says which sets are disjoint from it. A node below is then a row of bits: the sets that may still be used.
// Lists, rows and nodes are filled only as far as a limit asks for, as in ext.
static const int TWX = 24, PMAX = 1500;
struct BL { alignas(64) u cand[TWX]; int val[NK], bnd[NK], cl[NK]; u slo, shi, ulo, uhi; int row; };          // a node: cand is right for the places below val; the places below bnd are used up; set taken last, union of the sets taken
struct BK { int d, off[NK], cap[NK], np[NK], lam[NK], first[NK]; unsigned short pos[NK][PMAX]; unsigned short rl[64 * TWX][NK]; alignas(64) u rows[64 * TWX][TWX]; BL l[13]; };          // pos[t][c]: number of sets of cost <= c, for first[t] <= c <= lam[t]; rl: how far a row is filled
static BK* bk[16]; static int BITS = 4;
static inline int up64(int x) { return (x + 63) & ~63; }
static inline void rowTo(BK& B, const Lev& A, int id, int z, int P, u slo, u shi) { int a = B.rl[id][z]; if (a >= P) return; P = min(B.np[z], up64(P)); a &= ~7; uint8_t* o = (uint8_t*)(B.rows[id] + B.off[z]) + a / 8; const __m512i v0 = _mm512_set1_epi64((long long)slo), v1 = _mm512_set1_epi64((long long)shi); const u *L0 = A.p[z][0], *L1 = A.p[z][1];
  for (; a < P; a += 8, o++) { const __mmask8 in = P - a >= 8 ? 0xff : (__mmask8)((1u << (P - a)) - 1); *o = (uint8_t)_mm512_mask_testn_epi64_mask(_mm512_mask_testn_epi64_mask(in, _mm512_maskz_loadu_epi64(in, L0 + a), v0), _mm512_maskz_loadu_epi64(in, L1 + a), v1); } B.rl[id][z] = (unsigned short)P; }
static void candTo(BK& B, const Lev& A, int l, int z, int P) { BL& L = B.l[l]; const int a = L.val[z]; if (a >= P) return; P = min(B.np[z], up64(P)); u* c = L.cand + B.off[z]; const int w0 = a / 64, w1 = (P - 1) / 64; if (l) { candTo(B, A, l - 1, z, P); rowTo(B, A, L.row, z, P, L.slo, L.shi); }
  for (int w = w0; w <= w1; w++) { u v = l ? B.l[l - 1].cand[B.off[z] + w] & B.rows[L.row][B.off[z] + w] : ~0ull; if (64 * (w + 1) > P) v &= (1ull << (P & 63)) - 1; if (w == w0 && (a & 63)) c[w] |= v & ~0ull << (a & 63); else c[w] = v; } L.val[z] = P; }
static bool grow(BK& B, int z, int x) {          // the list of kind z up to cost x; false: not possible here
  Lev& A = lev[B.d]; if (x > A.end[z] || x >= PMAX) return false; ext(B.d, z, x); if (A.n[z] > (size_t)B.cap[z]) return false; const int nn = (int)A.n[z], lm = min(A.lim[z], PMAX - 1); for (int q = B.np[z]; q < nn; q++) for (int y = 0; y < NK; y++) B.rl[64 * B.off[z] + q][y] = 0;
  const u* H = A.p[z][1]; int q = B.np[z], c = B.lam[z] + 1; if (!B.np[z]) { B.first[z] = nn ? cst(H[0]) : PMAX; c = B.first[z]; } for (; c <= lm; c++) { while (q < nn && cst(H[q]) <= c) q++; B.pos[z][c] = (unsigned short)q; } B.np[z] = nn; B.lam[z] = lm; return true; }
static inline int place(const BK& B, int z, int x) { return x < B.first[z] ? 0 : B.pos[z][x]; }
static long long brec(BK& B, int l, int ci, int r, int W) {
  Lev& A = lev[B.d]; BL& L = B.l[l]; BL& N = B.l[l + 1]; const Lim& X = tab[ci][W]; st.nodes[B.d + l]++; long long cnt = 0; if (timeUp()) return 0; int k[NK]; for (int z = 0; z < nk; z++) k[z] = L.cl[z];
  for (int t = 0; t < nk; t++) { if (!L.cl[t]) continue; const int P = place(B, t, X.x[t]), o = B.off[t]; if (!P) continue; const int c1 = ci - mulc[t]; k[t]--; const Lim* T = r > 2 ? tab[c1].data() : nullptr;
    for (int w = 0; 64 * w < P; w++) for (;;) { u v = L.cand[o + w]; if (64 * (w + 1) > P) v &= (1ull << (P & 63)) - 1; if (!v) break; const int q = 64 * w + __builtin_ctzll(v); L.cand[o + w] ^= v & -v; st.tries++; const u lo = A.p[t][0][q], h = A.p[t][1][q], hi = h & HM; SKIP2(lo, hi); const int W1 = W - cst(h);
      if (r == 2) { int z = t; for (int y = 0; y < nk; y++) if (k[y]) z = y; const u flo = fullLo & ~(A.used.w[0] | L.ulo | lo), fhi = (fullHi & ~(A.used.w[1] | L.uhi | hi)) | (u)W1 << 48; st.tests++; Prev Q; if (z == t) Q = {{lo, h, 0}, 2}; else if (L.bnd[z]) Q = {{A.p[z][0][L.bnd[z] - 1], A.p[z][1][L.bnd[z] - 1], 0}, 2}; else Q = A.P[z]; if (after(Q, flo, fhi) && sidon2(flo, fhi & HM)) cnt++; continue; }
      const Lim& Y = T[W1]; const int id = 64 * o + q; u any = 0; bool far = false; int p[NK];
      for (int z = 0; z < nk; z++) { if (!k[z]) continue; const int x = Y.x[z]; if (x > B.lam[z] && !grow(B, z, x)) { far = true; break; } const int m = p[z] = place(B, z, x); if (!m) continue; if (L.val[z] < m) candTo(B, A, l, z, m); rowTo(B, A, id, z, m, lo, hi); const u *a = L.cand + B.off[z], *b = B.rows[id] + B.off[z]; const int f = m / 64; for (int i = 0; i < f; i++) any |= a[i] & b[i]; if (m & 63) any |= a[f] & b[f] & ((1ull << (m & 63)) - 1); }
      if (far) { int xx[NK]; size_t b[NK]; for (int z = 0; z < nk; z++) { xx[z] = Y.x[z]; b[z] = z == t ? q + 1 : L.bnd[z]; } cnt += handOver(B.d, xx, k, r - 1, W1, L.ulo | lo, L.uhi | hi, b); continue; }
      if (!any) { st.weight++; continue; }
      for (int z = 0; z < nk; z++) { N.cl[z] = k[z]; N.bnd[z] = z == t ? q + 1 : L.bnd[z]; N.val[z] = 0; if (!k[z] || !p[z]) continue; const int m = min(up64(p[z]), L.val[z]); N.val[z] = m; const u *a = L.cand + B.off[z], *b = B.rows[id] + B.off[z]; u* c = N.cand + B.off[z]; for (int i = 0; 64 * i < m; i++) c[i] = a[i] & b[i]; }
      N.slo = lo; N.shi = hi; N.ulo = L.ulo | lo; N.uhi = L.uhi | hi; N.row = id; cnt += brec(B, l + 1, c1, r - 1, W1); }
    k[t]++; L.bnd[t] = max(L.bnd[t], P); }
  return cnt; }
static long long bits(int d, int ci) {
  if (!bk[d]) { bk[d] = (BK*)aligned_alloc(64, (sizeof(BK) + 63) & ~(size_t)63); if (!bk[d]) { fprintf(stderr, "no memory\n"); exit(3); } } BK& B = *bk[d]; Lev& A = lev[d]; B.d = d; int act = 0; for (int t = 0; t < nk; t++) act += A.cl[t] > 0; const int cw = TWX / act; int o = 0; for (int t = 0; t < nk; t++) if (A.cl[t]) { if (A.n[t] > (size_t)(64 * cw)) return -1; B.off[t] = o; B.cap[t] = 64 * cw; o += cw; }
  lastUsed(d); BL& L = B.l[0]; for (int t = 0; t < nk; t++) { L.cl[t] = A.cl[t]; L.val[t] = L.bnd[t] = 0; B.np[t] = 0; B.lam[t] = -1; if (A.cl[t]) { if (!grow(B, t, A.lim[t] >= PMAX ? PMAX - 1 : A.lim[t])) return -1; candTo(B, A, 0, t, B.np[t]); } } L.ulo = L.uhi = 0; return brec(B, 0, ci, A.r, A.W); }
static long long tight(int d, int ci) {          // the lists hold the sets to try
  if (BITS && d >= BITS) { const long long c = bits(d, ci); if (c >= 0) return c; } Lev& A = lev[d]; int act = 0, one = -1; for (int t = 0; t < nk; t++) if (A.cl[t]) { act++; one = t; } if (act == 1) { for (int t = 0; t < nk; t++) if (t != one) lev[d + 1].cl[t] = 0; for (int e = d + 1; e < d + A.r; e++) for (int t = 0; t < nk; t++) lev[e].cl[t] = 0; return tight1(d, one); }
  Lev& N = lev[d + 1]; st.nodes[d]++; if (timeUp()) return 0; const int r1 = A.r - 1; long long cnt = 0; size_t ix[NK], from[NK], e[NK]; for (int t = 0; t < nk; t++) { from[t] = 0; ix[t] = e[t] = A.cl[t] ? A.n[t] : 0; st.tries += (long long)ix[t]; }
  if (r1 == 1) { lastUsed(d); for (int t = 0; t < nk; t++) { if (!ix[t]) continue; int o = -1; for (int z = 0; z < nk; z++) if (A.cl[z] && z != t) o = z; for (size_t q = 0; q < ix[t]; q++) { SKIP2(A.p[t][0][q], A.p[t][1][q]); const u flo = fullLo & ~(A.used.w[0] | A.p[t][0][q]), fhi = (fullHi & ~(A.used.w[1] | A.p[t][1][q])) | (u)(A.W - cst(A.p[t][1][q])) << 48; st.tests++; if (after(A.P[o], flo, fhi) && sidon2(flo, fhi & HM)) cnt++; } A.P[t].form = 2; A.P[t].w[0] = A.p[t][0][ix[t] - 1]; A.P[t].w[1] = A.p[t][1][ix[t] - 1]; } return cnt; }
  int k[NK]; for (int z = 0; z < nk; z++) k[z] = A.cl[z];
  for (int t = 0; t < nk; t++) { if (!ix[t]) continue; const int c1 = ci - mulc[t]; k[t]--; const vector<Lim>& T = tab[c1];
    for (size_t q = 0; q < ix[t]; q++) { const u slo = A.p[t][0][q], h = A.p[t][1][q], shi = h & HM; SKIP2(slo, shi); const int W1 = A.W - cst(h); const Lim& X = T[W1]; bool far = false; for (int z = 0; z < nk; z++) if (k[z] && X.x[z] > A.lim[z]) { if (X.x[z] > A.end[z]) far = true; else { ext(d, z, X.x[z]); e[z] = A.n[z]; } }
      if (far) { int xx[NK]; size_t b[NK]; for (int z = 0; z < nk; z++) { xx[z] = X.x[z]; b[z] = z == t ? q + 1 : from[z]; } cnt += handOver(d, xx, k, r1, W1, slo, shi, b); continue; }
      size_t m = 0; for (int z = 0; z < nk; z++) { if (!k[z]) continue; const size_t a = z == t ? q + 1 : from[z]; const u* H = A.p[z][1]; size_t b = e[z]; const int x = X.x[z]; while (b < A.n[z] && cst(H[b]) <= x) b++; while (b > a && cst(H[b - 1]) > x) b--; e[z] = b; if (b < a) b = a; room(N, z, b - a); st.scan[d + 1] += (long long)(b - a); N.n[z] = filt2(A.p[z][0], H, a, b, slo, shi, N.p[z][0], N.p[z][1]); N.src[z] = b; N.beg[z] = a; N.lim[z] = x; m += N.n[z]; }
      if (!m) { st.weight++; continue; }
      N.r = r1; N.W = W1; N.s = {{slo, shi, 0}}; N.used.w[0] = A.used.w[0] | slo; N.used.w[1] = A.used.w[1] | shi; for (int z = 0; z < nk; z++) { N.cl[z] = k[z]; N.end[z] = A.end[z]; N.esrc[z] = 0; } cnt += tight(d + 1, c1); }
    from[t] = ix[t]; k[t]++; }
  return cnt; }
// takes set q of kind t at depth d. from: sets of each kind that are used up; least: no usable set of the kind costs less; P: last used-up sets. stop: no dearer set of this kind can be taken either
static long long child(int d, int t, size_t q, const size_t* from, const long long* least, const Prev* P, bool& stop) {
  Lev& A = lev[d]; Lev& N = lev[d + 1]; const int w = d < CONV ? 3 : 2, c = cst(A.p[t][w - 1][q]), W1 = A.W - c; Msk<3> s = {{0, 0, 0}}, us = A.used; for (int i = 0; i < w; i++) { s.w[i] = A.p[t][i][q]; if (i == w - 1) s.w[i] &= HM; us.w[i] |= s.w[i]; }
#ifdef PLANTED
  if (d < CONV ? !on3(s.w) : !on2(s.w[0], s.w[1])) return 0;
#endif
  Prev Q; Q.form = w; for (int i = 0; i < w; i++) Q.w[i] = A.p[t][i][q];
  if (A.r == 2) { st.tests++; int last = -1; for (int z = 0; z < nk; z++) if (A.cl[z] - (z == t)) last = z; if (d < CONV) { fprintf(stderr, "a shape with fewer than five classes\n"); exit(3); } const u flo = fullLo & ~us.w[0], fhi = fullHi & ~us.w[1]; return after(last == t ? Q : P[last], flo, fhi | (u)W1 << 48) && sidon2(flo, fhi); }
  long long sl = W1; for (int z = 0; z < nk; z++) { N.cl[z] = A.cl[z] - (z == t); if (N.cl[z]) sl -= N.cl[z] * (z == t ? c : least[z]); } if (sl < 0) { stop = true; return 0; }
  N.r = A.r - 1; N.W = W1; N.used = us; N.s = s; for (int z = 0; z < nk; z++) { N.n[z] = N.esrc[z] = 0; N.src[z] = N.beg[z] = z == t ? q + 1 : from[z]; N.lim[z] = (int)min<long long>(INF, z == t ? c : least[z]) - 1; N.end[z] = A.end[z]; N.P[z] = z == t ? Q : P[z]; }
  if (d + 1 == CONV) { nR = 0; memset(idxOf, -1, sizeof idxOf); for (int i = 0; i < 3; i++) { F3[i] = (n >= 64 * (i + 1) ? ~0ull : n > 64 * i ? (1ull << (n - 64 * i)) - 1 : 0) & ~us.w[i]; for (u f = F3[i]; f; f &= f - 1) { const int x = 64 * i + __builtin_ctzll(f) + 1; idxOf[x] = nR; if (nR >= 112) { fprintf(stderr, "more than 112 points at depth 3\n"); exit(3); } R[nR++] = x; } }
    nF0 = __builtin_popcountll(F3[0]); nF1 = __builtin_popcountll(F3[1]); fullLo = nR >= 64 ? ~0ull : (1ull << nR) - 1; fullHi = nR <= 64 ? 0 : (1ull << (nR - 64)) - 1; N.used = {{0, 0, 0}}; haveE = false; slow = 0;
#ifdef PLANTED
    toBranch();
#endif
  }
  return node(d + 1); }
static long long node(int d) {
  Lev& A = lev[d]; if (d >= CONV && TIGHT) { int ci = 0; for (int t = 0; t < nk; t++) ci += A.cl[t] * mulc[t]; const Lim& X = tab[ci][A.W]; bool ok = true; for (int t = 0; t < nk; t++) if (A.cl[t] && (X.x[t] > A.end[t] || A.lim[t] >= INF)) ok = false; if (ok) { for (int t = 0; t < nk; t++) if (A.cl[t]) ext(d, t, X.x[t]); return tight(d, ci); } }
  st.nodes[d]++; if (timeUp()) return 0; const int w = d < CONV ? 3 : 2; long long least[NK], sl; bool all[NK]; const u* top[NK]; size_t ix[NK], from[NK];
  if (d) for (int t = 0; t < nk; t++) if (A.cl[t]) ext(d, t, A.x0[t]);
  for (;;) { sl = A.W; for (int t = 0; t < nk; t++) { top[t] = A.p[t][w - 1]; least[t] = 0; if (A.cl[t]) { least[t] = A.n[t] ? cst(top[t][0]) : A.lim[t] >= INF ? INF : A.lim[t] + 1; sl -= A.cl[t] * least[t]; } } if (sl < 0) { st.weight++; return 0; }
    for (int t = 0; t < nk; t++) all[t] = A.cl[t] ? least[t] + sl <= A.lim[t] : true; if (choose(A.cl, A.W, top, A.n, all, A.lim, ix)) break;
    long long miss = A.W + 1; int c = 0; for (int t = 0; t < nk; t++) if (A.cl[t]) { miss -= (long long)A.cl[t] * (A.lim[t] + 1); if (A.lim[t] < A.end[t]) c += A.cl[t]; }
    if (c) { const int dl = (int)(miss / c) + 1 + MARG; for (int t = 0; t < nk; t++) if (A.cl[t] && A.lim[t] < A.end[t]) ext(d, t, A.lim[t] + dl); continue; }
    if (d < CONV) { fprintf(stderr, "the lists do not reach at depth %d\n", d); exit(3); }
    if (!haveE && A.r > RR && (slow > EAFTER || A.r > GENR)) { makeE(d); continue; }
    const double t0 = now(); const u flo = fullLo & ~A.used.w[0], fhi = fullHi & ~A.used.w[1];
    if (A.r > RR) { st.gen++; int X[128], m = 0; for (int q = 0; q < nR; q++) if (q < 64 ? flo >> q & 1 : fhi >> (q - 64) & 1) X[m++] = R[q]; gen_.prep(X, m);          // complete lists: a set dearer than least + sl leaves too little for the others
      int one = 0; while (!A.cl[one] || A.lim[one] >= least[one] + sl) one++;          // the largest size whose list does not reach: with this list alone the node can go on
      for (int t = 0; t < nk; t++) if (A.cl[t] && (t == one || !GMODE)) { static vector<Key> v; v.clear(); const long long to = least[t] + (GMODE == 1 ? sl / A.cl[t] : sl); if (to > A.lim[t]) gen_.run(sz[t], A.lim[t], (int)to, &v);
#ifdef PLANTED
        for (auto& a : plan2) if (size2(a) == sz[t] && !(a[0] & ~flo) && !(a[1] & HM & ~fhi) && cst(a[1]) > A.lim[t] && cst(a[1]) <= to) v.push_back({a[1], a[0]});
#endif
        sort(v.begin(), v.end()); st.genSets += (long long)v.size(); room(A, t, A.n[t] + v.size()); for (const Key& k : v) { A.p[t][0][A.n[t]] = k.lo; A.p[t][1][A.n[t]++] = k.hi; } A.lim[t] = A.end[t] = to >= least[t] + sl ? (int)INF : (int)to; A.esrc[t] = OWN; }
      const double g = now() - t0; st.genSec += g; slow += g; continue; }
    st.rem++;
#ifdef PLANTED
    { for (auto& a : plan2) if (!(a[0] & ~flo) && !(a[1] & HM & ~fhi)) { int t = 0; while (sz[t] != size2(a)) t++; if (!after(A.P[t], a[0], a[1])) return 0; } return 1; }
#endif
    const long long back = rem_.run(flo, fhi, A.cl, A.P); st.remSec += now() - t0; return back; }
  long long cnt = 0; Prev P2[NK]; size_t total = 0; for (int t = 0; t < nk; t++) { P2[t] = A.P[t]; from[t] = 0; total += ix[t]; const long long x = A.cl[t] ? atc(top[t], A.n[t], all[t], A.lim[t], ix[t]) : 0; lev[d + 1].x0[t] = (int)(x >= INF ? A.lim[t] : x); } st.tries += (long long)total; if (!total) st.none++;
#ifndef PLANTED
  if (!d) { printf("root: %zu sets to try:", total); for (int t = 0; t < nk; t++) printf(" %zu %d-sets", ix[t], sz[t]); printf("\n"); fflush(stdout); }
#endif
  auto used_up = [&](int t) { least[t] = atc(A.p[t][w - 1], A.n[t], all[t], A.lim[t], ix[t]); from[t] = ix[t]; P2[t].form = w; for (int i = 0; i < w; i++) P2[t].w[i] = A.p[t][i][ix[t] - 1]; };
  if (d < 3 && pick[d]) { double est = 0, below = 0; const double c0 = now(); long long l0[NK]; for (int z = 0; z < NK; z++) l0[z] = least[z]; int done = 0; if (total) for (int i = 0; i < pick[d]; i++) { size_t q = rng() % total; int t = 0; for (int z = 0; z < nk; z++) { least[z] = l0[z]; from[z] = 0; P2[z] = A.P[z]; } for (; q >= ix[t]; t++) { q -= ix[t]; if (ix[t]) used_up(t); }
      bool skip = false, stop = false; for (int z = 0; z < nk; z++) if (A.cl[z] && least[z] >= INF) skip = true; trc[2 * d] = t * 1e9 + (double)q; trc[2 * d + 1] = cst(A.p[t][w - 1][q]); estOut = 0; const double s0 = now(); if (!skip) cnt += child(d, t, q, from, least, P2, stop); const double s1 = now() - s0; below += s1; est += d == 2 ? s1 : estOut > 0 ? estOut : s1; done++; if (d == 2) { trc[6] = s1; trc[7] = (double)total; trace.push_back({trc[0], trc[1], trc[2], trc[3], trc[4], trc[5], trc[6], trc[7]}); } }
    estOut = (done ? est / done * (double)total : 0) + (now() - c0 - below) + 1e-9; return cnt; }
  size_t no = 0;
  for (int t = 0; t < nk; t++) { if (!ix[t]) continue; bool stop = false; for (size_t q = 0; q < ix[t] && (!stop || !d) && !aborted; q++) {          // at the root all sets are numbered, whatever stop says
      if (!d) { if (sym) { u m[3] = {0, 0, 0}; for (int i = 0; i < w; i++) for (u f = A.p[t][i][q] & (i == w - 1 ? HM : ~0ull); f; f &= f - 1) { const int x = n - 1 - (64 * i + __builtin_ctzll(f)); m[x >> 6] |= 1ull << (x & 63); } bool before = false; for (int i = w - 1; i >= 0; i--) { const u a = m[i], b = A.p[t][i][q] & (i == w - 1 ? HM : ~0ull); if (a != b) { before = a < b; break; } } if (before) continue; }
        const long long me = (long long)no++; if (me < rootLo || me >= rootHi) continue; if (!queue_) { if (me % splitk != splitme) continue; }
        else { if (nextNo < 0) nextNo = takeNo(); if (me != nextNo) continue; const Stat a = st; long long na = 0, nb = 0; for (int i = 0; i < 24; i++) na += st.nodes[i]; const double t0 = now(); const long long c = child(d, t, q, from, least, P2, stop); for (int i = 0; i < 24; i++) nb += st.nodes[i]; cnt += c;
          printf("R %lld %d %d %lld %lld %lld %lld %.1f", me, sz[t], cst(A.p[t][w - 1][q]), c, st.tries - a.tries, nb - na, st.tests - a.tests, now() - t0); for (int i = 0; i < w; i++) for (u f = A.p[t][i][q] & (i == w - 1 ? HM : ~0ull); f; f &= f - 1) printf(" %d", 64 * i + __builtin_ctzll(f) + 1); printf("\n"); fflush(stdout); nextNo = takeNo(); continue; } }
      cnt += child(d, t, q, from, least, P2, stop); }
    used_up(t); if (least[t] >= INF) break; }          // INF: no class of this kind is possible any more
  if (!d) printf("root: %zu sets without mirror images\n", no);
  return cnt; }
static void makeBlocks(Cat& c, int s) {          // for files that are sorted by the four points of least weight (cutcat); other files are read whole
  int rk[256] = {0}; vector<int> o; for (int x = 1; x <= n; x++) o.push_back(x); stable_sort(o.begin(), o.end(), [](int a, int b) { return wt[a] < wt[b]; }); for (int i = 0; i < n; i++) rk[o[i]] = i; unsigned last = 0;
  for (long long q = 0; q < c.nrec; q++) { const unsigned char* e = c.p + 16 * q; int a[4] = {255, 255, 255, 255}; for (int j = 0; j < s; j++) { int r = rk[e[2 + j]]; for (int i = 0; i < 4; i++) if (r < a[i]) swap(r, a[i]); } const unsigned key = (unsigned)a[0] << 24 | (unsigned)a[1] << 16 | (unsigned)a[2] << 8 | (unsigned)a[3];
    if (!q || key != last) { last = key; c.blk.push_back({{(unsigned char)o[a[0]], (unsigned char)o[a[1]], (unsigned char)o[a[2]], (unsigned char)o[a[3]]}, q}); if ((long long)c.blk.size() > c.nrec / 8 + 1000) { vector<Blk>().swap(c.blk); return; } } } }
static Cat openCat(const string& f, int s) { FILE* h = fopen(f.c_str(), "rb"); if (!h) { perror(f.c_str()); exit(2); } unsigned char hd[16]; if (fread(hd, 1, 16, h) != 16 || memcmp(hd, "SIDC", 4) || hd[4] != s || hd[5] != n) { fprintf(stderr, "%s: not the list of the %d-sets of [%d]\n", f.c_str(), s, n); exit(2); }
  Cat c; c.K = hd[6] | hd[7] << 8; memcpy(&c.nrec, hd + 8, 8); fseek(h, 0, SEEK_END); if (ftell(h) != 16 + 16 * c.nrec) { fprintf(stderr, "%s: wrong length\n", f.c_str()); exit(2); } void* q = mmap(nullptr, (size_t)(16 + 16 * c.nrec), PROT_READ, MAP_SHARED, fileno(h), 0); if (q == MAP_FAILED) { perror("mmap"); exit(2); } c.p = (const unsigned char*)q + 16; fclose(h); return c; }
// LISTS: text file with lines "size file K": the list of the size and the limit of the short list at every node. SHAPE: "14x3 13x8", larger sizes first.
int main(int ac, char** v) {
  if (ac < 4) { fprintf(stderr, "usage: [SAMPLE=\"a b c\" SEED=s] [PROCS=k OUT=prefix [QUEUE=1 [DONE=file]]] [ROOT=lo:hi] [NOSYM=1] [EAFTER=4] [GENR=4] [MARG=2] [BITS=4] rb n LISTS SHAPE\n"); return 2; } n = atoi(v[1]); if (n > 176) return 2; const int half = max(1, (n - 1) / 2); for (int x = 1; x <= n; x++) wt[x] = U42[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)];
  if (getenv("NOSYM")) sym = false; if (getenv("EAFTER")) EAFTER = atof(getenv("EAFTER")); if (getenv("GENR")) GENR = atoi(getenv("GENR")); if (getenv("GMODE")) GMODE = atoi(getenv("GMODE")); if (getenv("RR")) RR = atoi(getenv("RR")); if (getenv("MARG")) MARG = atoi(getenv("MARG")); if (getenv("TIGHT")) TIGHT = atoi(getenv("TIGHT")); if (getenv("BITS")) BITS = atoi(getenv("BITS")); for (int t = 0; t < NK; t++) bias[t] = 1; if (getenv("BIAS")) { istringstream i(getenv("BIAS")); for (int t = 0; t < NK; t++) i >> bias[t]; } if (getenv("TLIM")) tlim = atof(getenv("TLIM")); if (getenv("ROOT")) { char c; istringstream i(getenv("ROOT")); i >> rootLo >> c >> rootHi; } if (getenv("SAMPLE")) { istringstream i(getenv("SAMPLE")); i >> pick[0] >> pick[1] >> pick[2]; }
  makeLeast(); int kinds = 0; { istringstream s(v[3]); string a; while (s >> a) { const size_t x = a.find('x'); if (kinds >= NK || x == string::npos) return 2; sz[kinds] = atoi(a.substr(0, x).c_str()); cnt0[kinds] = atoi(a.substr(x + 1).c_str()); for (int t = 0; t < kinds; t++) if (sz[t] == sz[kinds]) return 2; kinds++; } }
#ifdef KINDS
  if (kinds != KINDS) { fprintf(stderr, "compiled for %d class sizes\n", KINDS); return 2; }
#else
  nk = kinds;
#endif
  int pts = 0, cls = 0, Wt = 0; for (int t = 0; t < nk; t++) { pts += sz[t] * cnt0[t]; cls += cnt0[t]; } for (int x = 1; x <= n; x++) Wt += wt[x]; if (pts != n || cls < 5 || cls > 12) { fprintf(stderr, "the shape has %d points in %d classes\n", pts, cls); return 2; }
#ifdef PLANTED
  vector<vector<array<u, 3>>> plans; { ifstream in(getenv("PLANT")); string l; while (getline(in, l)) { vector<array<u, 3>> p; istringstream i(l); string c; while (i >> c) { array<u, 3> a = {0, 0, 0}; int k = 0; for (char& x : c) if (x == ',') x = ' '; istringstream j(c); int x; while (j >> x) { k += wt[x]; x--; a[x >> 6] |= 1ull << (x & 63); } a[2] |= (u)k << 48; p.push_back(a); } plans.push_back(p); } }
#endif
  map<int, pair<string, int>> lf; { ifstream in(v[2]); int s, k; string f; while (in >> s >> f >> k) lf[s] = {f, k}; } Lev& L = lev[0]; vector<vector<array<u, 3>>> raw(nk);
  for (int t = 0; t < nk; t++) { L.n[t] = 0; if (!lf.count(sz[t])) { K[t] = KL[t] = leastCost[min(sz[t], 9)] - 1; continue; } C[t] = openCat(lf[sz[t]].first, sz[t]); K[t] = min(lf[sz[t]].second, C[t].K); KL[t] = C[t].K; if (KL[t] > K[t] && !getenv("NOBLK")) makeBlocks(C[t], sz[t]); auto& r = raw[t]; for (long long q = 0; q < C[t].nrec; q++) { const unsigned char* e = C[t].p + 16 * q; const int c = e[0] | e[1] << 8; if (c > K[t]) continue; array<u, 3> a = {0, 0, (u)c << 48}; for (int j = 0; j < sz[t]; j++) { const int x = e[2 + j] - 1; a[x >> 6] |= 1ull << (x & 63); } r.push_back(a); }
#ifdef PLANTED
    for (auto& p : plans) for (auto& a : p) if (__builtin_popcountll(a[0]) + __builtin_popcountll(a[1]) + __builtin_popcountll(a[2] & HM) == sz[t] && cst(a[2]) <= K[t]) r.push_back(a);
#endif
    sort(r.begin(), r.end(), [](const array<u, 3>& a, const array<u, 3>& b) { return a[2] != b[2] ? a[2] < b[2] : a[1] != b[1] ? a[1] < b[1] : a[0] < b[0]; }); room(L, t, r.size()); for (int i = 0; i < 3; i++) for (size_t q = 0; q < r.size(); q++) L.p[t][i][q] = r[q][i]; L.n[t] = r.size(); cum[t].assign(K[t] + 1, 0); for (auto& a : r) cum[t][cst(a[2])]++; for (int c = 1; c <= K[t]; c++) cum[t][c] += cum[t][c - 1]; vector<array<u, 3>>().swap(r); }
  printf("[%d] shape %s, weight %d; short lists:", n, v[3], Wt); for (int t = 0; t < nk; t++) printf(" %d-sets %zu to cost %d (file to %d)", sz[t], L.n[t], K[t], KL[t]); printf("\n"); fflush(stdout); rng.seed(getenv("SEED") ? atoi(getenv("SEED")) : 1);
  if (getenv("QUEUE")) { void* q = mmap(nullptr, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); if (q == MAP_FAILED) return 2; queue_ = new (q) atomic<long long>(max(0ll, rootLo)); if (getenv("DONE")) { ifstream in(getenv("DONE")); long long k; while (in >> k) if (k >= 0 && k < 10000000) { if (k >= (long long)doneBefore.size()) doneBefore.resize(k + 1, 0); doneBefore[k] = 1; } } }
  int me = 0; if (getenv("PROCS") && getenv("OUT")) { const int k = atoi(getenv("PROCS")); me = -1; for (int j = 0; j < k && me < 0; j++) if (fork() == 0) me = j; if (me < 0) { int s2, bad = 0; while (wait(&s2) > 0) bad |= s2; printf("# all %d processes ended, status %d\n", k, bad); return bad ? 1 : 0; } if (!freopen((string(getenv("OUT")) + "." + to_string(me)).c_str(), "w", stdout)) return 2; splitk = k; splitme = me; rng.seed((getenv("SEED") ? atoi(getenv("SEED")) : 1) * 1000 + me); }
  makeTab(Wt); tstart = clock(); L.r = cls; L.W = Wt; L.used = {{0, 0, 0}}; for (int t = 0; t < nk; t++) { L.cl[t] = cnt0[t]; L.lim[t] = L.end[t] = K[t] >= 100 * sz[t] ? (int)INF : K[t]; L.P[t].form = 0; }
#ifdef PLANTED
  { sym = false; long long one = 0, other = 0; Stat all = st; for (size_t c = 0; c < plans.size(); c++) { plan = plans[c]; st = Stat(); const long long k = node(0); if (k == 1) one++; else { other++; printf("partition %zu: found %lld times\n", c + 1, k); } all.loadE += st.loadE > 0; all.gen += st.gen > 0; all.rem += st.rem > 0; } printf("%zu partitions planted, found once: %lld, not so: %lld; %lld used longer lists, %lld complete lists, %lld ended point by point; cpu %.1f s\n", plans.size(), one, other, all.loadE, all.gen, all.rem, (double)(clock() - tstart) / CLOCKS_PER_SEC); return other != 0; }
#endif
  const long long cnt = node(0);
  printf("count %lld%s; nodes", cnt, aborted ? " (STOPPED at the time limit: not complete)" : pick[0] ? " in the sample" : ""); for (int d = 0; d < 20; d++) if (st.nodes[d]) printf(" %d:%lld", d, st.nodes[d]); printf("; scanned"); for (int d = 0; d < 20; d++) if (st.scan[d]) printf(" %d:%lld", d, st.scan[d]);
  printf("; sets tried %lld; last-class tests %lld; cut by weight %lld, nothing to try %lld; longer lists loaded %lld times (%.1f s); complete lists %lld times (%lld sets, %.1f s); points one by one %lld times (%lld steps, %.1f s); cpu %.1f s\n", st.tries, st.tests, st.weight, st.none, st.loadE, st.eSec, st.gen, st.genSets, st.genSec, st.rem, st.remSteps, st.remSec, (double)(clock() - tstart) / CLOCKS_PER_SEC);
  if (pick[0]) { printf("ESTIMATE %.4g CPU-hours (mirror images not taken off)\n", estOut / 3600); for (auto& a : trace) printf("T %.0f %.0f | %.0f %.0f | %.0f %.0f | %.4f s, %.0f children\n", a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]); } fflush(stdout); return 0; }
