#ifdef FINDRUN
#error "pair_famw_s.h is the header of the build without FINDRUN; the FINDRUN build uses pair_famw_g.h"
#endif
// pair_fam.h -- family form of the cost rule of leaf_cost.h (pack_v3 --cost K --fam). Included by pack_v3.cpp.
// A packing node with two full sets still to choose has uncovered set R and a candidate list. Its leaves are R \ (c u d)
// for disjoint candidates c < d (list order, span rules unchanged). A short class of such a leaf avoids everything already
// packed, so the catalogue is filtered once per node (list A: sets inside R), once per c (list C: disjoint from c), and a leaf scans
// only C against d. A and C are extended in cost order when a cap asks for more (needA, needC), so a large K is cheap.
// The filters keep the (cost, mask) order and drop only sets that are not inside the leaf, so the search is the one of CostLeaf::rec and is sound for the same reason. A node whose cap exceeds K goes to the stock solver.
// nt smaller last classes of one size r < t (m classes left in all): the t-sets are chosen first, in the same order; each last
// class costs >= lastMin, so the cheapest remaining t-set costs <= (W - nt lastMin) / (m - nt). With only the last classes left,
// one is tested directly and two or more go to the stock solver.
// The 12-set weight floor (--loc) is not applied to pairs or leaves here: it only saves work.
#ifdef WSTOCK
struct FamList {       // structure of arrays, padded by 8
  vector<u64> lo, hi; vector<int> tag; int n = 0;
  void room(size_t m) { if (lo.size() < m + 16) { lo.resize(m + 16); hi.resize(m + 16); tag.resize(m + 16); } }
  // append the entries of a[from, to) disjoint from F (clear() first for a new list)
  void clear() { n = 0; }
  void add(const u64* alo, const u64* ahi, const int* at, int from, int to, u128 F) {
    if (from >= to) return; room(n + (size_t)(to - from)); int q = n; u64 fl = (u64)F, fh = (u64)(F >> 64);
#ifdef __AVX512F__
    const __m512i vl = _mm512_set1_epi64((long long)fl), vh = _mm512_set1_epi64((long long)fh);
    for (int i = from; i < to; i += 8) {
      __mmask8 lm = to - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (to - i)) - 1);
      __m512i a = _mm512_maskz_loadu_epi64(lm, alo + i), b = _mm512_maskz_loadu_epi64(lm, ahi + i);
      __m512i x = _mm512_or_si512(_mm512_and_si512(a, vl), _mm512_and_si512(b, vh)); __mmask8 k = _mm512_mask_testn_epi64_mask(lm, x, x);
      if (!k) continue;
      _mm512_storeu_si512(&lo[q], _mm512_maskz_compress_epi64(k, a)); _mm512_storeu_si512(&hi[q], _mm512_maskz_compress_epi64(k, b));
      for (unsigned z = k; z; z &= z - 1) tag[q++] = at[i + __builtin_ctz(z)];
    }
#else
    for (int i = from; i < to; i++) if (!((alo[i] & fl) | (ahi[i] & fh))) { lo[q] = alo[i]; hi[q] = ahi[i]; tag[q++] = at[i]; }
#endif
    n = q;
  }
};
#else
struct FamList {       // structure of arrays (one array per word), padded by 8
  WordVecs wd; vector<int> tag; int n = 0;
  void room(size_t m) { if (wd.size() < m + 16) { wd.resize(m + 16); tag.resize(m + 16); } }
  void clear() { n = 0; }
  // append the entries of a[from, to) disjoint from F
  void add(const WordPtr& a, const int* at, int from, int to, const u128& F) {
    if (from >= to) return; room(n + (size_t)(to - from)); int q = n;
#ifdef __AVX512F__
    __m512i vf[NW], va[NW]; for (int j = 0; j < NW; j++) vf[j] = _mm512_set1_epi64((long long)F.w[j]);
    for (int i = from; i < to; i += 8) {
      __mmask8 lm = to - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (to - i)) - 1);
      __m512i x = _mm512_setzero_si512(); for (int j = 0; j < NW; j++) { va[j] = _mm512_maskz_loadu_epi64(lm, a.p[j] + i); x = _mm512_or_si512(x, _mm512_and_si512(va[j], vf[j])); }
      __mmask8 k = _mm512_mask_testn_epi64_mask(lm, x, x);
      if (!k) continue;
      for (int j = 0; j < NW; j++) _mm512_storeu_si512(&wd.v[j][q], _mm512_maskz_compress_epi64(k, va[j]));
      for (unsigned z = k; z; z &= z - 1) tag[q++] = at[i + __builtin_ctz(z)];
    }
#else
    for (int i = from; i < to; i++) { u64 h = 0; for (int j = 0; j < NW; j++) h |= a.p[j][i] & F.w[j]; if (!h) { for (int j = 0; j < NW; j++) wd.v[j][q] = a.p[j][i]; tag[q++] = at[i]; } }
#endif
    n = q;
  }
};
#endif
#include <x86intrin.h>
static std::atomic<long long> hsT[8], hsN[8], hsY[8];   // 0 last nt classes, 1 handed over
static CostCat costCat2;           // sets of the smaller size r (cost <= K2), for the two-size rule; K = -1 when not built
#ifdef FINDRUN
// Rule for any mix of class sizes (genOn in pack_v3.cpp). catG[i]: the sets of size gT[i] (gT descending) of cost <= catG[i].K, complete up to that cost
// (K = -1: no list); gMin[i] <= the cost of any Sidon set of that size.
static CostCat catG[8]; static int gQ = 0, gT[8], gC[8], gMin[8];
#endif /* FINDRUN */
static int layerOn = 0, soft12 = 1 << 28;    // --layer 1; soft12: limit for the t-set cap above which the r-sets are used too
// A list of candidate sets in cost order, filled on demand from a parent list: the entries of the parent from position "from" on
// that are disjoint from F. need(cap) makes it complete up to cost cap.
struct LazyList {
  FamList L; LazyList* par = nullptr; const CostCat* cat = nullptr; int pos = 0, cap = -1; u128 F = 0; static constexpr int PIECE = 1 << 20; long long* st = nullptr;   // BIG2, BIG3
  void reset(LazyList* p, int from, int cap0, u128 F_) { par = p; cat = nullptr; pos = from; cap = cap0; F = F_; L.clear(); }
  void root(const CostCat* c, u128 F_) { par = nullptr; cat = c; pos = 0; cap = -1; F = F_; L.clear(); }
  int upto(int c) const { return (int)(std::upper_bound(L.tag.begin(), L.tag.begin() + L.n, c) - L.tag.begin()); }
  void need(int c) {
    if (c <= cap) return;
    // BIG2: the scan is fed to add() in pieces, so the room grows with the entries kept and not with the entries scanned (same entries, same order)
    // BIG3: st (if set) counts the fills and the entries scanned
    if (cat) { const int e = c < 0 ? 0 : cat->endOf[min(c, cat->K)]; if (st && e > pos) { st[0]++; st[1] += e - pos; } while (pos < e) { const int to = e - pos > PIECE ? pos + PIECE : e; L.add(WV_PP(cat->), cat->cost.data(), pos, to, F); pos = to; } }
    else { par->need(c); const int e = par->upto(c); if (st && e > pos) { st[0]++; st[1] += e - pos; } while (pos < e) { const int to = e - pos > PIECE ? pos + PIECE : e; L.add(WV_PP(par->L.), par->L.tag.data(), pos, to, F); pos = to; } }
    cap = c; }
  u128 at(int i) const { return WV_GET(L, i); }
};
// PACKROW: the packed leaf kernel is built in only where the processor has what it uses; every other build is big5c with rec2 alone
#if !defined(WSTOCK) && !defined(FINDRUN) && defined(__AVX512F__) && defined(__AVX512DQ__) && defined(__AVX512BW__) && defined(__AVX512VL__) && defined(__BMI2__)
static_assert(NW == 3, "packrow.h is written for sets of three words");
#define PACKROW 1
#include "packrow.h"
#endif
static int leafKernel = 1;   // --leafkernel: 0 lists (rec2), 1 packed (where a row fits, else rec2), 2 check (both, every leaf compared; build with -DPACKCHECK)
#if defined(PACKCHECK) && !defined(PACKROW)
#undef PACKCHECK   // BIG5D-R: the compare build needs the packed kernel
#endif
// BIG5D-R, TEST SWITCH, off by default: PACKANY=1 in the environment lets the packed kernel take 2 to 8 classes of any one size (a row must still fit).
// Production runs do not set it: there the packed kernel runs only with 8 classes of 13 points.
static int packAny = getenv("PACKANY") ? atoi(getenv("PACKANY")) : 0;
struct FamKernel {
  // Two-size rule. Node: U = union of nt12 = a classes of size t (each at or after list position 0 of la, cost >= lbA) and b classes of size r
  // (each in lb, cost >= lbB); W = cost of U. If every t-class cost > x and every r-class cost > y with a(x + 1) + b(y + 1) > W, the costs would
  // sum to more than W. So either the first t-class in list order costs <= x (branch A), or no t-class does and the first r-class costs <= y (branch B).
  // y = lbB - 1 (no branch B) gives x = (W - b lbB) / a, the one-size rule. If that x exceeds the t-list limit, x is set to the limit.
  LazyList la[12], lb[12], ra, rb; u128 raR = 0; bool raOn = false; long long scan2 = 0, tail = 0, nB = 0;
#ifdef FINDRUN
  // Live floor for the r-classes (LIVEB=0 switches it off). lb[k] lists, in cost order, every r-set of cost <= K2 that a remaining r-class of this node may be:
  // it lies inside U and comes after the r-sets already used. So each remaining r-class costs at least the first entry, or K2 + 1 if there is none.
  // Only costs up to lim = (W - a lbA) / b matter: if no r-set costs <= lim (and lim <= K2), the classes would sum to more than W. Returns false in that case.
  // U only shrinks and the position only moves on, so the raised floor also holds below this node.
  bool floorB(int k, u128 U, int W, int a, int b, int lbA, int& lbB) {
    if (!liveB || costCat2.K < 0) return true;
    const int KB = costCat2.K, lim = (W - a * lbA) / b, top = min(lim, KB);
    // Levels k <= liveD keep their own list. Deeper levels scan the list of level fb[k] (a superset of lb[k]: larger U, earlier position, costs below lbB skipped),
    // starting where the parent's first entry was: entries before that are not inside the parent's U.
    int q = 0; if (k <= liveD || k == 0) fb[k] = k; else { fb[k] = fb[k - 1]; q = fp[k - 1]; }
    LazyList& Q = lb[fb[k]]; if (q < Q.L.n && Q.L.tag[q] < lbB) q = max(q, Q.upto(lbB - 1));
    const u128 F = ~U;
    for (int c = max(lbB, Q.cap);; c = min(c + 8, top)) {
      if (c > top) c = top;
      Q.need(c); q = firstIn(Q.L, q, F, lbB);
      if (q < Q.L.n) { fp[k] = q; lbB = max(lbB, Q.L.tag[q]); return lbB <= lim; }
      if (c >= top) break; }
    fp[k] = q; if (lim <= KB) { nFl++; return false; }
    lbB = max(lbB, KB + 1); return true;
  }
  int liveV = getenv("LIVEV") ? atoi(getenv("LIVEV")) : 1; int fb[12] = {0}, fp[12] = {0}, liveD = getenv("LIVED") ? atoi(getenv("LIVED")) : 2;
  // first index >= q whose set avoids F and costs >= lo (L.n if none)
  static int firstIn(const FamList& L, int q, u128 F, int lo) {
#ifdef WSTOCK
    const u64 fl = (u64)F, fh = (u64)(F >> 64); const int n = L.n;
#ifdef __AVX512F__
    const __m512i vl = _mm512_set1_epi64((long long)fl), vh = _mm512_set1_epi64((long long)fh);
    for (; q < n; q += 8) { __mmask8 lm = n - q >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (n - q)) - 1);
      __m512i x = _mm512_or_si512(_mm512_and_si512(_mm512_loadu_si512(&L.lo[q]), vl), _mm512_and_si512(_mm512_loadu_si512(&L.hi[q]), vh));
      for (unsigned z = _mm512_mask_testn_epi64_mask(lm, x, x); z; z &= z - 1) { int j = q + __builtin_ctz(z); if (L.tag[j] >= lo) return j; } }
    return n;
#else
    for (; q < n; q++) if (!((L.lo[q] & fl) | (L.hi[q] & fh)) && L.tag[q] >= lo) return q;
    return n;
#endif
  #else
    const int n = L.n; const WFilt wf(F); const WordPtr wp = L.wd.ptr();
#ifdef __AVX512F__
    for (; q < n; q += 8) { __mmask8 lm = n - q >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (n - q)) - 1);
      for (unsigned z = wf.hit(wp, q, lm); z; z &= z - 1) { int j = q + __builtin_ctz(z); if (L.tag[j] >= lo) return j; } }
    return n;
#else
    for (; q < n; q++) if (wf.hit1(wp, q) && L.tag[q] >= lo) return q;
    return n;
#endif
#endif
  }
  // test mode: only the sets in force may be chosen, so a planted split is found at once unless a cut fires on its path
  const vector<u128>* force = nullptr; bool forced(u128 z) const { for (u128 s : *force) if (s == z) return true; return false; }
#ifdef SOLREC
  // r12 instrumentation: every last-class test is recorded as (size, cost, repeated differences); COUNTALL=1: a split is counted and the search goes on.
  // Ties: if the last class costs the same as the class chosen before it (same size), the split is met twice, so it counts one half (wt 1, else 2).
  bool cntAll = getenv("COUNTALL") != nullptr; std::map<unsigned, long long> tH; long long nTerm = 0, solW = 0; u128 pz[16]; u128 leafU = 0; std::vector<std::array<u128, 14>> sols; std::vector<int> solK;
  static int kappa(u128 S) { int e[16], m = 0; for (u128 y = S; y; y &= y - 1) e[m++] = ctz128(y); bool seen[KSEEN] = {false}; int rp = 0; for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { const int dd = e[j] - e[i]; if (seen[dd]) rp++; else seen[dd] = true; } return rp; }
  bool term(int k, u128 U, int size, int prev) {
    if (pc(U) != size) return false;
    const int cst = costCat.costOf(U), kp = kappa(U); nTerm++; tH[((unsigned)size << 20) | ((unsigned)min(cst, 4095) << 8) | (unsigned)min(kp, 255)]++;
    if (kp) return false;
    solW += (cst == prev) ? 1 : 2; if (sols.size() < 200000) { std::array<u128, 14> s{}; s[0] = leafU; for (int i = 0; i < k && i < 12; i++) s[1 + i] = pz[i]; s[13] = U; sols.push_back(s); solK.push_back(k); }
    return !cntAll; }
#endif /* SOLREC */
  long long nFl = 0, nRec = 0; bool liveB = !(getenv("LIVEB") && atoi(getenv("LIVEB")) == 0);
#endif /* FINDRUN */
  bool rec2(int k, u128 U, int W, int a, int b, int lbA, int lbB) {
#ifdef FINDRUN
    nRec++;
#endif /* FINDRUN */
    const int KA = min(costCat.K, soft12), KB = costCat2.K, t = costCat.t;
#ifndef SOLREC
    if (a + b == 1) return pc(U) == (a ? t : tl) && isSidon(U);
#else /* SOLREC */
    if (a + b == 1) return term(k, U, a ? t : tl, a ? lbA : -1);
#endif /* SOLREC */
    if (a == 0) { tail++; u64 t0 = __rdtsc(); return timed(0, t0, stock->runEqual(U, tl, b)); }
    if (a * lbA + b * lbB > W) return false;
#ifdef FINDRUN
    if (b && liveB) {   // under the parent's floor: no t-set in reach and no branch B means no split, so the search for the floor is not needed
      if (liveV & 1) { const int x0 = (W - b * lbB) / a; if (x0 <= KA) { la[k].need(x0); if (!la[k].upto(x0)) return false; } }
      if (!((liveV & 2) && a + b == 2) && !floorB(k, U, W, a, b, lbA, lbB)) return false; else if ((liveV & 2) && a + b == 2) { fb[k] = k; fp[k] = 0; } }
#endif /* FINDRUN */
    int x = (W - b * lbB) / a, y = lbB - 1;
    if (x > KA) {
#ifndef FINDRUN
      if (!b) { if (a * (KA + 1) > W) { } else if (x > costCat.K) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a), t0, stock->runEqual(U, t, a)); } }
      else { y = (W - a * (KA + 1)) / b; x = KA; if (y > KB) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a + b), t0, stock->runMix(U, t, a, tl, b)); } } }
#else /* FINDRUN */
      if (!b) { if (a * (KA + 1) > W) { } else if (x > costCat.K) { handed++; if (force) return true; u64 t0 = __rdtsc(); return timed(min(7, 1 + a), t0, stock->runEqual(U, t, a)); } }
      else { y = (W - a * (KA + 1)) / b; x = KA; if (y > KB) { handed++; if (force) return true; u64 t0 = __rdtsc(); return timed(min(7, 1 + a + b), t0, stock->runMix(U, t, a, tl, b)); } } }
#endif /* FINDRUN */
    const u128 F = ~U;
    if (x >= lbA) { la[k].need(x); const int e = la[k].upto(x); scan2 += e; 
#ifndef FINDRUN
      for (int i = 0; i < e; i++) { const u128 z = la[k].at(i); const int c = la[k].L.tag[i]; if (a * c + b * lbB > W) break; hits++;
#ifdef PACKCHECK
        hlOld[k]++;
#endif
        const u128 V = U & ~z;
#ifdef PACKCHECK
        fpOld[k] += PackRow::fpMix(V);   // BIG5D-R
#endif
#else /* FINDRUN */
#ifndef SOLREC
      for (int i = 0; i < e; i++) { const u128 z = la[k].at(i); const int c = la[k].L.tag[i]; if (a * c + b * lbB > W) break; if (k < 2) { const int g = k ? subGo() : topGo(); if (g == 2) return false; if (g) continue; } if (force && !forced(z)) continue; hits++; const u128 V = U & ~z;
#else /* SOLREC */
      for (int i = 0; i < e; i++) { const u128 z = la[k].at(i); const int c = la[k].L.tag[i]; if (a * c + b * lbB > W) break; if (k < 2) { const int g = k ? subGo() : topGo(); if (g == 2) return false; if (g) continue; } if (force && !forced(z)) continue; hits++; pz[k] = z; const u128 V = U & ~z;
#endif /* SOLREC */
#endif /* FINDRUN */
        if (a + b > 2 && a > 1) la[k + 1].reset(&la[k], i + 1, c - 1, ~V); if (a + b > 2 && b && a > 1) lb[k + 1].reset(&lb[k], 0, -1, ~V);
        if (rec2(k + 1, V, W - c, a - 1, b, c, lbB)) return true; } }
    if (b && y >= lbB) { nB++; lb[k].need(y); const int e = lb[k].upto(y); scan2 += e; const int lA = max(lbA, x + 1); la[k].need(x); const int from = la[k].upto(x);
#ifndef FINDRUN
      for (int i = 0; i < e; i++) { const u128 z = lb[k].at(i); const int c = lb[k].L.tag[i]; if (a * lA + b * c > W) break; hits++; const u128 V = U & ~z;
#else /* FINDRUN */
#ifndef SOLREC
      for (int i = 0; i < e; i++) { const u128 z = lb[k].at(i); const int c = lb[k].L.tag[i]; if (a * lA + b * c > W) break; if (k < 2) { const int g = k ? subGo() : topGo(); if (g == 2) return false; if (g) continue; } if (force && !forced(z)) continue; hits++; const u128 V = U & ~z;
#else /* SOLREC */
      for (int i = 0; i < e; i++) { const u128 z = lb[k].at(i); const int c = lb[k].L.tag[i]; if (a * lA + b * c > W) break; if (k < 2) { const int g = k ? subGo() : topGo(); if (g == 2) return false; if (g) continue; } if (force && !forced(z)) continue; hits++; pz[k] = z; const u128 V = U & ~z;
#endif /* SOLREC */
#endif /* FINDRUN */
        la[k + 1].reset(&la[k], from, x, ~V); lb[k + 1].reset(&lb[k], i + 1, c - 1, ~V);
        if (rec2(k + 1, V, W - c, a, b - 1, lA, c)) return true; } }
    (void)F; return false;
  }
#ifdef FINDRUN
  // Node: U = union of c[i] classes of size gT[i], each after the sets already used of that size and of cost >= lb[i]; W = cost of U.
  // Limits y[i] >= lb[i] - 1 with sum c[i] (y[i] + 1) > W: if every class of size gT[i] cost > y[i] for all i, the costs would sum to more than W.
  // So for some i the first class of size gT[i] in list order costs <= y[i]; branch i takes the least such i, so sizes j < i then cost > y[j].
  // Every y[i] >= lb[i] must lie within its list (y[i] <= K). If no such limits exist the node goes to the stock solver.
  // Work spans (SPANS and UNITS in pack_v3.cpp). A position in a leaf is (p, q): first-level child number p, second-level child number q below it; children are numbered
  // in the order visited, which depends on the leaf alone. Only positions from (loP, loQ) up to, not including, (hiP, hiQ) are searched. With a time limit the
  // search stops before the next position once the limit is passed: then stopped is set and the search is complete up to (atP, atQ).
  static constexpr long long END = 1LL << 60; long long loP = 0, loQ = 0, hiP = END, hiQ = 0, atP = 0, atQ = 0, ch1 = 0, ch2 = 0; u64 tEnd = ~0ULL; bool stopped = false; long long posP = 0, posQ = 0;
  void span(long long a, long long b, long long c, long long e) { loP = a; loQ = b; hiP = c; hiQ = e; posP = posQ = 0; stopped = false; }
  bool late(long long a, long long b) { if (__rdtsc() < tEnd) return false; stopped = true; atP = a; atQ = b; return true; }
  // 0: search this child, 1: skip it, 2: stop here
  int topGo() { if (stopped) return 2; const long long t = posP; if (t > hiP || (t == hiP && hiQ == 0)) return 2; posP++; if (t < loP) return 1; if (t != loP && late(t, 0)) return 2; posQ = 0; ch1++; return 0; }
  int subGo() { const long long t = posP - 1, q = posQ; if (t == hiP && q >= hiQ) return 2; posQ++; if (t == loP && q < loQ) return 1; if (!(t == loP && q == loQ) && late(t, q)) return 2; ch2++; return 0; }
  LazyList gl[12][8], gRow[8], gNode[8]; bool gen = false;
  bool stockG(const u128 U, const int* c) { for (int i = 0; i < 16; i++) stock->cnt[i] = 0; stock->nleft = 0; for (int i = 0; i < gQ; i++) { stock->cnt[gT[i]] += c[i]; stock->nleft += c[i]; } return stock->runCnt(U); }
  bool recG(int k, u128 U, int W, const int* c, const int* lb, int left) {
    nRec++;
#ifndef SOLREC
    if (left == 1) { for (int i = 0; i < gQ; i++) if (c[i]) return pc(U) == gT[i] && isSidon(U); return false; }
#else /* SOLREC */
    if (left == 1) { for (int i = 0; i < gQ; i++) if (c[i]) return term(k, U, gT[i], -1); return false; }
#endif /* SOLREC */
    int S = 0; for (int i = 0; i < gQ; i++) S += c[i] * lb[i]; if (S > W) return false;
    int y[8], last = -1; bool done = false; for (int i = 0; i < gQ; i++) y[i] = lb[i] - 1;
    for (int i = 0; i < gQ && !done; i++) { const int K = catG[i].K; if (!c[i] || K < lb[i]) continue; const int rest = S - c[i] * lb[i], q = (W - rest) / c[i]; last = i; if (q <= K) { y[i] = q; done = true; } else { y[i] = K; S = rest + c[i] * (K + 1); } }
    if (!done) { handed++; if (force) return true; u64 t0 = __rdtsc(); bool any = false; for (int i = 0; i < gQ; i++) any |= c[i] && gT[i] == gT[0]; return timed(any ? min(7, left + 1) : 0, t0, stockG(U, c)); }
    int c2[8], l2[8]; for (int i = 0; i < gQ; i++) { c2[i] = c[i]; l2[i] = lb[i]; }
    for (int i = 0; i <= last; i++) {
      if (!c[i] || y[i] < lb[i]) continue;
      LazyList& Q = gl[k][i]; Q.need(y[i]); const int e = Q.upto(y[i]); scan2 += e; c2[i] = c[i] - 1;
      int R = 0; for (int j = 0; j < gQ; j++) if (j != i) R += c[j] * l2[j];
      for (int q = 0; q < e; q++) { const u128 z = Q.at(q); const int v = Q.L.tag[q]; if (R + c[i] * v > W) break; if (k < 2) { const int g = k ? subGo() : topGo(); if (g == 2) return false; if (g) continue; } if (force && !forced(z)) continue; hits++; const u128 V = U & ~z; l2[i] = v;
        if (left > 2) for (int j = 0; j < gQ; j++) if (c2[j] && catG[j].K >= 0) { if (j == i) gl[k + 1][j].reset(&Q, q + 1, v - 1, ~V); else gl[k + 1][j].reset(&gl[k][j], j < i ? gl[k][j].upto(y[j]) : 0, j < i ? y[j] : -1, ~V); }
        if (recG(k + 1, V, W - v, c2, l2, left - 1)) return true; }
      c2[i] = c[i]; l2[i] = max(lb[i], y[i] + 1); }
    return false;
  }
#endif /* FINDRUN */
#if !defined(WSTOCK) && defined(FINDRUN)
#include "linemode_fk.h"
#endif
  // lists of the node (sets inside R) and of the row (disjoint from c); leaf lists start in la[0], lb[0]
  // mir (only for a family over all of [n], list order = index order): mir[i] = index of the mirror image of set i. Of a pair i < j and its mirror pair
  // the one with the smaller first index is kept (both if equal), so one of each solution and its mirror image is always searched.
  const int* mir = nullptr; long long mirSkip = 0;
  LazyList rowA, rowB;
  long long rowsPk = 0, leavesPk = 0, rowsOld = 0, leavesOld = 0;   // rows and leaves run by the packed kernel / by rec2
  long long rowsUnfit = 0;   // BIG5D-R: rows of rowsOld that the packed kernel would have taken but that did not fit its form (points or list limit)
#ifdef PACKROW
  PackRow pk; bool pkRow = false; long long pkBad = 0;
#ifdef PACKCHECK
  long long hlOld[12] = {0};   // classes chosen by rec2, by level
  unsigned long long fpOld[12] = {0}; long long pkWhy[5] = {0};   // BIG5D-R: the mixes of the free points by level; leaves that differ, by reason
#endif
  // the leaf U = R \ (c u d) of the present row by the packed lists; with --leafkernel check also by rec2, compared level by level
  bool leafPack(const u128& U, const u128& dd, int W, int m) {
    const long long hn = pk.handed; long long n0[9]; for (int k = 1; k < 9; k++) n0[k] = pk.hl[k];
#ifdef PACKCHECK
    if (leafKernel == 2) {   // BIG5D-R: level k of rec2 (0 = the first class) is hl[9 - m + k] of the packed kernel; the mixes of the free points are compared too
      const long long ho = handed; long long o0[12]; unsigned long long f0[12], g0[9]; for (int k = 0; k < 12; k++) { o0[k] = hlOld[k]; f0[k] = fpOld[k]; } for (int k = 0; k < 9; k++) g0[k] = pk.fp[k];
      const bool r1 = leaf2(U, W, m); const bool r2 = pk.leaf(dd, W, m); int why = r1 == r2 ? 0 : 1;   // 1 answers, 2 hand-overs, 3 counts by level, 4 free points of the nodes
      if (!r1 && !why) { if (handed - ho != pk.handed - hn) why = 2;
        for (int k = 0; k < m && why != 3; k++) { if (hlOld[k] - o0[k] != pk.hl[9 - m + k] - n0[9 - m + k]) why = 3; else if (!why && fpOld[k] - f0[k] != pk.fp[9 - m + k] - g0[9 - m + k]) why = 4; } }
      if (why) { pkWhy[why]++; if (pkBad++ < 20) { char b[1200]; int q = snprintf(b, sizeof b, "KERNELS DIFFER (%s): cap %d answer %d %d handed %lld %lld by level", why == 1 ? "answers" : why == 2 ? "hand-overs" : why == 3 ? "counts by level" : "free points of the nodes", W / m, (int)r1, (int)r2, handed - ho, pk.handed - hn);
          for (int k = 0; k < m && q < 1100; k++) q += snprintf(b + q, sizeof b - q, " %lld:%lld%s", hlOld[k] - o0[k], pk.hl[9 - m + k] - n0[9 - m + k], fpOld[k] - f0[k] != pk.fp[9 - m + k] - g0[9 - m + k] ? "*" : ""); printf("%s\n", b); fflush(stdout); } }
      return r1 || r2; }
#endif
    const bool r = pk.leaf(dd, W, m); for (int k = 1; k < 9; k++) hits += pk.hl[k] - n0[k]; handed += pk.handed - hn; return r; }
#endif
  // BIG3: lists kept above the kernel node. s[0..p) = the full sets chosen at this node, in the solver's order (its stack). For every prefix length L with
  // chFrom <= L < p and every catalogue of the node (slot 0: the main size; slot 1: the smaller size of the two-size rule; any-mix rule: one slot per size)
  // ch[L][slot] lists the catalogue's sets that avoid s[0] u .. u s[L-1], in catalogue order, lazily in the cost asked: the list for L = chFrom is filled
  // from the catalogue, every other from the list for L - 1. chU[L] is the union the lists of level L were built for; levels chFrom .. chTop-1 are valid.
  // A level is kept only if all levels above it are kept, because a list remembers how far it has read its parent. chPar = level whose lists are the
  // parents of the node lists at the next node2() (-1: the catalogue). lv[z][level] = {fills, entries scanned}: z = 0 main size, 1 smaller sizes;
  // level L = prefix length, LVN = the node list, LVR = the row list.
  static const int CHS = 8, CHL = 10, LVN = 10, LVR = 11;
  LazyList ch[CHL][CHS]; u128 chU[CHL]; const CostCat* chC[CHS] = {nullptr}; int chTop = 0, chPar = -1; long long chMiss = 0, lv[2][12][2] = {};
  int chFrom = getenv("CHAIN") ? atoi(getenv("CHAIN")) : (getenv("CHAIN1") && atoi(getenv("CHAIN1"))) ? 1 : 2;
  void chainSet(const u128* s, int p, const u128& R, const u128& all) {
    chPar = -1; if (!layerOn || chFrom < 1 || p - 1 < chFrom || p - 1 >= CHL) return;
    u128 U = 0; for (int j = 0; j < p; j++) U |= s[j]; if ((all & ~U) != R) { chMiss++; return; }   // the stack is not this node's prefix: fill from the catalogue
    const CostCat* cc[CHS] = {nullptr};
    { cc[0] = &costCat; if (tl && costCat2.K >= 0) cc[1] = &costCat2; }
    bool same = true; for (int i = 0; i < CHS; i++) if (cc[i] != chC[i]) same = false; if (!same) { chTop = 0; for (int i = 0; i < CHS; i++) chC[i] = cc[i]; same = true; }
    U = 0; for (int j = 0; j + 1 < chFrom; j++) U |= s[j];
    for (int L = chFrom; L <= p - 1; L++) {
      U |= s[L - 1]; if (same && L < chTop && chU[L] == U) continue;
      same = false; chU[L] = U;
      for (int i = 0; i < CHS; i++) if (cc[i]) { LazyList& Q = ch[L][i]; if (L == chFrom) Q.root(cc[i], U); else Q.reset(&ch[L - 1][i], 0, -1, U); Q.st = lv[i ? 1 : 0][L]; } }
    chTop = p; chPar = p - 1; }
#ifndef FINDRUN
  void node2(u128 R) { const int cp = chPar; chPar = -1;   // BIG3: the node lists are children of the chain's last level, if there is one
    ra.st = lv[0][LVN]; rb.st = lv[1][LVN]; if (cp >= 0) ra.reset(&ch[cp][0], 0, -1, ~R); else ra.root(&costCat, ~R);
    if (tl && costCat2.K >= 0) { if (cp >= 0) rb.reset(&ch[cp][1], 0, -1, ~R); else rb.root(&costCat2, ~R); } else rb.root(&costCat2, ~(u128)0); }
  void row2(u128 c) { rowA.st = lv[0][LVR]; rowB.st = lv[1][LVR]; rowA.reset(&ra, 0, -1, c); rowB.reset(&rb, 0, -1, c); }
  bool leaf2(u128 U, int W, int m) { la[0].reset(&rowA, 0, -1, ~U); lb[0].reset(&rowB, 0, -1, ~U); const int b = tl ? nt : 0; return rec2(0, U, W, m - b, b, costCat.cost.empty() ? costCat.K + 1 : costCat.cost[0], tl ? wl : 0); }
#else /* FINDRUN */
  void node2(u128 R) { if (gen) { for (int i = 0; i < gQ; i++) if (catG[i].K >= 0) gNode[i].root(&catG[i], ~R); return; } ra.root(&costCat, ~R); if (tl && costCat2.K >= 0) rb.root(&costCat2, ~R); else rb.root(&costCat2, ~(u128)0); }
  void row2(u128 c) { if (gen) { for (int i = 0; i < gQ; i++) if (catG[i].K >= 0) gRow[i].reset(&gNode[i], 0, -1, c); return; } rowA.reset(&ra, 0, -1, c); rowB.reset(&rb, 0, -1, c); }
#ifndef SOLREC
  bool leaf2(u128 U, int W, int m) { if (gen) { for (int i = 0; i < gQ; i++) if (catG[i].K >= 0) gl[0][i].reset(&gRow[i], 0, -1, ~U); return recG(0, U, W, gC, gMin, m); } la[0].reset(&rowA, 0, -1, ~U); lb[0].reset(&rowB, 0, -1, ~U); const int b = tl ? nt : 0; return rec2(0, U, W, m - b, b, costCat.cost.empty() ? costCat.K + 1 : costCat.cost[0], tl ? wl : 0); }
#else /* SOLREC */
  bool leaf2(u128 U, int W, int m) { leafU = U; if (gen) { for (int i = 0; i < gQ; i++) if (catG[i].K >= 0) gl[0][i].reset(&gRow[i], 0, -1, ~U); return recG(0, U, W, gC, gMin, m); } la[0].reset(&rowA, 0, -1, ~U); lb[0].reset(&rowB, 0, -1, ~U); const int b = tl ? nt : 0; return rec2(0, U, W, m - b, b, costCat.cost.empty() ? costCat.K + 1 : costCat.cost[0], tl ? wl : 0); }
#endif /* SOLREC */
#endif /* FINDRUN */
  bool timed(int k, u64 t0, bool r) { hsT[k] += (long long)(__rdtsc() - t0); hsN[k]++; hsY[k] += r; return r; }
  FamList A, C, D, P; vector<int> endA, endC; int cmin = 0, capA = 0, capC = 0; u128 outA = 0, cC = 0;
  long long nodes = 0, pairs = 0, scanned = 0, hits = 0, handed = 0; LeafSolver* stock = nullptr; std::atomic<int>* rowNext = nullptr;   // rows shared between threads (test mode FAMROOT)
  int tl = 0, wl = 0, nt = 0;   // tl: size of the nt smaller last classes (0: none), wl <= the cost of one
  int rowR = 0, rowN = 1;   // only rows i = rowR mod rowN (--famrow)
  long long rowTask = -1;   // BIG5: the task this node belongs to (--rowlist)
  long long rowsKept = 0, rowsCut = 0;   // BIG5: rows run / skipped by --hotrows or --coldrows
  long long leavesKept = 0, leavesCut = 0;   // BIG5B: leaves run / skipped by --hotleaves or --coldleaves
  // endX[v - cmin] = number of entries of cost <= v, valid for cmin - 1 <= v <= capX (index 0: none); extension keeps the order
  static void ends(const FamList& L, vector<int>& e, int cmin, int from, int to) { int q = e[from - cmin]; for (int v = from; v < to; v++) { while (q < L.n && L.tag[q] <= v + 1) q++; e[v + 1 - cmin] = q; } }
  void needA(int cap) { const CostCat& K = costCat; for (int p = K.endOf[capA], e = K.endOf[cap]; p < e;) { const int to = e - p > LazyList::PIECE ? p + LazyList::PIECE : e; A.add(WV_PP(K.), K.cost.data(), p, to, outA); p = to; }   // BIG2: in pieces
    ends(A, endA, cmin, capA, cap); capA = cap; }
  void needC(int cap) { if (cap > capA) needA(min(costCat.K, cap + 4)); C.add(WV_PP(A.), A.tag.data(), endA[capC - cmin], endA[cap - cmin], cC); ends(C, endC, cmin, capC, cap); capC = cap; }
  // does R (union of m classes, cost W) split? classes from C[from..) in list order
  bool rec(u128 R, int W, int m, int from) {
    const CostCat& K = costCat; if (m == 1) return pc(R) == (tl ? tl : K.t) && isSidon(R); if (tl && m == nt) { u64 t0 = __rdtsc(); return timed(0, t0, stock->runEqual(R, tl, nt)); }
    int cap = tl ? (W - nt * wl) / (m - nt) : W / m; if (cap > K.K) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + m), t0, tl ? stock->runMix(R, K.t, m - nt, tl, nt) : stock->runEqual(R, K.t, m)); } if (tl && W < nt * wl) return false;
    if (cap <= cmin) return false; if (cap > capC) needC(cap); int e = endC[cap - cmin]; if (e <= from) return false; scanned += e - from;
#ifdef WSTOCK
    const u64 nl = ~(u64)R, nh = ~(u64)(R >> 64);
#ifdef __AVX512F__
    const __m512i vl = _mm512_set1_epi64((long long)nl), vh = _mm512_set1_epi64((long long)nh);
    for (int i = from; i < e; i += 8) {
      __mmask8 lm = e - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (e - i)) - 1);
      __m512i x = _mm512_or_si512(_mm512_and_si512(_mm512_loadu_si512(&C.lo[i]), vl), _mm512_and_si512(_mm512_loadu_si512(&C.hi[i]), vh));
      for (unsigned k = _mm512_mask_testn_epi64_mask(lm, x, x); k; k &= k - 1) { int j = i + __builtin_ctz(k); hits++; if (rec(R & ~(((u128)C.hi[j] << 64) | C.lo[j]), W - C.tag[j], m - 1, j + 1)) return true; }
    }
#else
    for (int i = from; i < e; i++) if (!((C.lo[i] & nl) | (C.hi[i] & nh))) { hits++; if (rec(R & ~(((u128)C.hi[i] << 64) | C.lo[i]), W - C.tag[i], m - 1, i + 1)) return true; }
#endif
#else
    const WFilt wf(~R);   // FIX (BIG3): no pointer into C is kept across the calls below: a deeper call may extend C, and its arrays then move
#ifdef __AVX512F__
    for (int i = from; i < e; i += 8) {
      __mmask8 lm = e - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (e - i)) - 1);
      for (unsigned k = wf.hit(C.wd.ptr(), i, lm); k; k &= k - 1) { int j = i + __builtin_ctz(k); hits++; if (rec(R & ~C.wd.get(j), W - C.tag[j], m - 1, j + 1)) return true; }
    }
#else
    for (int i = from; i < e; i++) if (wf.hit1(C.wd.ptr(), i)) { hits++; if (rec(R & ~C.wd.get(i), W - C.tag[i], m - 1, i + 1)) return true; }
#endif
#endif
    return false;
  }
  // one pair of the node (R, W = cost of R): is R \ (c u d) feasible?  (GPU survivors)
  // calls with the same R (and c) as the last call keep the lists; any call of node() in between ends that
  u128 lastR = 0, lastC = 0;
  bool one(u128 R, int W, int m, u128 c, u128 dd) {
    const CostCat& K = costCat; if (cmin == 0) { cmin = (K.cost.empty() ? K.K + 1 : K.cost[0]) - 1; endA.assign(K.K - cmin + 2, 0); endC = endA; }
    if (lastR != R) { A.clear(); capA = cmin; outA = ~R; lastR = R; lastC = 0; }
    if (lastC != c) { C.clear(); capC = cmin; cC = c; lastC = c; }
    return rec(R & ~c & ~dd, W - K.costOf(c) - K.costOf(dd), m, 0); }
  // P holds the node's candidates (tag = index), sp[tag] their spans (ascending). yes(c, d) is called for a feasible leaf; true = stop.
  template <class F> void node(u128 R, int m, long long left, const int* sp, F yes) {
    const CostCat& K = costCat; nodes++; int WR = K.costOf(R); const u128 out = ~R;
    if (cmin == 0) { cmin = (K.cost.empty() ? K.K + 1 : K.cost[0]) - 1; endA.assign(K.K - cmin + 2, 0); endC = endA; }
    A.clear(); capA = cmin; outA = out; lastR = 0; if (layerOn && !famLeafDump) node2(R);
    for (int i = 0; i < P.n; i++) {
      if (rowNext) { i = (*rowNext)++; if (i >= P.n) return; }
      if (rowN > 1 && i % rowN != rowR) continue;
      if (rowListOn && rowListed(rowTask, i) == rowSkipOn) continue;   // BIG5: --rowlist runs the listed rows, --rowskip the others
      int si = sp[P.tag[i]]; if (2LL * si > left) return;
      u128 c = WV_GET(P, i); int to = i + 1; { int a = i + 1, b = P.n; while (a < b) { int h = (a + b) / 2; if (si + sp[P.tag[h]] > left) b = h; else a = h + 1; } to = a; }
      D.clear(); D.add(WV_PP(P.), P.tag.data(), i + 1, to, c); if (!D.n) continue;
      if (rowCostMode) { int best = INT_MAX; for (int j = 0; j < D.n; j++) { const int v = K.costOf(WV_GET(D, j)); if (v < best) best = v; }   // BIG5 --hotrows / --coldrows
        const bool hot = (K.costOf(ALL) - WR) + K.costOf(c) + best <= rowCostS; if (hot != (rowCostMode == 1)) { rowsCut++; continue; } rowsKept++; }
      const int lcB = leafCostMode ? (K.costOf(ALL) - WR) + K.costOf(c) : 0;   // BIG5B: cost of the full sets above the node and of the row's set
      if (leafCostMode == 1) { int best = INT_MAX; for (int j = 0; j < D.n; j++) { const int v = K.costOf(WV_GET(D, j)); if (v < best) best = v; }   // BIG5B --hotleaves: a row without a hot leaf is skipped whole (the row test of --hotrows)
        if (lcB + best > leafCostS) { leavesCut += D.n; continue; } }
      C.clear(); capC = cmin; cC = c; if (layerOn && !famLeafDump) row2(c);
      int Wc = WR - K.costOf(c); u128 Rc = R & ~c; pairs += D.n;
#ifdef PACKROW
      pkRow = leafKernel && layerOn && !famLeafDump && !tl && (packAny ? m >= 2 && m <= 8 : m == 8 && K.t == 13); if (pkRow) { pk.K = K.K; pk.T = K.t; pk.stock = stock; pk.start(&rowA, Rc); pkRow = pk.ok; if (!pkRow) rowsUnfit++; }   // BIG5D-R: packAny, T, rowsUnfit   // K: with one size rec2 hands over above K.K, whatever SOFT says
      if (!famLeafDump) (pkRow ? rowsPk : rowsOld)++;
#else
      if (!famLeafDump) rowsOld++;
#endif
      for (int j = 0; j < D.n; j++) {
        if (leafCostMode) { const int lc = lcB + K.costOf(WV_GET(D, j)); if ((lc <= leafCostS) != (leafCostMode == 1)) { pairs--; leavesCut++; continue; } leavesKept++;   // BIG5B: before the mirror rule and before any leaf work: the hot and the cold run split the pairs of the plain run
          if (famLeafDump) { famDumpLine(Rc & ~WV_GET(D, j), rowTask, i, lc); continue; } }   // BIG5B: --leafskip: the leaf is counted (and written), not decided
        if (mir && min(mir[P.tag[i]], mir[D.tag[j]]) < P.tag[i]) { mirSkip++; continue; } u128 dd = WV_GET(D, j); if (leafListOn && !leafListed(Rc & ~dd)) { pairs--; leafListSkipped.fetch_add(1, memory_order_relaxed); continue; }   // BIG5: leaf filter, before any leaf work
#ifdef PACKROW
        if (pkRow) { leavesPk++; if (leafPack(Rc & ~dd, dd, Wc - K.costOf(dd), m) && yes(P.tag[i], D.tag[j])) return; continue; }
#endif
        leavesOld++;
        if ((layerOn ? leaf2(Rc & ~dd, Wc - K.costOf(dd), m) : rec(Rc & ~dd, Wc - K.costOf(dd), m, 0)) && yes(P.tag[i], D.tag[j])) return; }
    }
  }
};
