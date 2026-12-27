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
#include <x86intrin.h>
static std::atomic<long long> hsT[8], hsN[8], hsY[8];   // 0 last nt classes, 1 handed over
static CostCat costCat2;           // sets of the smaller size r (cost <= K2), for the two-size rule; K = -1 when not built
static int layerOn = 0, soft12 = 1 << 28;    // --layer 1; soft12: limit for the t-set cap above which the r-sets are used too
// A list of candidate sets in cost order, filled on demand from a parent list: the entries of the parent from position "from" on
// that are disjoint from F. need(cap) makes it complete up to cost cap.
struct LazyList {
  FamList L; LazyList* par = nullptr; const CostCat* cat = nullptr; int pos = 0, cap = -1; u128 F = 0;
  void reset(LazyList* p, int from, int cap0, u128 F_) { par = p; cat = nullptr; pos = from; cap = cap0; F = F_; L.clear(); }
  void root(const CostCat* c, u128 F_) { par = nullptr; cat = c; pos = 0; cap = -1; F = F_; L.clear(); }
  int upto(int c) const { return (int)(std::upper_bound(L.tag.begin(), L.tag.begin() + L.n, c) - L.tag.begin()); }
  void need(int c) {
    if (c <= cap) return;
    if (cat) { int e = c < 0 ? 0 : cat->endOf[min(c, cat->K)]; if (e > pos) { L.add(cat->lo.data(), cat->hi.data(), cat->cost.data(), pos, e, F); pos = e; } }
    else { par->need(c); int e = par->upto(c); if (e > pos) { L.add(par->L.lo.data(), par->L.hi.data(), par->L.tag.data(), pos, e, F); pos = e; } }
    cap = c; }
  u128 at(int i) const { return ((u128)L.hi[i] << 64) | L.lo[i]; }
};
struct FamKernel {
  // Two-size rule. Node: U = union of nt12 = a classes of size t (each at or after list position 0 of la, cost >= lbA) and b classes of size r
  // (each in lb, cost >= lbB); W = cost of U. If every t-class cost > x and every r-class cost > y with a(x + 1) + b(y + 1) > W, the costs would
  // sum to more than W. So either the first t-class in list order costs <= x (branch A), or no t-class does and the first r-class costs <= y (branch B).
  // y = lbB - 1 (no branch B) gives x = (W - b lbB) / a, the one-size rule. If that x exceeds the t-list limit, x is set to the limit.
  LazyList la[12], lb[12], ra, rb; u128 raR = 0; bool raOn = false; long long scan2 = 0, tail = 0, nB = 0;
  bool rec2(int k, u128 U, int W, int a, int b, int lbA, int lbB) {
    const int KA = min(costCat.K, soft12), KB = costCat2.K, t = costCat.t;
    if (a + b == 1) return pc(U) == (a ? t : tl) && isSidon(U);
    if (a == 0) { tail++; u64 t0 = __rdtsc(); return timed(0, t0, stock->runEqual(U, tl, b)); }
    if (a * lbA + b * lbB > W) return false;
    int x = (W - b * lbB) / a, y = lbB - 1;
    if (x > KA) {
      if (!b) { if (a * (KA + 1) > W) { } else if (x > costCat.K) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a), t0, stock->runEqual(U, t, a)); } }
      else { y = (W - a * (KA + 1)) / b; x = KA; if (y > KB) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a + b), t0, stock->runMix(U, t, a, tl, b)); } } }
    const u128 F = ~U;
    if (x >= lbA) { la[k].need(x); const int e = la[k].upto(x); scan2 += e; 
      for (int i = 0; i < e; i++) { const u128 z = la[k].at(i); const int c = la[k].L.tag[i]; if (a * c + b * lbB > W) break; hits++; const u128 V = U & ~z;
        if (a + b > 2 && a > 1) la[k + 1].reset(&la[k], i + 1, c - 1, ~V); if (a + b > 2 && b && a > 1) lb[k + 1].reset(&lb[k], 0, -1, ~V);
        if (rec2(k + 1, V, W - c, a - 1, b, c, lbB)) return true; } }
    if (b && y >= lbB) { nB++; lb[k].need(y); const int e = lb[k].upto(y); scan2 += e; const int lA = max(lbA, x + 1); la[k].need(x); const int from = la[k].upto(x);
      for (int i = 0; i < e; i++) { const u128 z = lb[k].at(i); const int c = lb[k].L.tag[i]; if (a * lA + b * c > W) break; hits++; const u128 V = U & ~z;
        la[k + 1].reset(&la[k], from, x, ~V); lb[k + 1].reset(&lb[k], i + 1, c - 1, ~V);
        if (rec2(k + 1, V, W - c, a, b - 1, lA, c)) return true; } }
    (void)F; return false;
  }
  // lists of the node (sets inside R) and of the row (disjoint from c); leaf lists start in la[0], lb[0]
  // mir (only for a family over all of [n], list order = index order): mir[i] = index of the mirror image of set i. Of a pair i < j and its mirror pair
  // the one with the smaller first index is kept (both if equal), so one of each solution and its mirror image is always searched.
  const int* mir = nullptr; long long mirSkip = 0;
  LazyList rowA, rowB;
  void node2(u128 R) { ra.root(&costCat, ~R); if (tl && costCat2.K >= 0) rb.root(&costCat2, ~R); else rb.root(&costCat2, ~(u128)0); }
  void row2(u128 c) { rowA.reset(&ra, 0, -1, c); rowB.reset(&rb, 0, -1, c); }
  bool leaf2(u128 U, int W, int m) { la[0].reset(&rowA, 0, -1, ~U); lb[0].reset(&rowB, 0, -1, ~U); const int b = tl ? nt : 0; return rec2(0, U, W, m - b, b, costCat.cost.empty() ? costCat.K + 1 : costCat.cost[0], tl ? wl : 0); }
  bool timed(int k, u64 t0, bool r) { hsT[k] += (long long)(__rdtsc() - t0); hsN[k]++; hsY[k] += r; return r; }
  FamList A, C, D, P; vector<int> endA, endC; int cmin = 0, capA = 0, capC = 0; u128 outA = 0, cC = 0;
  long long nodes = 0, pairs = 0, scanned = 0, hits = 0, handed = 0; LeafSolver* stock = nullptr; std::atomic<int>* rowNext = nullptr;   // rows shared between threads (test mode FAMROOT)
  int tl = 0, wl = 0, nt = 0;   // tl: size of the nt smaller last classes (0: none), wl <= the cost of one
  int rowR = 0, rowN = 1;   // only rows i = rowR mod rowN (--famrow)
  // endX[v - cmin] = number of entries of cost <= v, valid for cmin - 1 <= v <= capX (index 0: none); extension keeps the order
  static void ends(const FamList& L, vector<int>& e, int cmin, int from, int to) { int q = e[from - cmin]; for (int v = from; v < to; v++) { while (q < L.n && L.tag[q] <= v + 1) q++; e[v + 1 - cmin] = q; } }
  void needA(int cap) { const CostCat& K = costCat; A.add(K.lo.data(), K.hi.data(), K.cost.data(), K.endOf[capA], K.endOf[cap], outA); ends(A, endA, cmin, capA, cap); capA = cap; }
  void needC(int cap) { if (cap > capA) needA(min(costCat.K, cap + 4)); C.add(A.lo.data(), A.hi.data(), A.tag.data(), endA[capC - cmin], endA[cap - cmin], cC); ends(C, endC, cmin, capC, cap); capC = cap; }
  // does R (union of m classes, cost W) split? classes from C[from..) in list order
  bool rec(u128 R, int W, int m, int from) {
    const CostCat& K = costCat; if (m == 1) return pc(R) == (tl ? tl : K.t) && isSidon(R); if (tl && m == nt) { u64 t0 = __rdtsc(); return timed(0, t0, stock->runEqual(R, tl, nt)); }
    int cap = tl ? (W - nt * wl) / (m - nt) : W / m; if (cap > K.K) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + m), t0, tl ? stock->runMix(R, K.t, m - nt, tl, nt) : stock->runEqual(R, K.t, m)); } if (tl && W < nt * wl) return false;
    if (cap <= cmin) return false; if (cap > capC) needC(cap); int e = endC[cap - cmin]; if (e <= from) return false; scanned += e - from;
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
    A.clear(); capA = cmin; outA = out; lastR = 0; if (layerOn) node2(R);
    for (int i = 0; i < P.n; i++) {
      if (rowNext) { i = (*rowNext)++; if (i >= P.n) return; }
      if (rowN > 1 && i % rowN != rowR) continue;
      int si = sp[P.tag[i]]; if (2LL * si > left) return;
      u128 c = ((u128)P.hi[i] << 64) | P.lo[i]; int to = i + 1; { int a = i + 1, b = P.n; while (a < b) { int h = (a + b) / 2; if (si + sp[P.tag[h]] > left) b = h; else a = h + 1; } to = a; }
      D.clear(); D.add(P.lo.data(), P.hi.data(), P.tag.data(), i + 1, to, c); if (!D.n) continue;
      C.clear(); capC = cmin; cC = c; if (layerOn) row2(c);
      int Wc = WR - K.costOf(c); u128 Rc = R & ~c; pairs += D.n;
      for (int j = 0; j < D.n; j++) { if (mir && min(mir[P.tag[i]], mir[D.tag[j]]) < P.tag[i]) { mirSkip++; continue; } u128 dd = ((u128)D.hi[j] << 64) | D.lo[j]; if ((layerOn ? leaf2(Rc & ~dd, Wc - K.costOf(dd), m) : rec(Rc & ~dd, Wc - K.costOf(dd), m, 0)) && yes(P.tag[i], D.tag[j])) return; }
    }
  }
};
