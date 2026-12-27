// leaf_cost.h -- cost-ordered leaf rule for pack_v3 (--cost K), for leaves whose short classes all have one size t.
// Idea: Stevens 2026 (SR(8) = 83, Sec. 3; references/Stevens2026_sr8_proof_7149da0.pdf). Points get integer costs w >= 0.
// SOUNDNESS. Suppose R splits into m Sidon t-sets. Their costs sum to w(R), so the cheapest costs <= floor(w(R)/m).
//   Take the classes of a split in increasing (cost, mask) order. At a node with m classes left, all of them come after
//   the previously chosen one in that order, and the first of them costs <= floor(w(R)/m). The catalogue holds EVERY
//   Sidon t-subset of [n] of cost <= K, in that order: spans <= Lmax from the ruler table (all t-mark rulers of length
//   <= Lmax, every shift); longer sets are listed as end points plus an inner (t-2)-set, complete up to a proved cost to which K is lowered (build). So if
//   floor(w(R)/m) <= K, scanning the catalogue from the previous position up to that cost meets the next class.
//   With one class left the remainder is tested directly. If floor(w(R)/m) > K the catalogue may be short of sets:
//   the node is handed to the stock solver (complete for any R and m). Hence the answer is exact for every K.
static double secs();
static int catLoadThreads = 1;   // BIG5B: threads of the list loader (--threads; LOADTHREADS overrides)
// big5e, --listwalk 0|1 (default 1 = as before). build() walks over the ruler tables of sizes t - 2, t - 4 .. (every ruler at every place) for least costs that only the
// listing from the table of size t needs, and buildLast() over the table of the smaller size for a least cost that the K2 list then replaces by its own first cost.
// With 0 a list file that holds the short sets too (header: least span <= G(t)) is taken alone, before these walks, also if there is a table of size t.
static int listWalk = 1;
struct CostCat {
  int t = 0, K = -1, w[WB]; WV_DECL(std::vector<u64>); std::vector<int> cost, endOf;   // endOf[c] = number of entries of cost <= c
  static constexpr int U[42] = {100, 97, 92, 89, 84, 80, 75, 72, 68, 64, 60, 57, 54, 52, 48, 45, 42, 39, 37, 34, 31,
                                29, 27, 25, 24, 22, 19, 17, 16, 14, 12, 10, 8, 7, 5, 4, 3, 3, 2, 1, 0, 0};
  int n = 0, mk[16], mR[17]; std::vector<std::pair<int, u128>> tmp;
  // Enumeration from the outside in: a Sidon r-set is its two end points a < b plus a Sidon (r-2)-set strictly between.
  // rec(r, lo, hi, ..): all ways to add r marks inside [lo, hi] to the c marks chosen so far, total cost <= lim. Bounds:
  // b - a >= G(r), and the inner r-2 marks form a Sidon set, so they cost >= mR[r-2] = least cost of a Sidon (r-2)-set in [n].
  int lim = 0; bool minMode = false;
  bool add(int x, int c, u128 D, u128& ND) const { ND = 0; for (int j = 0; j < c; j++) { u128 b = (u128)1 << abs(x - mk[j]); if ((D | ND) & b) return false; ND |= b; } return true; }
  void done(u128 S, int q) { if (minMode) lim = min(lim, q - 1); else tmp.push_back({q, S}); }
  void rec(int r, int lo_, int hi_, int c, u128 S, u128 D, int q) {
    if (r == 0) { done(S, q); return; }
    if (r == 1) { for (int x = lo_; x <= hi_; x++) { u128 N1; if (q + w[x] <= lim && add(x, c, D, N1)) done(S | (u128)1 << x, q + w[x]); } return; }
    for (int a = lo_; a + GOL[r] <= hi_; a++) {
      if (q + w[a] + mR[r - 2] > lim) continue;
      u128 Na; if (!add(a, c, D, Na)) continue;
      mk[c] = a;
      for (int b = a + GOL[r]; b <= hi_; b++) {
        if (q + w[a] + w[b] + mR[r - 2] > lim) continue;
        u128 Nb; if (!add(b, c + 1, D | Na, Nb)) continue;
        mk[c + 1] = b; rec(r - 2, a + 1, b - 1, c + 2, S | (u128)1 << a | (u128)1 << b, D | Na | Nb, q + w[a] + w[b]);
      }
    }
  }
  template <class F> void each(const RulerTab& tb, int lim_, F f) const {     // every placement in [n] of cost <= lim_
    tb.forEach([&](u128 r) { int L = top128(r), m[16], c = 0; for (u128 y = r; y; y &= y - 1) m[c++] = ctz128(y);
      for (int o = 1; o + L <= n; o++) { int q = 0; for (int j = 0; j < c; j++) q += w[m[j] + PSH(o)]; if (q <= lim_) f(q, r << PSH(o)); } }); }
  int costOf(u128 s) const { int r = 0; for (u128 y = s; y; y &= y - 1) r += w[ctz128(y)]; return r; }
  // lower bound for the cost of a Sidon r-set of [n], r < t: its table, plus end points and an (r-2)-set for longer spans
  int lastT = 0, lastMin = 0;
  // later: the caller reads the complete list of the r-sets next and sets lastMin = max(lastMin, least cost in it); every bound found here is at most that cost, so the walk adds nothing
  void buildLast(int r, bool later = false) {
    if (lastT == r) return; lastT = r; int in = 0; for (int q = 0; q <= min(r - 2, 8); q++) if (mR[q] > in && ((t - q) & 1) == 0 && mR[q] < 1 << 28) in = mR[q];   // a q-subset of the inner set costs >= mR[q]
    int v = 1 << 28, sp = GOL[r]; const RulerTab& tb = tabs[r]; if (tb.K == r && (listWalk || !later)) { sp = tb.Lmax + 1; each(tb, 1 << 28, [&](int q, u128) { v = min(v, q); }); }
    int tabMin = v; for (int a = 1; a + sp <= n; a++) for (int b = a + sp; b <= n; b++) v = min(v, w[PIX(a)] + w[PIX(b)] + in);
    lastMin = v; printf("cost: every Sidon %d-set costs >= %d (least in the table %d)\n", r, v, tabMin); }
  std::string longFile; bool fileUsed = false;
#ifndef WSTOCK
#include "wide_cat.h"
#endif
  void build(int n_, int t_, int K_) {
    n = n_; t = t_; K = K_; memset(w, 0, sizeof w); int half = max(1, (n - 1) / 2);
    for (int x = 1; x <= n; x++) w[PIX(x)] = U[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)];
    // least costs of Sidon r-sets: r <= 8 by search (limit raised step by step), larger r = t-2 from its table
    mR[0] = 0; minMode = true; int r8 = (t & 1) ? 1 : 2; int lb[17]; for (int r = 0; r < 17; r++) lb[r] = 0;   // lb[r] <= cost of any Sidon r-set in [n]
    for (int r = r8; r < t && r <= 8; r += 2) { r8 = r; for (int L = (r >= 2 ? mR[r - 2] : 0);; L += 4) { lim = L; rec(r, PLO, PHI, 0, 0, 0, 0); if (lim < L) { mR[r] = lim + 1; break; } if (L > 1 << 20) { mR[r] = 1 << 28; break; } } lb[r] = mR[r]; }
    minMode = false;
    W_ONLY(if (!listWalk && (tabs[t].K != t || fileAlone()) && buildFile()) return;)   // big5e
    // a set of span >= sp: two end points at distance >= sp plus a Sidon (r-2)-set between them
    auto spanLB = [&](int sp, int inner) { int v = 1 << 28; for (int a = 1; a + sp <= n; a++) for (int b = a + sp; b <= n; b++) v = min(v, w[PIX(a)] + w[PIX(b)] + inner); return v; };
    int inner = mR[r8];                     // lower bound for the cost of a Sidon r-set in [n], r = r8, r8 + 2, .., t - 2
    for (int r = r8 + 2; r <= t - 2; r += 2) {
      const RulerTab& tb = tabs[r]; int v;
      if (tb.K == r) { v = spanLB(tb.Lmax + 1, inner); each(tb, 1 << 28, [&](int q, u128) { v = min(v, q); }); } else v = spanLB(GOL[r], inner);
      inner = v; lb[r] = v; }
    int inner8 = t >= 4 ? lb[t - 4] : 0;    // lower bound for the cost of a Sidon (t-4)-set (0 when t - 4 <= 0; sr124-merged fix: was mR[r8], too large for t <= 10)
    // no table for t: the catalogue is empty and K = -1, so every node is handed to the stock solver (exact, only slower)
    const RulerTab& tt = tabs[t]; W_ONLY(if (tt.K != t && buildFile()) return;) if (tt.K != t) { printf("cost: no table for t = %d, every leaf of this size goes to the stock solver\n", t); K = -1; WV_ASSIGN(8, 0); cost.clear(); endOf.clear(); return; }
#ifdef FINDRUN
#ifdef SOLREC
    if (const char* hf = getenv("COSTHIST")) { std::vector<long long> H(100 * t + 2, 0); long long nr = 0; each(tt, 1 << 28, [&](int q, u128) { H[q]++; nr++; }); FILE* f = fopen(hf, "w"); for (int c = 0; c < (int)H.size(); c++) if (H[c]) fprintf(f, "%d %lld\n", c, H[c]); fclose(f); printf("COSTHIST: %lld placements of table %d-rulers (span <= %d) in [%d] written to %s\n", nr, t, tt.Lmax, n, hf); exit(0); }
#endif /* SOLREC */
#endif /* FINDRUN */
    long long nl = 0; int lmin = 1 << 28;
    // Sets of span > Lmax (table length of t): listed as end points a, b plus a Sidon (t-2)-set I between them. With
    // E = least w(a) + w(b), such a set of cost <= K has w(I) <= K - E, and I is in the (t-2)-table unless its own span
    // exceeds that table, in which case w(I) >= I0 = spanLB(..). So the listing is complete for K <= longLB - 1 = E + I0 - 1.
    // --costlong FILE (long_sets.cpp) gives the long sets directly, complete up to the cost in its header.
    int E = spanLB(tt.Lmax + 1, 0), longLB = 1 << 28; fileUsed = false;
    // a --costlong file for another set size is not an error (other profiles, LEAFBENCH files with several sizes): the built-in listing is used
    bool useFile = E < 1 << 28 && !longFile.empty();
    if (useFile) { FILE* f0 = fopen(longFile.c_str(), "r"); int h0[2]; if (f0 && fscanf(f0, "%d %d", h0, h0 + 1) == 2 && h0[0] == n && h0[1] != t) { useFile = false; printf("cost: %s is for t = %d, not used for t = %d\n", longFile.c_str(), h0[1], t); } if (f0) fclose(f0); }
    if (useFile) { FILE* f = fopen(longFile.c_str(), "r"); int h[5];
      if (!f || fscanf(f, "%d %d %d %d %d", h, h + 1, h + 2, h + 3, h + 4) != 5 || h[0] != n || h[1] != t || h[2] > tt.Lmax + 1) { printf("cost: %s does not fit n = %d, t = %d, table length %d\n", longFile.c_str(), n, t, tt.Lmax); exit(2); }
      if (K > h[3]) K = h[3]; longLB = h[3] + 1; fileUsed = true;
      W_ONLY(long long fk = 0; int fm = 0; const bool fastF = fastRead(f, h[4], [&](int q, const u128& S) { return q <= K && top128(S) - ctz128(S) > tt.Lmax; }, fk, fm); if (fastF) { nl += fk; lmin = min(lmin, fm); } if (!fastF))   // BIG5B
      for (int i = 0; i < h[4]; i++) { int q, x; u128 S = 0; if (fscanf(f, "%d", &q) != 1) { printf("cost: short file\n"); exit(2); } for (int j = 0; j < t; j++) { if (fscanf(f, "%d", &x) != 1 || x < 1 || x > n) { printf("cost: bad file\n"); exit(2); } S |= (u128)1 << PIX(x); }
        if (pc(S) != t || !isSidon(S) || costOf(S) != q) { printf("cost: bad set in file\n"); exit(2); } if (q <= K && top128(S) - ctz128(S) > tt.Lmax) { tmp.push_back({q, S}); nl++; lmin = min(lmin, q); } }
      fclose(f); E = 1 << 28; } 
    if (E < 1 << 28) {
      const RulerTab& ti = tabs[t - 2]; bool hv = ti.K == t - 2;
      longLB = E + (hv ? spanLB(ti.Lmax + 1, inner8) : inner); if (K >= longLB) K = longLB - 1;
      if (hv) each(ti, K - E, [&](int q, u128 I) { int x0 = ctz128(I), x1 = top128(I);
        for (int a = PLO; a < x0 && a + tt.Lmax + 1 <= PHI; a++) for (int b = max(x1 + 1, a + tt.Lmax + 1); b <= PHI; b++) { int c = q + w[a] + w[b]; if (c > K) continue;
          u128 S = I | (u128)1 << a | (u128)1 << b; if (isSidon(S)) { tmp.push_back({c, S}); nl++; lmin = min(lmin, c); } } });
    }
    each(tt, K, [&](int q, u128 S) { tmp.push_back({q, S}); }); W_ONLY(if (true) sortTmp(); else) std::sort(tmp.begin(), tmp.end());   // BIG5B
    size_t N = tmp.size(); WV_RESIZE(N + 8, 0); cost.resize(N); endOf.assign(K + 1, 0);
    for (size_t i = 0; i < N; i++) { u128 s = tmp[i].second; WV_PUT(i, s); cost[i] = tmp[i].first; endOf[cost[i]] = i + 1; }
    for (int c = 1; c <= K; c++) endOf[c] = max(endOf[c], endOf[c - 1]);
    printf("cost: %zu Sidon %d-sets of cost <= %d in [%d], least cost %d; of these %lld longer than the table (%d), least cost %s; list complete up to cost %s (%.1f s)\n",
           N, t, K, n, N ? cost[0] : -1, nl, tt.Lmax, nl ? to_string(lmin).c_str() : "-", longLB >= 1 << 28 ? "any" : to_string(longLB - 1).c_str(), secs()); tmp.clear(); tmp.shrink_to_fit();
    W_ONLY(sayLoad();)   // BIG5B
  }
};
static CostCat costCat;
struct CostLeaf {
  LeafSolver* stock = nullptr; u128 out[16]; int nout = 0; long long calls = 0, nodes = 0, scanned = 0, handed = 0, handedTop = 0;
  bool rec(u128 R, int W, int m, int from, int depth) {
    nodes++; const CostCat& C = costCat;
    if (m == 1) { if (pc(R) == C.t && isSidon(R)) { out[nout++] = R; return true; } return false; }
    int cap = W / m;
    if (cap > C.K) { handed++; if (depth == 0) handedTop++; if (!stock->runEqual(R, C.t, m)) return false; for (int i = 0; i < stock->nout; i++) out[nout++] = stock->out[i]; return true; }
    int e = C.endOf[cap]; if (e <= from) return false; scanned += e - from;
#ifdef WSTOCK
    u64 nl = ~(u64)R, nh = ~(u64)(R >> 64);
    auto visit = [&](int i) -> bool { u128 A = ((u128)C.hi[i] << 64) | C.lo[i]; out[nout++] = A; if (rec(R & ~A, W - C.cost[i], m - 1, i + 1, depth + 1)) return true; nout--; return false; };
#ifdef __AVX512F__
    const __m512i vl = _mm512_set1_epi64((long long)nl), vh = _mm512_set1_epi64((long long)nh);
    for (int i = from; i < e; i += 8) {      // arrays are padded by 8 entries
      __mmask8 lm = e - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (e - i)) - 1);
      __m512i x = _mm512_or_si512(_mm512_and_si512(_mm512_loadu_si512(&C.lo[i]), vl), _mm512_and_si512(_mm512_loadu_si512(&C.hi[i]), vh));
      for (unsigned k = _mm512_mask_testn_epi64_mask(lm, x, x); k; k &= k - 1) if (visit(i + __builtin_ctz(k))) return true;
    }
#else
    for (int i = from; i < e; i++) if (!((C.lo[i] & nl) | (C.hi[i] & nh)) && visit(i)) return true;
#endif
#else
    auto visit = [&](int i) -> bool { u128 A = C.wd.get(i); out[nout++] = A; if (rec(R & ~A, W - C.cost[i], m - 1, i + 1, depth + 1)) return true; nout--; return false; };
    const WFilt wf(~R); const WordPtr wp = C.wd.ptr();
#ifdef __AVX512F__
    for (int i = from; i < e; i += 8) {      // arrays are padded by 8 entries
      __mmask8 lm = e - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (e - i)) - 1);
      for (unsigned k = wf.hit(wp, i, lm); k; k &= k - 1) if (visit(i + __builtin_ctz(k))) return true;
    }
#else
    for (int i = from; i < e; i++) if (wf.hit1(wp, i) && visit(i)) return true;
#endif
#endif
    return false;
  }
  bool run(u128 R, int m) { calls++; nout = 0; return rec(R, costCat.costOf(R), m, 0, 0); }
};
