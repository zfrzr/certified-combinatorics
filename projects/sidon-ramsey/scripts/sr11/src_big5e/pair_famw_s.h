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
// SMALLNODE (big5e): nodes with few classes left that a cost rule hands over because its lists end too early can be decided by smallnode.h in place of the
// general solver. Built in where the processor has what it uses. The rules themselves, their lists, the leaves, hits and hand-overs do not depend on this.
#if !defined(WSTOCK) && !defined(FINDRUN) && defined(__AVX512F__) && defined(__AVX512DQ__) && defined(__AVX512BW__) && defined(__AVX512VL__) && defined(__BMI2__)
#define SMALLNODE 1
#include "smallnode.h"
#endif
static int smallMode = 0;          // --smallnodes: 0 stock (general solver), 1 direct (smallnode.h), 2 check (both on every such node; a difference ends the run with exit status 7)
static int smallMax = 3;           // --smallmax: only nodes with at most this number of classes left (2 .. 5) and at most 64 points
static long long smallCut = -1;    // --smallcut N: TEST SWITCH, only the first N sets of every direct search are used: the decision is NOT complete
static int smallEvery = 1;         // --smallevery N: with check, only every N-th small node of a thread also goes to the general solver (and to the second direct search)
static FILE** smallLog = nullptr;  // the log file (set with --smallnodes)
#ifdef SMALLNODE
#include "packtwo.h"
struct FreeRule; void freeKnown(FreeRule* f, smallnode::u64 Ul, smallnode::u64 Uh, int W, int a, int b, PackTwo::ML* A, PackTwo::ML* B, std::vector<smallnode::Known>& k, int& cK, int& loB);   // defined below
#endif
struct SmallHand {
  LeafSolver* stock = nullptr; long long cnt[6][6] = {}, yes[6][6] = {}, cyc[6][6] = {}, asked = 0, met = 0; long long nSearch = 0, nSet = 0, nKnown = 0, nTwo = 0, nBand = 0;
  bool general(const u128& U, int t, int a, int r, int b) { return a == 0 ? stock->runEqual(U, r, b) : b == 0 ? stock->runEqual(U, t, a) : stock->runMix(U, t, a, r, b); }
#ifdef SMALLNODE
  smallnode::Node* sn = nullptr; std::vector<smallnode::Known> kn; ~SmallHand() { delete sn; }
  static __attribute__((noinline)) void stop(const u128& U, int W, int t, int a, int r, int b, const char* what) {   // a difference: say so and end the run at once
    static std::mutex mu; std::lock_guard<std::mutex> g(mu); for (FILE* f : {stdout, smallLog ? *smallLog : (FILE*)nullptr}) if (f) { fprintf(f, "SMALL NODES DIFFER (%s): %d x %d + %d x %d points, cost %d :", what, a, t, b, r, W); for (u128 y = U; y; y &= y - 1) fprintf(f, " %d", OUTP(ctz128(y))); fprintf(f, "\nexit status 7\n"); fflush(f); }
    fflush(nullptr); _exit(7); }
#endif
  // U = union of a classes of size t (each of cost >= lbA) and b classes of size r (each of cost >= lbB), W = cost of U. A, B: the lists of this node (nullptr: none), whose entries are
  // the sets inside U of size t (cost <= KA) and r (cost <= KB) that may still be used
  // or, for a node of packtwo.h: fr with the packed points of U and the packed lists PA, PB
#ifdef SMALLNODE
  bool operator()(const u128& U, int W, int t, int a, int lbA, LazyList* A, int KA, int r, int b, int lbB, LazyList* B, int KB, FreeRule* fr = nullptr, u64 Ul = 0, u64 Uh = 0, PackTwo::ML* PA = nullptr, PackTwo::ML* PB = nullptr) {
    const int n = a + b, m = pc(U);
    if (smallMode && costCat.costOf(U) != W) stop(U, W, t, a, r, b, "the points do not have the cost of the node");   // a set unpacked wrongly, or a wrong W
    if (smallMode && n >= 2 && n <= smallMax && m <= 64) {
      const u64 t0 = __rdtsc(); if (!sn) sn = new smallnode::Node; sn->tA = t; sn->tB = r; sn->wt = costCat.w; sn->cut = smallCut; const bool chk = smallMode == 2 && met++ % smallEvery == 0; sn->both = chk;
      int x[64], q = 0; for (u128 y = U; y; y &= y - 1) x[q++] = ctz128(y);
      int loB = lbB, cK = (a ? lbA : lbB) - 1; kn.clear();   // without a list: every class of the first size costs at least lbA (lbB)
      if (n > 2 && fr) freeKnown(fr, Ul, Uh, W, a, b, PA, PB, kn, cK, loB);
      else if (n > 2 && a) {
        if (b && B) { const int c = min(KB, (W - a * lbA) / b); B->need(c); loB = max(lbB, B->upto(c) ? B->L.tag[0] : c + 1); }   // the cheapest listed set of size r, or none up to cost c
        if (A && W >= b * loB) { const int c = min(KA, (W - b * loB) / a); if (c > cK) { A->need(c); const int e = A->upto(c), s0 = __builtin_popcountll(U.w[0]), s1 = s0 + __builtin_popcountll(U.w[1]);   // the listed sets up to cost c
            for (int i = 0; i < e; i++) { const u128 z = A->at(i); u64 M = _pext_u64(z.w[0], U.w[0]); if (s0 < 64) M |= _pext_u64(z.w[1], U.w[1]) << s0; if (s1 < 64) M |= _pext_u64(z.w[2], U.w[2]) << s1; kn.push_back({M, A->L.tag[i]}); }
            cK = c; } } }
      else if (n > 2 && B) { const int c = min(KB, W / b); if (c > cK) { B->need(c); const int e = B->upto(c), s0 = __builtin_popcountll(U.w[0]), s1 = s0 + __builtin_popcountll(U.w[1]);   // only sets of size r left: the listed ones up to cost c
          for (int i = 0; i < e; i++) { const u128 z = B->at(i); u64 M = _pext_u64(z.w[0], U.w[0]); if (s0 < 64) M |= _pext_u64(z.w[1], U.w[1]) << s0; if (s1 < 64) M |= _pext_u64(z.w[2], U.w[2]) << s1; kn.push_back({M, B->L.tag[i]}); }
          cK = c; } }
      const bool d = sn->run(x, m, W, a, b, kn.data(), (int)kn.size(), cK, loB); cnt[a][b]++; yes[a][b] += d; cyc[a][b] += (long long)(__rdtsc() - t0);
      nSearch = sn->nSearch; nSet = sn->nSet; nKnown = sn->nKnown; nTwo = sn->nTwo; nBand = sn->nBand;
      if (chk) { asked++; if (sn->differ) stop(U, W, t, a, r, b, "the two direct searches found different sets"); const bool g = general(U, t, a, r, b); if (g != d) stop(U, W, t, a, r, b, g ? "general solver: yes, direct: no" : "general solver: no, direct: yes"); }
      return d; }
#else
  bool operator()(const u128& U, int W, int t, int a, int lbA, LazyList* A, int KA, int r, int b, int lbB, LazyList* B, int KB) {
    (void)W; (void)lbA; (void)A; (void)KA; (void)lbB; (void)B; (void)KB;
#endif
    return general(U, t, a, r, b); }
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
// FREELIMITS (big5e): the two-size cost rule with freely chosen limits (packtwo.h) on packed lists
#ifdef SMALLNODE
static_assert(NW == 3, "FreeRule is written for sets of three words");
#define FREELIMITS 1
#include "packtwo.h"
#endif
static int limitMode = 0;          // --limits: 0 max (rec2: the limit of the t-sets as large as the least cost of the r-sets allows), 1 free (packtwo.h), 2 check (both rules on every leaf, answers compared)
static int freeH = 8, freeHB = 8, freeM0 = 16;              // --limith HA,HB,M0: see packtwo.h
#ifdef FREELIMITS
// Packed lists along the solver's stack of full sets: root = the shortest prefix of at least minL sets whose free points fit (at most 118), filled from the catalogues; then one list per
// longer prefix, the node (all full sets above it), the row, the leaf. Every list holds the sets of its parent that avoid one more full set, filled on demand in the order of cost.
struct FreeRule {
  typedef PackTwo::ML ML; static constexpr int LV = 12, minL = 2; PackTwo P; ML nA[LV], nB[LV], rA, rB; u128 key[LV]; int L0 = -1, Lp = -1; bool ok = false; const CostCat *cA = nullptr, *cB = nullptr; int posA = 0, posB = 0;
  u64 m0 = 0, m1 = 0, m2 = 0; int p0 = 0, p01 = 0; SmallHand* sh = nullptr; std::vector<smallnode::Known> kn; long long roots = 0, scanned = 0;
  void pack(const u128& s, u64& l, u64& h) const { const unsigned __int128 v = (unsigned __int128)_pext_u64(s.w[0], m0) | ((unsigned __int128)_pext_u64(s.w[1], m1) << p0) | ((unsigned __int128)_pext_u64(s.w[2], m2) << p01); l = (u64)v; h = (u64)(v >> 64); }
  u128 unpack(u64 l, u64 h) const { const unsigned __int128 v = ((unsigned __int128)(h & PackTwo::M54) << 64) | l; u128 r = 0; r.w[0] = _pdep_u64((u64)v, m0); r.w[1] = _pdep_u64((u64)(v >> p0), m1); r.w[2] = _pdep_u64((u64)(v >> p01), m2); return r; }
  // a root list, complete up to cost c: the catalogue's sets of cost <= c inside the root's points
  static void fillA(void* x, ML& L, int c) { FreeRule& f = *(FreeRule*)x; f.fill(L, *f.cA, f.posA, c); }
  static void fillB(void* x, ML& L, int c) { FreeRule& f = *(FreeRule*)x; f.fill(L, *f.cB, f.posB, c); }
  __attribute__((noinline)) void fill(ML& L, const CostCat& K, int& pos, int c) {
    if (c > K.K) c = K.K; const int e = c < 0 ? 0 : K.endOf[c]; const auto wp = WV_PP(K.); const int* co = K.cost.data(); int q = L.n; scanned += e - pos;
    const __m512i f0 = _mm512_set1_epi64((long long)~m0), f1 = _mm512_set1_epi64((long long)~m1), f2 = _mm512_set1_epi64((long long)~m2); unsigned bad = 0;
    for (int i = pos; i < e; i += 8) { const __mmask8 lm = e - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (e - i)) - 1);
      __m512i x = _mm512_and_si512(_mm512_maskz_loadu_epi64(lm, wp.p[0] + i), f0); x = _mm512_ternarylogic_epi64(x, _mm512_maskz_loadu_epi64(lm, wp.p[1] + i), f1, 0xF8); x = _mm512_ternarylogic_epi64(x, _mm512_maskz_loadu_epi64(lm, wp.p[2] + i), f2, 0xF8);
      unsigned z = _mm512_mask_testn_epi64_mask(lm, x, x); if (z) { L.n = q; L.room(q + 8); }
      for (; z; z &= z - 1) { const int j = i + __builtin_ctz(z); u128 s = 0; s.w[0] = wp.p[0][j]; s.w[1] = wp.p[1][j]; s.w[2] = wp.p[2][j]; u64 l, h; pack(s, l, h); bad |= (unsigned)(__builtin_popcountll(l) + __builtin_popcountll(h)) ^ (unsigned)K.t; bad |= (unsigned)co[j] > 1000u; L.lo[q] = l; L.hi[q++] = h | ((u64)co[j] << PackTwo::CB); } }
    if (__builtin_expect(bad, 0)) { fprintf(stderr, "packtwo: a listed set does not have %d points inside the root, or its cost is above 1000: stop\n", K.t); fflush(stdout); abort(); }
    pos = e; L.n = q; L.cap = c; L.seal(); }
  void root(const u128& Rt) { m0 = Rt.w[0]; m1 = Rt.w[1]; m2 = Rt.w[2]; p0 = __builtin_popcountll(m0); p01 = p0 + __builtin_popcountll(m1);
#ifdef PTSUM
    int q = 0; for (u128 y = Rt; y; y &= y - 1) P.ptw[q++] = PackTwo::word(OUTP(ctz128(y)) - 1);
#endif
  }
  // the node with free points R below the full sets s[0 .. p); all = the points of the board
  void node(const u128* s, int p, const u128& R, const u128& all, const CostCat* a, const CostCat* b) {
    ok = false; u128 U = 0; for (int j = 0; j < p; j++) U |= s[j]; if (!((all & ~U) == R) || p >= LV) { s = nullptr; p = 0; U = all & ~R; }   // the stack is not this node's prefix: the node is its own root
    if (a != cA || b != cB) { cA = a; cB = b; L0 = -1; P.KA = a->K; P.KB = b->K; P.tA = a->t; P.tB = b->t; }
    int r = p; u128 V = U; if (p) { V = 0; r = 0; while (r < p && (r < minL || pc(all & ~V) > 118)) V |= s[r++]; }
    if (pc(all & ~V) > 118) { L0 = -1; return; }   // no packed form
    bool same = L0 == r && p > 0 && key[r] == V;
    if (!same) { roots++; root(all & ~V); L0 = r; Lp = r; key[r] = V; nA[r].n = 0; nA[r].par = nullptr; nA[r].K = P.KA; nA[r].cap = (a->cost.empty() ? a->K + 1 : a->cost[0]) - 1; nA[r].ctx = this; nA[r].fill = fillA; nA[r].seal(); posA = 0;
      nB[r].n = 0; nB[r].par = nullptr; nB[r].K = P.KB; nB[r].cap = (b->cost.empty() ? b->K + 1 : b->cost[0]) - 1; nB[r].ctx = this; nB[r].fill = fillB; nB[r].seal(); posB = 0; if (!p) key[r] = 0;
      for (ML* L : {&nA[r], &nB[r]}) { L->nx = 0; L->e0 = -1; L->solid = true; L->fl = L->fh = 0; } }   // BIG5E-M: a root list keeps nothing of an earlier use as the list of a node (nothing reads these fields of a root list today)
    for (int L = r + 1; L <= p; L++) { V |= s[L - 1]; if (same && L <= Lp && key[L] == V) continue; same = false; key[L] = V; u64 l, h; pack(s[L - 1], l, h); nA[L].child(&nA[L - 1], 0, l, h); nB[L].child(&nB[L - 1], 0, l, h); }
    Lp = p; ok = true; }
  void row(const u128& c) { u64 l, h; pack(c, l, h); rA.child(&nA[Lp], 0, l, h); rB.child(&nB[Lp], 0, l, h); }
  bool leaf(const u128& U, const u128& d, int W, int a, int b, int wB) { u64 l, h, ul, uh; pack(d, l, h); pack(U, ul, uh); P.host = this; P.handFn = handS; P.lastFn = lastS; P.H = freeH; P.HB = freeHB; P.M0 = freeM0;
    return P.enter(0, ul, uh, W, a, b, a ? &rA : nullptr, 0, b ? &rB : nullptr, 0, l, h, std::max(wB, rB.n ? rB.tag(0) : rB.nx)); }   // the row's cheapest set of the second size, as far as it is known already
  static bool lastS(void* x, u64 l, u64 h, int size) { const u128 U = ((FreeRule*)x)->unpack(l, h); return pc(U) == size && isSidon(U); }
  // a node the lists cannot decide: general solver or smallnode.h (SmallHand)
  static bool handS(void* x, u64 l, u64 h, int W, int a, int b, ML* A, ML* B) { FreeRule& f = *(FreeRule*)x; const u64 t0 = __rdtsc(); if (A) A->e0 = -1; if (B) B->e0 = -1;   // known() reads the entries: the lists must be made (e0 is never set for a node that is handed over)
    const bool r = (*f.sh)(f.unpack(l, h), W, f.P.tA, a, 0, nullptr, f.P.KA, f.P.tB, b, 0, nullptr, f.P.KB, &f, l, h, A, B); const int k = a ? std::min(7, 1 + a + b) : 0; hsT[k] += (long long)(__rdtsc() - t0); hsN[k]++; hsY[k] += r; return r; }
  // for SmallHand: the listed sets of the first size left, in the order of cost, as sets of the points of U; cK, loB as in smallnode.h
  void known(u64 Ul, u64 Uh, int W, int a, int b, ML* A, ML* B, std::vector<smallnode::Known>& k, int& cK, int& loB) {
    if (b) loB = P.at(*B, 0, P.KB); ML& L = a ? *A : *B; const int KF = a ? P.KA : P.KB, n0 = __builtin_popcountll(Ul); if (a && W < b * loB) { cK = KF; return; }
    const int lim = std::min(KF, a ? (W - b * loB) / a : W / b); cK = lim; for (int i = 0; P.at(L, i, lim) <= lim; i++) { u64 M = _pext_u64(L.lo[i], Ul); if (n0 < 64) M |= _pext_u64(L.hi[i] & PackTwo::M54, Uh) << n0; k.push_back({M, L.tag(i)}); } }
};
inline void freeKnown(FreeRule* f, u64 Ul, u64 Uh, int W, int a, int b, PackTwo::ML* A, PackTwo::ML* B, std::vector<smallnode::Known>& k, int& cK, int& loB) { f->known(Ul, Uh, W, a, b, A, B, k, cK, loB); }
#endif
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
  SmallHand sh;   // SMALLNODE: decides the nodes handed over; sh.stock = stock is set in leaf2 and at every row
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
    if (a == 0) { tail++; u64 t0 = __rdtsc(); return timed(0, t0, sh(U, W, t, 0, 0, nullptr, KA, tl, b, lbB, smallMode && b > 2 ? &lb[k] : nullptr, KB)); }
    if (a * lbA + b * lbB > W) return false;
#ifdef FINDRUN
    if (b && liveB) {   // under the parent's floor: no t-set in reach and no branch B means no split, so the search for the floor is not needed
      if (liveV & 1) { const int x0 = (W - b * lbB) / a; if (x0 <= KA) { la[k].need(x0); if (!la[k].upto(x0)) return false; } }
      if (!((liveV & 2) && a + b == 2) && !floorB(k, U, W, a, b, lbA, lbB)) return false; else if ((liveV & 2) && a + b == 2) { fb[k] = k; fp[k] = 0; } }
#endif /* FINDRUN */
    int x = (W - b * lbB) / a, y = lbB - 1;
    if (x > KA) {
#ifndef FINDRUN
      if (!b) { if (a * (KA + 1) > W) { } else if (x > costCat.K) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a), t0, sh(U, W, t, a, lbA, &la[k], KA, tl, 0, 0, nullptr, KB)); } }
      else { y = (W - a * (KA + 1)) / b; x = KA; if (y > KB) { handed++; u64 t0 = __rdtsc(); return timed(min(7, 1 + a + b), t0, sh(U, W, t, a, lbA, &la[k], KA, tl, b, lbB, &lb[k], KB)); } } }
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
        if (a + b > 2 && a > 1) la[k + 1].reset(&la[k], i + 1, c - 1, ~V); if (a + b > 2 && b && (a > 1 || (smallMode && b > 2))) lb[k + 1].reset(&lb[k], 0, -1, ~V);   // SMALLNODE: the list of the smaller sets also where only they are left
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
  long long leavesFree = 0, rowsFree = 0, rowsNoFree = 0, freeBad = 0;   // FREELIMITS: leaves and rows by the rule with free limits; rows of a two-size shape that it cannot take; leaves with different answers (--limits check)
#ifdef FREELIMITS
  FreeRule fr; bool frNode = false, frRow = false;   // frNode: fr's lists belong to the next node
  // the leaf U = R \ (c u dd) by the rule with free limits; with --limits check by rec2 as well
  bool leafFree(const u128& U, const u128& dd, int W, int m) {
    const long long h0 = fr.P.hitA + fr.P.hitB, n0 = fr.P.handed; const bool r = fr.leaf(U, dd, W, m - nt, nt, wl); hits += fr.P.hitA + fr.P.hitB - h0; handed += fr.P.handed - n0; leavesFree++;
    if (limitMode == 2) { const long long h1 = hits, n1 = handed; const bool q = leaf2(U, W, m); hits = h1; handed = n1; if (q != r) { if (freeBad++ < 20) { printf("LIMIT RULES DIFFER on a leaf of cap %d: free %d max %d\n", W / m, (int)r, (int)q); fflush(stdout); } return true; } }
    return r; }
#endif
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
#ifdef FREELIMITS
    if (limitMode && layerOn && tl && costCat2.K >= 0) fr.node(s, p, R, all, &costCat, &costCat2); else fr.ok = false; frNode = fr.ok;   // FREELIMITS
#endif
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
  bool leaf2(u128 U, int W, int m) { sh.stock = stock; la[0].reset(&rowA, 0, -1, ~U); lb[0].reset(&rowB, 0, -1, ~U); const int b = tl ? nt : 0; return rec2(0, U, W, m - b, b, costCat.cost.empty() ? costCat.K + 1 : costCat.cost[0], tl ? wl : 0); }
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
  // BIG5E-L --leafsplit M: this kernel decides, in every row, the leaves at the positions lsQ mod lsM of the row's list D (lsM = 1: all of them).
  // Nodes, rows and the pairs of the rows are counted when lsQ = 0 only; the leaves decided (leavesPk, leavesOld) are counted per leaf.
  int lsM = 1, lsQ = 0; const std::atomic<bool>* lsStop = nullptr;   // lsStop: set when another thread has a split (the other parts of the task then stop before their next leaf)
  // The check that every leaf of every row is decided exactly once: a row has the mark h(points of the node, set of the row); part 0 adds h * (1 + 2 + .. + D.n) to
  // lsWant, and every part adds h * (j + 1) to lsGot for each leaf j it decides. Summed over all threads the two numbers must be equal (modulo 2^64).
  unsigned long long lsWant = 0, lsGot = 0;
  static unsigned long long lsMark(u128 R, u128 c) { unsigned long long h = 0x9E3779B97F4A7C15ULL; for (u128 y = R; y; y &= y - 1) { h = (h ^ (unsigned long long)ctz128(y)) * 0xFF51AFD7ED558CCDULL; h ^= h >> 32; }
    for (u128 y = c; y; y &= y - 1) { h = (h ^ (unsigned long long)(ctz128(y) + 1000)) * 0xC4CEB9FE1A85EC53ULL; h ^= h >> 29; } return h | 1; }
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
    const CostCat& K = costCat; if (!lsQ) nodes++; int WR = K.costOf(R); const u128 out = ~R;   // BIG5E-L: counted in part 0
    if (cmin == 0) { cmin = (K.cost.empty() ? K.K + 1 : K.cost[0]) - 1; endA.assign(K.K - cmin + 2, 0); endC = endA; }
#ifdef FREELIMITS
    const bool frN = frNode && !famLeafDump; frNode = false;
#endif
    A.clear(); capA = cmin; outA = out; lastR = 0; if (layerOn && !famLeafDump) node2(R);
    for (int i = 0; i < P.n; i++) {
      if (rowNext) { i = (*rowNext)++; if (i >= P.n) return; }
      if (rowN > 1 && i % rowN != rowR) continue;
      if (rowListOn && rowListed(rowTask, i) == rowSkipOn) continue;   // BIG5: --rowlist runs the listed rows, --rowskip the others
      int si = sp[P.tag[i]]; if (2LL * si > left) return;
      u128 c = WV_GET(P, i); int to = i + 1; { int a = i + 1, b = P.n; while (a < b) { int h = (a + b) / 2; if (si + sp[P.tag[h]] > left) b = h; else a = h + 1; } to = a; }
      D.clear(); D.add(WV_PP(P.), P.tag.data(), i + 1, to, c); if (!D.n) continue;
      if (rowCostMode) { int best = INT_MAX; for (int j = 0; j < D.n; j++) { const int v = K.costOf(WV_GET(D, j)); if (v < best) best = v; }   // BIG5 --hotrows / --coldrows
        const bool hot = (K.costOf(ALL) - WR) + K.costOf(c) + best <= rowCostS; if (hot != (rowCostMode == 1)) { if (!lsQ) rowsCut++; continue; } if (!lsQ) rowsKept++; }   // BIG5E-L: counted in part 0
      const int lcB = leafCostMode ? (K.costOf(ALL) - WR) + K.costOf(c) : 0;   // BIG5B: cost of the full sets above the node and of the row's set
      if (leafCostMode == 1) { int best = INT_MAX; for (int j = 0; j < D.n; j++) { const int v = K.costOf(WV_GET(D, j)); if (v < best) best = v; }   // BIG5B --hotleaves: a row without a hot leaf is skipped whole (the row test of --hotrows)
        if (lcB + best > leafCostS) { leavesCut += D.n; continue; } }
      const unsigned long long lsH = lsM > 1 ? lsMark(R, c) : 0; if (lsM > 1 && !lsQ) lsWant += lsH * ((unsigned long long)D.n * (unsigned long long)(D.n + 1) / 2);   // BIG5E-L
      if (D.n <= lsQ) continue;   // BIG5E-L: this part has no leaf in the row (never so for lsQ = 0: D.n >= 1 here)
      C.clear(); capC = cmin; cC = c; if (layerOn && !famLeafDump) row2(c);
      int Wc = WR - K.costOf(c); u128 Rc = R & ~c; if (!lsQ) pairs += D.n;   // BIG5E-L: the pairs of the row, counted in part 0
#ifdef PACKROW
      pkRow = leafKernel && layerOn && !famLeafDump && !tl && (packAny ? m >= 2 && m <= 8 : m == 8 && K.t == 13); if (pkRow) { pk.K = K.K; pk.T = K.t; sh.stock = stock; pk.sh = &sh; pk.start(&rowA, Rc); pkRow = pk.ok; if (!pkRow && !lsQ) rowsUnfit++; }   // BIG5D-R: packAny, T, rowsUnfit   // K: with one size rec2 hands over above K.K, whatever SOFT says
      frRow = frN && !pkRow; if (frRow) { sh.stock = stock; fr.sh = &sh; fr.row(c); } if (limitMode && tl && !famLeafDump && !lsQ) (frRow ? rowsFree : rowsNoFree)++;   // FREELIMITS; BIG5E-L: counted in part 0
      if (!famLeafDump && !frRow && !lsQ) (pkRow ? rowsPk : rowsOld)++;   // BIG5E-L: rows by kernel, counted in part 0
#else
      if (!famLeafDump && !lsQ) rowsOld++;
#endif
      for (int j = lsQ; j < D.n; j += lsM) { if (lsStop && lsStop->load(std::memory_order_relaxed)) return; if (lsM > 1) lsGot += lsH * (unsigned long long)(j + 1);   // BIG5E-L: with lsM = 1, lsQ = 0 every leaf of the row, as before
        if (leafCostMode) { const int lc = lcB + K.costOf(WV_GET(D, j)); if ((lc <= leafCostS) != (leafCostMode == 1)) { pairs--; leavesCut++; continue; } leavesKept++;   // BIG5B: before the mirror rule and before any leaf work: the hot and the cold run split the pairs of the plain run
          if (famLeafDump) { famDumpLine(Rc & ~WV_GET(D, j), rowTask, i, lc); continue; } }   // BIG5B: --leafskip: the leaf is counted (and written), not decided
        if (mir && min(mir[P.tag[i]], mir[D.tag[j]]) < P.tag[i]) { mirSkip++; continue; } u128 dd = WV_GET(D, j); if (leafListOn && !leafListed(Rc & ~dd)) { pairs--; leafListSkipped.fetch_add(1, memory_order_relaxed); continue; }   // BIG5: leaf filter, before any leaf work
#ifdef PACKROW
        if (pkRow) { leavesPk++; if (leafPack(Rc & ~dd, dd, Wc - K.costOf(dd), m) && yes(P.tag[i], D.tag[j])) return; continue; }
        if (frRow) { if (leafFree(Rc & ~dd, dd, Wc - K.costOf(dd), m) && yes(P.tag[i], D.tag[j])) return; continue; }   // FREELIMITS
#endif
        leavesOld++;
        if ((layerOn ? leaf2(Rc & ~dd, Wc - K.costOf(dd), m) : rec(Rc & ~dd, Wc - K.costOf(dd), m, 0)) && yes(P.tag[i], D.tag[j])) return; }
    }
  }
};
