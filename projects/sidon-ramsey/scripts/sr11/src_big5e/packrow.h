// packrow.h -- packed lists below a row, for the one-size cost rule (every class still to choose has 13 points).
// BIG5D-R (second reading): the class size is the member T and the number of classes the argument m of leaf(); both are 13 and 8 unless the test
// switch PACKANY is set (pair_famw_s.h). With -DPACKCHECK a mix of the free points of every node visited is summed per level (fp[]).
// Included by pair_famw_s.h after LazyList (WBITS = 192, AVX-512 F/DQ/BW/VL, BMI2). It replaces rec2() for the leaves of a node when all short
// classes have one size and the row has at most 118 free points. Same rule, same lists, same candidates: every node of the search of rec2 is
// met exactly once, so the counts per level and the hand-overs are those of rec2.
//
// Row: R \ c has 118 points. A listed set inside it is stored in two words: bits 0..63 and 64..117 its points (in the order of the row's
// points), bits 118..127 its cost. A list keeps the order (cost, mask) of the catalogue. "cost <= c" is one unsigned comparison of the high
// word with (c + 1) 2^54 - 1. Behind the last entry of a list stand 8 words of ones (cost 1023), so a scan needs no length.
// Limits, checked for every row by fits(): 64 .. 118 free points below the row (the shape 3x14 + 8x13 leaves 8 * 13 + 14 = 118), list limit at
// most 1000 (costs 0 .. 1022 fit the field, 1023 is the end mark). A row that does not fit is run by rec2. Every packed set is checked to have
// 13 points and a cost of at most 1000 (needRow); otherwise the program stops with an error.
//
// Rule (as in rec2): a node with A classes left on weight W has x = floor(W / A); x > K: the node is handed to the general solver; else its
// children are the listed sets after the last chosen one, disjoint from the chosen ones, of cost <= x. ("hits" counts children.)
//
// Lists. ML: a list in memory, filled lazily in cost order from its parent list (the row list is filled from the solver's own LazyList).
// Small node: at most 8 candidates, held in two registers (a, b), complete up to position p of the memory list S they come from; F = union of the
// sets chosen since S. A child of a small node is a mask over (a, b). If a child may ask for a higher cost than the list is complete to, the
// list is extended first, by scanning S from p on with F; the first child asks for the most, because x = (W - c) / (A - 1) falls with c.
#pragma once
#include <immintrin.h>
struct PackRow {
  static constexpr int CB = 54; static constexpr u64 M54 = (1ULL << CB) - 1;
  static u64 limOf(int c) { return ((u64)(c + 1) << CB) - 1; }
  static bool fits(int P, int K) { return P >= 64 && P <= 64 + CB && K >= 0 && K <= 1000; }
  struct ML {   // list in memory
    u64 *lo = nullptr, *hi = nullptr; int n = 0, alloc = 0, cap = -1, pos = 0; ML* par = nullptr; u64 fl = 0, fh = 0, Ul = 0, Uh = 0;
    void room(int m) {
      if (__builtin_expect(m + 16 <= alloc, 1)) return;
      const size_t na = ((size_t)max(m + 16, alloc + alloc / 2 + 64) + 7) & ~(size_t)7; u64 *q = (u64*)aligned_alloc(64, na * 16); if (!q) { fprintf(stderr, "packrow: no memory\n"); abort(); }
      u64* qh = q + na; if (n) { memcpy(q, lo, (size_t)n * 8); memcpy(qh, hi, (size_t)n * 8); } free(lo); lo = q; hi = qh; alloc = (int)na; }
    void seal() { _mm512_storeu_si512(hi + n, _mm512_set1_epi64(-1)); }
    ML() = default; ML(const ML&) = delete; ML& operator=(const ML&) = delete; ~ML() { free(lo); }
  };
  ML row, la[8]; LazyList* src = nullptr; int srcDone = 0, K = 0, T = 13; SmallHand* sh = nullptr;   // BIG5D-R: T = points of a class; big5e: sh decides the nodes handed over
  u64 m0 = 0, m1 = 0, m2 = 0; int p0 = 0, p01 = 0; bool ok = false;
  long long hl[9] = {0}, handed = 0, spills = 0;   // hl[k]: k-th classes chosen (k = 1 .. 8)
#ifdef PACKCHECK
  unsigned long long fp[9] = {0};   // BIG5D-R, compare build: fp[k] = sum over the classes counted in hl[k] of fpMix(free points left after that class)
#endif
  static unsigned long long fpMix(const u128& U) {   // BIG5D-R: a 64-bit mix of a set of points
    unsigned long long h = (unsigned long long)U.w[0] * 0x9E3779B97F4A7C15ULL; h ^= ((unsigned long long)U.w[1] + 0x7F4A7C159E3779B9ULL) * 0xC2B2AE3D27D4EB4FULL; h = (h << 31) | (h >> 33);
    h ^= ((unsigned long long)U.w[2] + 0x165667B19E3779F9ULL) * 0xD6E8FEB86659FD93ULL; h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32; return h; }
  void pack(u64 w0, u64 w1, u64 w2, u64& l, u64& h) const { const unsigned __int128 v = (unsigned __int128)_pext_u64(w0, m0) | ((unsigned __int128)_pext_u64(w1, m1) << p0) | ((unsigned __int128)_pext_u64(w2, m2) << p01); l = (u64)v; h = (u64)(v >> 64); }
  u128 unpack(u64 l, u64 h) const { const unsigned __int128 v = ((unsigned __int128)(h & M54) << 64) | l; u128 r = 0; r.w[0] = _pdep_u64((u64)v, m0); r.w[1] = _pdep_u64((u64)(v >> p0), m1); r.w[2] = _pdep_u64((u64)(v >> p01), m2); return r; }
  // a new row: Rc = the free points below it, s = the solver's lazy list of the row (sets disjoint from the row's set, 3 words each)
  void start(LazyList* s, const u128& Rc) {
    m0 = Rc.w[0]; m1 = Rc.w[1]; m2 = Rc.w[2]; p0 = __builtin_popcountll(m0); p01 = p0 + __builtin_popcountll(m1); const int P = p01 + __builtin_popcountll(m2);
    ok = fits(P, K); src = s; srcDone = 0; row.n = 0; row.cap = -1; row.Ul = ~0ULL; row.Uh = !ok || P <= 64 ? 0 : (1ULL << (P - 64)) - 1; }   // BIG5D-R: no shift by 64 or more for a row that does not fit
  void needRow(int c) {
    src->need(c); const int e = src->L.n; row.room(e); const u64 *a = src->L.wd.v[0].data(), *b = src->L.wd.v[1].data(), *g = src->L.wd.v[2].data(); const int* t = src->L.tag.data();
    unsigned bad = 0;
    for (int i = srcDone; i < e; i++) { u64 l, h; pack(a[i], b[i], g[i], l, h); bad |= (unsigned)(__builtin_popcountll(l) + __builtin_popcountll(h)) ^ (unsigned)T; bad |= (unsigned)t[i] > 1000u; row.lo[i] = l; row.hi[i] = h | ((u64)t[i] << CB); }
    if (__builtin_expect(bad, 0)) { fprintf(stderr, "packrow: a set of the row list does not have %d points below the row, or its cost is above 1000: stop\n", T); fflush(stdout); abort(); }
    row.n = srcDone = e; row.cap = c; row.seal(); }
  void need(ML& L, int c) {   // complete L up to cost c
    if (c <= L.cap) return;
    if (&L == &row) { needRow(c); return; }
    ML& S = *L.par; need(S, c); L.room(L.n + (S.n - L.pos));
    const __m512i fl = _mm512_set1_epi64((long long)L.fl), fh = _mm512_set1_epi64((long long)L.fh), vl = _mm512_set1_epi64((long long)limOf(c));
    const u64 *sl = S.lo, *sh = S.hi; u64 *dl = L.lo, *dh = L.hi; int p = L.pos, q = L.n;
    for (;;) {
      const __m512i a = _mm512_loadu_si512(sl + p), b = _mm512_loadu_si512(sh + p); const __mmask8 le = _mm512_cmple_epu64_mask(b, vl);
      const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(a, fl), b, fh, 0xF8); const __mmask8 m = _mm512_mask_testn_epi64_mask(le, t, t);
      _mm512_storeu_si512(dl + q, _mm512_maskz_compress_epi64(m, a)); _mm512_storeu_si512(dh + q, _mm512_maskz_compress_epi64(m, b)); q += __builtin_popcount((unsigned)m);
      if (le != 0xFF) { p += __builtin_popcount((unsigned)le); break; } p += 8; }
    L.pos = p; L.n = q; L.cap = c; L.seal(); }
  // a node the lists cannot decide (free points U, A classes, weight W, every class of cost >= lo) goes to SmallHand: general solver or smallnode.h
  __attribute__((noinline)) bool hand(u64 Ul, u64 Uh, int A, int W, int lo) { handed++; const u64 t0 = __rdtsc(); const bool r = (*sh)(unpack(Ul, Uh), W, T, A, lo, nullptr, K, 0, 0, 0, nullptr, 0); const int k = min(7, 1 + A); hsT[k] += (long long)(__rdtsc() - t0); hsN[k]++; hsY[k] += r; return r; }
  bool sidonRest(u64 Ul, u64 Uh) { const u128 U = unpack(Ul, Uh); return pc(U) == T && isSidon(U); }
  static inline __attribute__((always_inline)) __m512i put(__m512i dst, int n, __m512i v) { return _mm512_mask_expand_epi64(dst, (__mmask8)(0xFFu << n), v); }   // the first entries of v into the lanes n, n + 1, ...
  static u64 low(__m512i v) { return (u64)_mm_cvtsi128_si64(_mm512_castsi512_si128(v)); }

  // a small node as a list in memory (more than 8 candidates): level k = 8 - A
  template <int A> __attribute__((noinline)) bool spill(ML& S, int p, __m512i fl, __m512i fh, __m512i a, __m512i b, int n, int e, int W, int cx) {
    spills++; ML& L = la[8 - A]; L.n = 0; L.room(16); _mm512_storeu_si512(L.lo, a); _mm512_storeu_si512(L.hi, b); L.n = n; L.cap = cx; L.par = &S; L.pos = p;
    L.fl = low(fl); L.fh = low(fh); L.Ul = S.Ul & ~L.fl; L.Uh = S.Uh & ~L.fh; L.seal();
    return mem<A>(L, e, W); }

  // small node: A classes left on weight W; candidates (a, b), n of them, the first e of cost <= W / A (already counted); complete to cost cx = position p of S
  template <int A> __attribute__((noinline)) bool small(ML& S, int p, __m512i fl, __m512i fh, __m512i a, __m512i b, int n, int e, int W, int cx) {
    const __m512i ones = _mm512_set1_epi64(-1), v54 = _mm512_set1_epi64((long long)M54); alignas(64) u64 h[8];
    if constexpr (A == 2) {   // one more class, then the rest must be a Sidon set
      alignas(64) u64 g[8]; _mm512_store_si512(g, a); _mm512_store_si512(h, b); const u64 f0 = low(fl), f1 = low(fh);
      for (int j = 0; j < e; j++) {
#ifdef PACKCHECK
        fp[7] += fpMix(unpack(S.Ul & ~(f0 | g[j]), S.Uh & ~(f1 | (h[j] & M54))));
#endif
        if (sidonRest(S.Ul & ~(f0 | g[j]), S.Uh & ~(f1 | (h[j] & M54)))) return true; }
      return false;
    } else {
      const int c0 = (int)(low(b) >> CB); int x = (W - c0) / (A - 1); const bool over = x > K; if (over) x = K;
      if (x > cx) {
        if (x > S.cap) need(S, x);
        const __m512i vl = _mm512_set1_epi64((long long)limOf(x)); const u64 *sl = S.lo, *sh = S.hi;
        for (;;) {
          const __m512i va = _mm512_loadu_si512(sl + p), vb = _mm512_loadu_si512(sh + p); const __mmask8 le = _mm512_cmple_epu64_mask(vb, vl);
          const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(va, fl), vb, fh, 0xF8); const __mmask8 m = _mm512_mask_testn_epi64_mask(le, t, t); const int q = __builtin_popcount((unsigned)m);
          if (__builtin_expect(n + q > 8, 0)) return spill<A>(S, p, fl, fh, a, b, n, e, W, cx);
          a = put(a, n, _mm512_mask_compress_epi64(ones, m, va)); b = put(b, n, _mm512_mask_compress_epi64(ones, m, vb)); n += q;
          if (le != 0xFF) { p += __builtin_popcount((unsigned)le); break; } p += 8; }
        cx = x; }
      _mm512_store_si512(h, b); unsigned nz = 0; unsigned char mA[8], m1_[8]; int cnt = 0, j = 0;
      if (__builtin_expect(over, 0)) {   // children above the list limit go to the general solver; x falls with j, so they come first
        alignas(64) u64 g[8]; _mm512_store_si512(g, a); const u64 f0 = low(fl), f1 = low(fh);
        for (; j < e && (W - (int)(h[j] >> CB)) / (A - 1) > K; j++) {
#ifdef PACKCHECK
          fp[9 - A] += fpMix(unpack(S.Ul & ~(f0 | g[j]), S.Uh & ~(f1 | (h[j] & M54))));
#endif
          if (hand(S.Ul & ~(f0 | g[j]), S.Uh & ~(f1 | (h[j] & M54)), A - 1, W - (int)(h[j] >> CB), (int)(h[j] >> CB))) return true; } }
#ifdef PACKCHECK
      { alignas(64) u64 gq[8]; _mm512_store_si512(gq, a); const u64 q0 = low(fl), q1 = low(fh); for (int jj = j; jj < e; jj++) fp[9 - A] += fpMix(unpack(S.Ul & ~(q0 | gq[jj]), S.Uh & ~(q1 | (h[jj] & M54)))); }
#endif
      for (; j < e; j++) {
        const __m512i ix = _mm512_set1_epi64(j), za = _mm512_permutexvar_epi64(ix, a), zb = _mm512_and_si512(_mm512_permutexvar_epi64(ix, b), v54);
        const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(a, za), b, zb, 0xF8); const unsigned mm = _mm512_testn_epi64_mask(t, t) & (0xFEu << j) & 0xFFu;
        const unsigned m = _mm512_mask_cmple_epu64_mask((__mmask8)mm, b, _mm512_set1_epi64((long long)limOf((W - (int)(h[j] >> CB)) / (A - 1))));
        mA[j] = (unsigned char)mm; m1_[j] = (unsigned char)m; cnt += __builtin_popcount(m); nz |= (unsigned)(m != 0) << j; }
      hl[10 - A] += cnt;
      for (; nz; nz &= nz - 1) {
        const int i = __builtin_ctz(nz); const __m512i ix = _mm512_set1_epi64(i), za = _mm512_permutexvar_epi64(ix, a), zb = _mm512_and_si512(_mm512_permutexvar_epi64(ix, b), v54); const __mmask8 mm = mA[i];
        if (small<A - 1>(S, p, _mm512_or_si512(fl, za), _mm512_or_si512(fh, zb), _mm512_mask_compress_epi64(ones, mm, a), _mm512_mask_compress_epi64(ones, mm, b), __builtin_popcount((unsigned)mm), __builtin_popcount((unsigned)m1_[i]), W - (int)(h[i] >> CB), cx)) return true; }
      return false; }
  }

  // node with its list in memory: A classes left on weight W, the first e entries of L have cost <= W / A (already counted)
  template <int A> __attribute__((noinline)) bool mem(ML& L, int e, int W) {
    if constexpr (A == 2) { for (int i = 0; i < e; i++) {
#ifdef PACKCHECK
        fp[7] += fpMix(unpack(L.Ul & ~L.lo[i], L.Uh & ~(L.hi[i] & M54)));
#endif
        if (sidonRest(L.Ul & ~L.lo[i], L.Uh & ~(L.hi[i] & M54))) return true; } return false; }
    else {
      const __m512i ones = _mm512_set1_epi64(-1); need(L, min(K, (W - (int)(L.hi[0] >> CB)) / (A - 1)));
      for (int i = 0; i < e; i++) {
        const u64 zl = L.lo[i], zr = L.hi[i], zh = zr & M54; const int W1 = W - (int)(zr >> CB), x1 = W1 / (A - 1);
#ifdef PACKCHECK
        fp[9 - A] += fpMix(unpack(L.Ul & ~zl, L.Uh & ~zh));
#endif
        if (__builtin_expect(x1 > K, 0)) { if (hand(L.Ul & ~zl, L.Uh & ~zh, A - 1, W1, (int)(zr >> CB))) return true; continue; }
        const __m512i fl = _mm512_set1_epi64((long long)zl), fh = _mm512_set1_epi64((long long)zh), vl = _mm512_set1_epi64((long long)limOf(x1)); const u64 *sl = L.lo, *sh = L.hi;
        __m512i a = ones, b = ones; int p = i + 1, n = 0; bool big = false;
        for (;;) {
          const __m512i va = _mm512_loadu_si512(sl + p), vb = _mm512_loadu_si512(sh + p); const __mmask8 le = _mm512_cmple_epu64_mask(vb, vl);
          const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(va, fl), vb, fh, 0xF8); const __mmask8 m = _mm512_mask_testn_epi64_mask(le, t, t); const int q = __builtin_popcount((unsigned)m);
          if (__builtin_expect(n + q > 8, 0)) { big = true; break; }
          a = put(a, n, _mm512_mask_compress_epi64(ones, m, va)); b = put(b, n, _mm512_mask_compress_epi64(ones, m, vb)); n += q;
          if (le != 0xFF) { p += __builtin_popcount((unsigned)le); break; } p += 8; }
        if (big) {   // more than 8 children: the child's list goes to memory
          ML& M = la[9 - A]; M.n = 0; M.cap = -1; M.par = &L; M.pos = i + 1; M.fl = zl; M.fh = zh; M.Ul = L.Ul & ~zl; M.Uh = L.Uh & ~zh; need(M, x1); hl[10 - A] += M.n;
          if (mem<A - 1>(M, M.n, W1)) return true;
          continue; }
        if (!n) continue;
        hl[10 - A] += n;
        if (small<A - 1>(L, p, fl, fh, a, b, n, n, W1, x1)) return true; }
      return false; }
  }
  // the leaf R \ (c u d) with 8 classes of 13 points: d = the second set of the pair, W = weight of the leaf
  // BIG5D-R: m = number of classes, 8 on the top shape; 2 .. 7 only with the test switch PACKANY. The counts of a leaf with m classes stand in
  // hl[9 - m] .. hl[7] (hl[k] = children of the nodes with 9 - k classes left), so for m = 8 nothing changes. The first list is la[0] for every m;
  // mem<m> then writes la[9 - m] and deeper lists, as it does below a node with m classes left on the top shape.
  bool leaf(const u128& d, int W, int m = 8) {
    const int x = W / m; u64 dl, dh; pack(d.w[0], d.w[1], d.w[2], dl, dh);
    if (x > K) return hand(row.Ul & ~dl, row.Uh & ~dh, m, W, 0);
    ML& L = la[0]; L.n = 0; L.cap = -1; L.par = &row; L.pos = 0; L.fl = dl; L.fh = dh; L.Ul = row.Ul & ~dl; L.Uh = row.Uh & ~dh; need(L, x); hl[9 - m] += L.n;
    if (!L.n) return false;
    if (m == 8) return mem<8>(L, L.n, W);
    switch (m) { case 7: return mem<7>(L, L.n, W); case 6: return mem<6>(L, L.n, W); case 5: return mem<5>(L, L.n, W); case 4: return mem<4>(L, L.n, W); case 3: return mem<3>(L, L.n, W); case 2: return mem<2>(L, L.n, W); }
    fprintf(stderr, "packrow: leaf with %d classes\n", m); abort(); }
};
