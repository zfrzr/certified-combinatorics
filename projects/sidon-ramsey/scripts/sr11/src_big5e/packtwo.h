// packtwo.h (big5e, --limits free) -- the two-size cost rule with freely chosen limits, on packed lists.
//
// A leaf U is to be split into a classes of tA points and b classes of tB points (Sidon sets). A = all Sidon tA-sets of cost <= KA, B = all Sidon tB-sets of cost
// <= KB, each in the order of cost. A set inside the free points of the root (at most 118) is stored in two words: 118 point bits, then 10 bits of cost (bits
// 54..63 of the high word), as in packrow.h.
//
// Node: free points U, W = cost of U, a and b classes left; list A = the listed tA-sets inside U that come after the tA-sets already used (or after the position fixed
// by a branch B above), list B likewise. al(i) = cost of entry i of A, KA + 1 behind the last entry; be(j) likewise with KB.
// Rule. For any i, j with a al(i) + b be(j) > W, every split of U uses one of the first i entries of A as its first tA-class in list order, or it uses none of
// them and one of the first j entries of B as its first tB-class. (Otherwise every tA-class costs at least al(i) and every tB-class at least be(j): too much in sum.)
// Children: the first i entries of A (list A of the child: the later entries; list B: all entries), the first j entries of B (list A: from entry i on; list B: the
// later ones). Such i, j exist iff a (KA + 1) + b (KB + 1) > W; a node without them is handed over whole.
// Today's rule (--limits max) is the choice "as many entries of A as the least possible cost of B allows"; any other choice is as complete.
// Choice made here: if at most M0 entries of A are enough without any of B (j = 0), they are taken. Otherwise, from (0, 0), as long as a al(i) + b be(j) <= W, one more
// entry is taken from the list whose next entries (H in A, HB in B) raise the sum more per entry, counted only up to the sum needed (ties: A; a list that is used up is
// not chosen); at the end the last entries of A, then of B, that are not needed are dropped.
// Dead nodes: if a al(0) + b be(0) > W, the rule takes i = j = 0: no children, no split. enter() sees this from the parent's lists before the node is made.
// Lists are filled on demand: a value al(i) is computed only as far as needed to know that it exceeds a limit. A list B that is only asked for its first entry is not
// made at all; the next node searches the list above it, with the points of both. The counts do not depend on any of this.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <algorithm>
struct PackTwo {
  typedef uint64_t u64;
  static constexpr int CB = 54; static constexpr u64 M54 = (1ULL << CB) - 1;
  struct ML {
    u64 *lo = nullptr, *hi = nullptr; int n = 0, alloc = 0, pos = 0, K = 0, nx = 0; ML* par = nullptr;   // nx: a lower bound for the cost of every entry that is not in memory yet
    u64 fl = 0, fh = 0; int e0 = -1; bool solid = true;   // e0: cost of entry 0 if it is known before the list is made; solid: always made before it is searched (see enter())
    // root lists only: entries come from outside through fill(ctx, list, cost): completes the list up to that cost; cap = cost up to which it is complete
    void* ctx = nullptr; void (*fill)(void*, ML&, int) = nullptr; int cap = 0;
    __attribute__((noinline)) void grow(int m) { const size_t na = ((size_t)std::max(m + 32, alloc + alloc / 2 + 64) + 7) & ~(size_t)7; u64* q = (u64*)aligned_alloc(64, na * 16); if (!q) { fprintf(stderr, "packtwo: no memory\n"); abort(); } u64* qh = q + na; if (n) { memcpy(q, lo, (size_t)n * 8); memcpy(qh, hi, (size_t)n * 8); } free(lo); lo = q; hi = qh; alloc = (int)na; }
    void room(int m) { if (__builtin_expect(m + 16 > alloc, 0)) grow(m); }
    int tag(int i) const { return (int)(hi[i] >> CB); }
    ML() = default; ML(const ML&) = delete; ML& operator=(const ML&) = delete; ~ML() { free(lo); }
    void child(ML* p, int from, u64 zl, u64 zh) { par = p; K = p->K; pos = from; n = 0; nx = 0; fl = zl; fh = zh; e0 = -1; solid = true; if (!alloc) grow(0); _mm512_storeu_si512(hi, _mm512_set1_epi64(-1)); }   // the words of ones behind the last entry are always there
    void seal() { room(n); _mm512_storeu_si512(hi + n, _mm512_set1_epi64(-1)); _mm512_storeu_si512(lo + n, _mm512_set1_epi64(-1)); }   // root lists: after every fill
  };
    static constexpr int RA = 48;   // entries of the parent read at a time, at least
  static u64 limOf(int c) { return ((u64)(c + 1) << CB) - 1; }
  // Cost of entry i >= L.n of L. If it exceeds lim, any value above lim that is a lower bound for it (at most K + 1). Reads the parent list from position pos on, eight
  // entries at a time, up to the piece with entry i or to the first entry of cost above lim. Behind the last entry of a list stand words of ones (cost 1023).
  static __attribute__((noinline)) int atSlow(ML& L, int i, int lim) {
    if (lim > L.K) lim = L.K;
    if (!L.par) { while (i >= L.n) { if (L.cap >= lim) return L.nx = L.cap + 1; L.fill(L.ctx, L, std::min(lim, L.cap + 4)); } return L.tag(i); }
    ML& S = *L.par; const __m512i ones = _mm512_set1_epi64(-1), fl = _mm512_set1_epi64((long long)L.fl), fh = _mm512_set1_epi64((long long)L.fh), vl = _mm512_set1_epi64((long long)limOf(lim));
    for (;;) {
      if (L.pos >= S.n) { const int old = S.n, f = atSlow(S, old, lim); if (S.n == old) return L.nx = f; }   // no more entry of cost <= lim: f > lim
      L.room(L.n + (S.n - L.pos)); const u64 *sl = S.lo, *sh = S.hi; u64 *dl = L.lo, *dh = L.hi; int p = L.pos, q = L.n; const int pe = p + RA;
      for (;;) {
        const __m512i a = _mm512_loadu_si512(sl + p), b = _mm512_loadu_si512(sh + p); const __mmask8 le = _mm512_cmple_epu64_mask(b, vl);
        const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(a, fl), b, fh, 0xF8); const __mmask8 m = _mm512_mask_testn_epi64_mask(le, t, t);
        _mm512_storeu_si512(dl + q, _mm512_mask_compress_epi64(ones, m, a)); _mm512_storeu_si512(dh + q, _mm512_mask_compress_epi64(ones, m, b)); q += __builtin_popcount((unsigned)m);
        if (le != 0xFF) { p += __builtin_popcount((unsigned)le); break; } p += 8; if (q > i && p >= pe) break; }
      _mm512_storeu_si512(dh + q, ones); L.pos = p; L.n = q; if (q > i) return L.tag(i);
      if (p < S.n) return L.nx = S.tag(p); } }
  // The first entry of S at place p or later that avoids the points z and costs at most lim; -1 if there is none. Only entries in memory.
  static inline __attribute__((always_inline)) int first(const ML& S, int p, u64 zl, u64 zh, int lim) {
    const __m512i fl = _mm512_set1_epi64((long long)zl), fh = _mm512_set1_epi64((long long)zh), vl = _mm512_set1_epi64((long long)limOf(lim)); const u64 *sl = S.lo, *sh = S.hi;
    for (;; p += 8) { const __m512i b = _mm512_loadu_si512(sh + p); const __mmask8 le = _mm512_cmple_epu64_mask(b, vl); const __m512i t = _mm512_ternarylogic_epi64(_mm512_and_si512(_mm512_loadu_si512(sl + p), fl), b, fh, 0xF8);
      const unsigned m = _mm512_mask_testn_epi64_mask(le, t, t); if (m) return p + __builtin_ctz(m); if (le != 0xFF) return -1; } }
  static inline int at(ML& L, int i, int lim) { return i < L.n ? L.tag(i) : i == 0 && L.e0 >= 0 ? L.e0 : L.nx > lim ? L.nx : atSlow(L, i, lim); }
  // The same for the whole list (lim <= S.K): reads on from the parent list as far as needed. p <= S.n.
  static inline int seek(ML& S, int p, u64 zl, u64 zh, int lim) {
    for (;;) { const int q = first(S, p, zl, zh, lim); if (q >= 0) return q; const int old = S.n; if ((old && S.tag(old - 1) > lim) || S.nx > lim || atSlow(S, old, lim) > lim) return -1; p = std::max(p, old); } }

  int KA = 0, KB = 0, tA = 13, tB = 12, H = 8, HB = 8, M0 = 16, TB = 8;   // how many entries ahead the choice of the limits looks in A and in B; M0: if at most so many entries of A are enough without any of B, they are taken; TB: a node with so many children makes its list B
  ML la[12], lb[12]; long long hitA = 0, hitB = 0, handed = 0, handN[12] = {0};
  // nodes that the lists cannot decide, and the last class: supplied by the user of this file
  void* host = nullptr; bool (*handFn)(void*, u64, u64, int, int, int, ML*, ML*) = nullptr; bool (*lastFn)(void*, u64, u64, int) = nullptr;   // hand: (U, W, a, b, A, B); last: is U a Sidon set of this size?

#ifdef PTSUM
  // compare builds only: a sum over all chosen entries of a hash of the free points left after them. ptw[q]: the random word of the point at position q (the same for a point of [n] in every
  // program), so the sum does not depend on the packing. The replay program forms the same sum.
  u64 ptw[128] = {0}, ptSum = 0;
  static u64 word(int point) { u64 z = (u64)(point + 1) * 0x9E3779B97F4A7C15ULL; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
  static u64 last(u64 z) { z = (z ^ (z >> 33)) * 0xFF51AFD7ED558CCDULL; return z ^ (z >> 29); }
  u64 over(u64 l, u64 h) const { u64 t = 0; for (; l; l &= l - 1) t += ptw[__builtin_ctzll(l)]; for (; h; h &= h - 1) t += ptw[64 + __builtin_ctzll(h)]; return t; }
  void chosen(u64 Ul, u64 Uh, const ML* L, int e) { const u64 u = over(Ul, Uh); for (int i = 0; i < e; i++) ptSum += last(u - over(L->lo[i], L->hi[i] & M54)); }
#endif
  // The node with free points U, cost W, a and b classes left (a + b >= 2), whose lists are the entries of A from place pa on and of B from place pb on that avoid the points z;
  // be0: a lower bound for the cost of every tB-class. A node that is not handed over and has no pair of entries with a al(0) + b be(0) <= W is dead: the rule would try nothing there.
  // This is seen here without making its lists. pa and pb move to the first entry that avoids z.
  // A list that has not been made (nothing in memory, not solid) is not made for this: its parent list is searched with the points of both (through()).
  static inline void through(ML*& L, int& p, u64& zl, u64& zh) { if (!L->solid && !L->n) { zl |= L->fl; zh |= L->fh; p = L->pos; L = L->par; } }
  inline bool enter(int k, u64 Ul, u64 Uh, int W, int a, int b, ML* A, int pa, ML* B, int pb, u64 zl, u64 zh, int be0) {
    u64 al = zl, ah = zh, bl = zl, bh = zh; int ea = -1, eb = -1; if (a) through(A, pa, al, ah); if (b) through(B, pb, bl, bh);
    if (a * (KA + 1) + b * (KB + 1) > W) { int lim = W; const int rest = W - b * be0; if (rest < 0) return false;
      if (a) { lim = rest / a; if (lim <= KA) { pa = seek(*A, pa, al, ah, lim); if (pa < 0) return false; ea = A->tag(pa); lim = W - a * ea; } else lim = W; }
      if (b && lim / b <= KB) { pb = seek(*B, pb, bl, bh, lim / b); if (pb < 0) return false; eb = B->tag(pb); } }
    if (a) { la[k].child(A, pa, al, ah); la[k].e0 = ea; la[k].solid = false; } if (b) { lb[k].child(B, pb, bl, bh); lb[k].e0 = eb; lb[k].solid = false; }
    return node(k, Ul, Uh, W, a, b, a ? &la[k] : nullptr, b ? &lb[k] : nullptr, be0); }
  // a, b >= 0, a + b >= 2; A = nullptr iff a = 0, B = nullptr iff b = 0; be0: a lower bound for the cost of every tB-class
  bool node(int k, u64 Ul, u64 Uh, int W, int a, int b, ML* A, ML* B, int be0) {
    const int n = a + b;
    if (__builtin_expect(a * (KA + 1) + b * (KB + 1) <= W, 0)) { handed++; handN[n]++; return handFn(host, Ul, Uh, W, a, b, A, B); }
    int i = 0, j = 0, b0 = 0;
    if (!b) { const int L = W / a; while (at(*A, i, L) <= L) i++; }
    else if (!a) { const int L = W / b; while (at(*B, j, L) <= L) j++; }
    else {
      int ai = at(*A, 0, (W - b * be0) / a); if (a * ai + b * be0 > W) return false; int bj = at(*B, 0, (W - a * ai) / b); b0 = bj;
      const int a0 = ai; while (i < M0 && a * ai + b * bj <= W && ai <= KA) { i++; ai = at(*A, i, (W - b * bj) / a); }
      if (a * ai + b * bj <= W) { i = 0; ai = a0;   // not enough: choose from both lists
      while (a * ai + b * bj <= W) {   // both values are exact here
        const int LA = (W - b * bj) / a + 1, LB = (W - a * ai) / b + 1; bool tA_;
        if (ai > KA) tA_ = false; else if (bj > KB) tA_ = true;
        else { const int gA = a * (std::min(at(*A, i + H, LA - 1), LA) - ai), gB = b * (std::min(at(*B, j + HB, LB - 1), LB) - bj); tA_ = gA * HB >= gB * H; }
        if (tA_) { i++; ai = at(*A, i, (W - b * bj) / a); } else { j++; bj = at(*B, j, (W - a * ai) / b); } }
      while (i > 0 && a * A->tag(i - 1) + b * at(*B, j, (W - a * A->tag(i - 1)) / b) > W) i--;
      while (j > 0 && a * at(*A, i, (W - b * B->tag(j - 1)) / a) + b * B->tag(j - 1) > W) j--; }
      if (i >= TB && !B->n && !B->solid) atSlow(*B, 0, (W - a * a0) / b); }   // many children: make the list once
#ifdef PTSUM
    if (i) chosen(Ul, Uh, A, i); if (j) chosen(Ul, Uh, B, j);
#endif
    const int bb = std::max(be0, b0); hitA += i; hitB += j;
    if (n == 2) {
      for (int e = 0; e < i; e++) if (lastFn(host, Ul & ~A->lo[e], Uh & ~(A->hi[e] & M54), b ? tB : tA)) return true;
      for (int e = 0; e < j; e++) if (lastFn(host, Ul & ~B->lo[e], Uh & ~(B->hi[e] & M54), a ? tA : tB)) return true;
      return false; }
    for (int e = 0; e < i; e++) { const u64 zl = A->lo[e], zr = A->hi[e], zh = zr & M54;
      if (enter(k + 1, Ul & ~zl, Uh & ~zh, W - (int)(zr >> CB), a - 1, b, A, e + 1, B, 0, zl, zh, bb)) return true; }
    for (int e = 0; e < j; e++) { const u64 zl = B->lo[e], zr = B->hi[e], zh = zr & M54; const int c = (int)(zr >> CB);
      if (enter(k + 1, Ul & ~zl, Uh & ~zh, W - c, a, b - 1, A, i, B, e + 1, zl, zh, c)) return true; }
    return false; }
};
