#include <set>
// pack_v3.cpp -- packing + leaf solver for Sidon partitions of [n] into k classes (v3).
//
// Same model, branching order and task numbering as pack_v2.cpp (see README.md): full classes (size M)
// are chosen as whole sets in key order (span, mask); short classes are decided at the leaves.
// What is new (all measured in README "v3"):
//   * leaf engine: the class containing q = min R is enumerated from a precomputed table of ALL t-mark
//     Golomb rulers (mktab), bucketed by (length, 2nd mark, 2nd-to-last mark), i.e. a subset scan
//     instead of a DFS; lengths beyond the table fall back to a two-ended bitset DFS. The last class is
//     a direct Sidon check.
//   * the last NF <= 5 (--cliquenf; 4 until 2026-12-21) full classes are enumerated directly as NF-cliques of the
//     "disjoint and later in key order" graph on the live list (<= 32768 candidates), with lazily computed
//     bitset adjacency rows and the P3 span budget at every level; nodes with NF <= 2 skip the prunes.
//   * prunes P2/P5/P3/D-size computed in one pass over the live candidates (same decisions as v2).
//   * table index: a 256 KB bitmap of non-empty buckets per table (97% of bucket lookups in dense leaves
//     hit empty buckets; each lookup is a cache miss in the 16 MB offset array).
//   * leaves with >= 4 short classes (--semin d, default 4): LS = min-first cover over per-leaf lists of
//     Sidon t-subsets grouped by (minimum, t), built lazily, with one bitset row per point of R; a node's
//     candidates are one AND-NOT pass over its covered points' rows (no table lookups below the first
//     visit of a group). --tabmax N: per maximum b, use the DFS instead of a table scan longer than N.
//   * --weights a1,a2,..: tent weights w(x) = max(a-x, 0, x-(n+1-a)); leaves (and clique levels) whose
//     uncovered weight lies outside [min, max] total weight of the short classes are cut (sound: the
//     min / max weight of a Sidon t-subset of [n] is taken over the whole t-table).
//   * at clique depth 2 with <= 64 candidates the pairs are tested directly (--nopairdirect to disable).
//   * threads: tasks are claimed dynamically; the ruler tables are mmapped (shared between processes).
// Task / subtask ids are identical to pack_v2 (same root and task-node logic), so v2 logs can be resumed.
//
// usage: pack_v3 n k [--profile i] [--split 1] [--sub2] [--subpart r m] [--part i --nparts m] [--tasks a b]
//                    [--log FILE] [--resume FILE]... [--sol FILE] [--threads T] [--tabdir DIR] [--leafsplit M]
//                    [--rulerdir DIR] [--norefl] [--leafskip] [--dump FILE] [--dumpstride S] [--notab] [--semin d] [--tabmax N]
//                    [--cliquenf NF] [--cliquemax m] [--prenf NF] [--weights a1,..] [--nopairdirect] [--trace FILE]
//                    [--fep 0|1|2] [--look 0|1|2] [--looknode 0|1] [--small N] [--sflast 0|1]
//                    [--cost K] [--costlong FILE]  (cost-ordered leaf rule for profiles with one short size, see leaf_cost.h; not with --share*)
//                    [--lp L] [--lpmin a b]   (only when built with -DUSE_HIGHS, see README "LP filter")
// --trace FILE: write the packing tree of every task (and the root of every profile) in DFS preorder to
//   FILE for the independent checker ../trace/check_trace.cpp (format: ../trace/README.md). Needs
//   --split 1, no --resume, no --weights and no --lp (weight and LP cuts prune clique subtrees the checker
//   does not replicate); does not change the search. Off by default.
// tables: DIR/tab<t>_L<L>.bin from `mktab t L` (largest L found is used; lengths above L use the DFS).
// LEAFBENCH=file pack_v3 n k : time the leaf solver on dumped leaves (--dump format); PERLINE=1 prints answers.
#include <bits/stdc++.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <immintrin.h>
#ifdef USE_HIGHS
#include "Highs.h"
#endif
using namespace std;
#include "wideset.h"
#ifdef WSTOCK
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;
static inline u128 B(int i) { return (unsigned)i < 128u ? (u128)1 << i : (u128)0; }           // single point; out of range -> empty (no UB)
static u128 BTAB[128]; static struct BTabInit { BTabInit() { for (int i = 0; i < 128; i++) BTAB[i] = (u128)1 << i; } } bTabInit;
static inline u128 Bt(int i) { return BTAB[i]; }   // B(i) for 0 <= i <= 127 from a table (hot loops of the clique levels)
static inline u128 LOW(int i) { return i <= 0 ? (u128)0 : i >= 128 ? ~(u128)0 : ((u128)1 << i) - 1; }   // points < i
#endif
static unsigned long long epoch0 = 0;   // --epoch0 x: start value of the per-leaf epoch counters (test hook, see test_epoch.sh)
#ifdef WSTOCK
static inline int pc(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }
static inline int ctz128(u128 x) { u64 lo = (u64)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(x >> 64)); }
static inline int top128(u128 x) { u64 hi = (u64)(x >> 64); return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((u64)x); }
static const int GOL[] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127};
#else
static const int GOL[] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151, 177, 199, 216, 246, 283};
#endif
static int maxSidon(int len) { if (len <= 0) return 0; int m = 0; while (m + 1 <= GOLMAX && GOL[m + 1] <= len - 1) m++; return m; }

static bool isSidon(u128 S) {
  int m[WB], c = 0; for (u128 y = S; y; y &= y - 1) m[c++] = ctz128(y);
  u128 D = 0;
  for (int i = 1; i < c; i++) { u128 ND = 0; for (int j = 0; j < i; j++) ND |= B(m[i] - m[j]); if ((D & ND) || pc(ND) != i) return false; D |= ND; }
  return true;
}

// ---------------- ruler tables (mmap) ----------------
static string wStr = "none"; static bool useIdx2 = true; static int idxLevel = 1;   // --idx L (1 or 2): index inside compact buckets; --noidx: plain scan
struct RulerTab {
  int K = 0, Lmax = -1; u64 count = 0; const u64* off = nullptr; const unsigned char* masks = nullptr;
  vector<u128> ne, ne1;   // ne[L*128+m1]: 2nd-to-last marks with a non-empty bucket; ne1[L]: such m1
  static size_t key(int L, int m1, int m2) { return ((size_t)L * 128 + m1) * 128 + m2; }
  bool open(const string& fn) {
    int fd = ::open(fn.c_str(), O_RDONLY); if (fd < 0) return false;
    struct stat st; fstat(fd, &st);
    void* p = mmap(nullptr, st.st_size, PROT_READ, MAP_SHARED, fd, 0); close(fd);
    if (p == MAP_FAILED) return false;
    const u64* h = (const u64*)p;
    if (h[0] != 0x5349444f4e544142ULL && h[0] != 0x5349444f4e544243ULL) return false;
    cmp = h[0] == 0x5349444f4e544243ULL;
    K = (int)h[1]; Lmax = (int)h[2]; count = h[3];
    off = h + 4; masks = (const unsigned char*)(off + (size_t)128 * 128 * 128 + 1); ent = (const u64*)masks;
    if ((size_t)st.st_size != 32 + 8 * ((size_t)128 * 128 * 128 + 1) + (cmp ? 8 : 16) * count) { K = 0; return false; }
    ne.assign(128 * 128, 0); ne1.assign(128, 0);
    for (int L = 0; L < 128; L++) for (int a = 0; a < 128; a++) for (int c = 0; c < 128; c++) { size_t kk = key(L, a, c); if (off[kk + 1] > off[kk]) { ne[L * 128 + a] |= (u128)1 << c; ne1[L] |= (u128)1 << a; } }
    if (cmp && K >= 6 && useIdx2) buildIdx2();   // BIG5B: in every build (was: only with AVX512-VBMI)
    return true;
  }
  inline u128 at(u64 i) const { u128 m; TABMASK(m, masks + 16 * i); return m; }
  // compact tables (tabc): entry = K-4 interior marks, one byte each; key gives 0, m1, m_{K-2}, L
  bool cmp = false; const u64* ent = nullptr;
  // two-level index of compact buckets (K >= 6): inside a bucket the entries are sorted by (a, b) = their first
  // two interior marks; ma = a values present; per a-run, mb = b values present; r3 = start of each (a, b) run
  // (global order, so a run ends where the next starts; sentinel = count).
  bool idx2 = false; vector<int> bid; vector<u128> ma, mb; vector<int> aBeg, bBeg; vector<u32> r3, aS;
  void buildIdx2() {
    bid.assign((size_t)128 * 128 * 128, -1);
    for (size_t kk = 0; kk < (size_t)128 * 128 * 128; kk++) {
      u64 lo = off[kk], hi = off[kk + 1]; if (lo == hi) continue;
      bid[kk] = ma.size(); ma.push_back(0); aBeg.push_back(mb.size());
      int la = -1, lb = -1;
      for (u64 i = lo; i < hi; i++) {
        int a = ent[i] & 255, b = (ent[i] >> 8) & 255;
        if (a != la) { ma.back() |= (u128)1 << a; mb.push_back(0); bBeg.push_back(r3.size()); la = a; lb = -1; }
        if (b != lb) { mb.back() |= (u128)1 << b; r3.push_back((u32)i); lb = b; }
      }
    }
    r3.push_back((u32)count); bBeg.push_back(r3.size() - 1); idx2 = true;
    aS.resize(bBeg.size()); for (size_t j = 0; j < bBeg.size(); j++) aS[j] = r3[bBeg[j]];   // a-run starts (+ sentinel)
  }
  inline u128 fromEnt(u64 e, int L, int m1, int m2) const { u128 m = (u128)1 | ((u128)1 << m1) | ((u128)1 << m2) | ((u128)1 << L); for (int j = 0; j < K - 4; j++) m |= (u128)1 << ((e >> (8 * j)) & 127); return m; }
  template <class F> void forEach(F f) const {     // every ruler as a mask
    for (size_t kk = 0; kk < (size_t)128 * 128 * 128; kk++) { u64 lo = off[kk], hi = off[kk + 1]; if (lo == hi) continue;
      int L = kk >> 14, a = (kk >> 7) & 127, c = kk & 127;
      for (u64 i = lo; i < hi; i++) f(cmp ? fromEnt(ent[i], L, a, c) : at(i)); }
  }
};
static RulerTab tabs[16]; static void openTab(int t);
#ifndef __AVX512VBMI__
// BIG5B: the test of compact table entries in a build without AVX512-VBMI. An entry is 8 bytes: nin interior marks, then padding. It fits iff
// inR[byte j] != 0 for every j < nin, where inR[x] = 0xFF iff x < 128 and x is in R. run() calls f(i) for the fitting entries i of [s0, s1) in
// increasing order and returns true as soon as f does. With AVX2 four entries are tested at a time: bit x of the 16-byte map of R is looked up
// with two byte shuffles (the map byte x >> 3, the bit 1 << (x & 7)); a byte >= 128 never fits, as in the table inR; the padding bytes are not
// tested, as in the plain loop, which also does the last 0..3 entries of a range.
struct TabScan4 {
  const unsigned char* inR = nullptr; int nin = 0;
#ifdef __AVX2__
  __m256i bm, pad;
#endif
  inline void init(const unsigned char* inR_, int nin_) {
    inR = inR_; nin = nin_;
#ifdef __AVX2__
    alignas(16) unsigned char b[16];
    for (int q = 0; q < 4; q++) { const unsigned m = (unsigned)_mm256_movemask_epi8(_mm256_loadu_si256((const __m256i*)(inR + 32 * q))); memcpy(b + 4 * q, &m, 4); }
    bm = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i*)b));
    pad = _mm256_set1_epi64x(nin >= 8 ? 0LL : (long long)(~0ULL << (8 * nin)));
#endif
  }
  template <class F> inline bool run(const u64* ent, u64 s0, u64 s1, F&& f) const {
    u64 i = s0;
#ifdef __AVX2__
    const __m256i m0F = _mm256_set1_epi8(0x0F), m07 = _mm256_set1_epi8(0x07), m80 = _mm256_set1_epi8((char)0x80), ones = _mm256_set1_epi8((char)0xFF);
    const __m256i bit = _mm256_setr_epi8(1, 2, 4, 8, 16, 32, 64, (char)128, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 16, 32, 64, (char)128, 0, 0, 0, 0, 0, 0, 0, 0);
    for (; i + 4 <= s1; i += 4) {
      const __m256i v = _mm256_loadu_si256((const __m256i*)(ent + i));
      const __m256i by = _mm256_shuffle_epi8(bm, _mm256_or_si256(_mm256_and_si256(_mm256_srli_epi16(v, 3), m0F), _mm256_and_si256(v, m80)));
      const __m256i bt = _mm256_shuffle_epi8(bit, _mm256_and_si256(v, m07));
      const __m256i ok = _mm256_or_si256(_mm256_cmpeq_epi8(_mm256_and_si256(by, bt), bt), pad);
      for (unsigned k = (unsigned)_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(ok, ones))); k; k &= k - 1) if (f(i + __builtin_ctz(k))) return true;
    }
#endif
    for (; i < s1; i++) { const u64 e = ent[i]; unsigned char ok = 1; for (int j = 0; j < nin; j++) ok &= inR[(e >> (8 * j)) & 255]; if (ok && f(i)) return true; }
    return false;
  }
};
#endif
static int lpLevels = 0, lpMin2 = 0, lpMin1 = 0;   // --lpmin a b: LP only if the node has >= a (2 left) / >= b (1 left) candidates   // --lp L: bit 1 = LP filter at clique nodes with 2 full classes left, bit 2 = with 1 left
static bool useTab = true, useCmp = true; static int seMin = 4; static int sfMin = 2; static int sfLast = 0; static long long sfCap = 1000000000;   // --sf m (0 = off), --sflast 0|1, --sfcap N: shortest-first leaf engine
// point-weight bounds: KW weight vectors w_k (w(x) = max(a-x, 0, x-(n+1-a)) for parameters a), and the
// min / max total weight of the short classes (sum over the profile's short classes of the min / max
// weight of a Sidon t-subset of [n], from the ruler tables)
static int KW = 0; static vector<int> wParams; static int wv[4][WB]; static long long shortMinW[4], shortMaxW[4]; static long long tabMaxTests = 0;

// ---------------- problem ----------------
static int n, k, M, d, T[16], sumT;
static u128 ALL;
static vector<u128> S0;
static bool useRefl = true, leafSkip = false; static bool share3 = false, share2 = false, share1 = false;
// --loc CAP (a = 45 tent weight, profile 1^d with t = 12 only, prototype): pool = all Sidon t-subsets of [n] with weight <= CAP
static int locCap = -1, locMode = 0; static bool locReady = false; static int wv45[WB]; static vector<pair<int, u128>> locPool; static atomic<long long> locCutLeaves{0}, locCutPairs{0};
static inline int wOf(u128 s) { int w = 0; for (u128 y = s; y; y &= y - 1) w += wv45[ctz128(y)]; return w; }
// lower bound on the total weight of d pairwise disjoint Sidon t-subsets of U (peeling bound: each peeled hub point lies in
// at most one class; sets outside the pool weigh >= CAP + 1)
static thread_local vector<pair<int, u128>> locRec; static thread_local bool locUseRec = false;   // pool sets inside the clique record's R0
static int locFloor(u128 U, int dd) {
  static thread_local vector<pair<int, u128>> L, L2; L.clear();
  for (auto& p : (locUseRec ? locRec : locPool)) if (!(p.second & ~U)) L.push_back(p);
  int W = 0;
  for (int j = 0; j < dd; j++) {
    if (L.empty()) { W += (dd - j) * (locCap + 1); break; }
    W += L[0].first; if (j == dd - 1) break;
    u128 Bs = L[0].second; int bp = -1; size_t bk = 0;
    for (u128 y = Bs; y; y &= y - 1) { int pp = ctz128(y); size_t k = 0; while (k < L.size() && (L[k].second & B(pp))) k++; if (bp < 0 || k > bk) { bk = k; bp = pp; } }
    L2.clear(); for (auto& p : L) if (!(p.second & B(bp))) L2.push_back(p); L.swap(L2);
  }
  return W;
}
static bool locOk() { if (locCap < 0 || !locReady || d < 1) return false; for (int j = 0; j < d; j++) if (T[j] != 12) return false; return true; }
static int costK = -1;   // --cost K, see leaf_cost.h
static bool shareOk() { if (costK >= 0) return false; if (!share3 || leafSkip || d < 2) return false; for (int j = 1; j < d; j++) if (T[j] != T[0]) return false; return T[0] >= 4 && sfMin > 0 && d >= sfMin; }
static u128 reflect(u128 s) { u128 r = 0; for (u128 y = s; y; y &= y - 1) r |= B(RSUM - ctz128(y)); return r; }

// ---------------- leaf solver ----------------
// Decides whether R splits into Sidon sets with the size multiset cnt[] (sizes sum to |R|).
// Complete: q = min R lies in some class, whose minimum is q; every Sidon t-set with minimum q
// inside R is enumerated (table scan or DFS); the last class is checked directly.
struct LeafSolver {
  int cnt[16], nleft = 0; u128 out[16]; int nout = 0;
  long long nodes = 0, tests = 0, calls = 0;
  // two-ended DFS: marks 0 and b fixed, interior marks increasing; D diffs, RD reversed diffs, F forbidden
  int mk[16], nm, b, t; u128 Rr;
  template <class CB> bool rec(u128 D, u128 RD, u128 F, u128 S, int last, CB& cb) {
    nodes++;
    int r = t - nm;
    if (r == 0) return cb(S);
    u128 avail = Rr & ~F & ~LOW(last + 1) & LOW(b);
    if (pc(avail) < r) return false;
    if (b - last < GOL[r + 2]) return false;
    { u128 un = ~D; int s = 0; for (int i = 0; i <= r; i++) { int dd = ctz128(un & ~(u128)1); s += dd; un &= ~B(dd); } if (s > b - last) return false; }
    for (u128 y = avail; y; y &= y - 1) {
      int x = ctz128(y);
      if (b - x < GOL[r + 1]) break;
      if (pc(y) - 1 < r - 1) break;
      u128 ND = 0, RND = 0;
      for (int j = 0; j < nm; j++) { int dd = x > mk[j] ? x - mk[j] : mk[j] - x; ND |= B(dd); RND |= B(WB1 - dd); }
      u128 D2 = D | ND, RD2 = RD | RND;
      u128 F2 = F | (D2 << x) | (RD2 >> (WB1 - b));
      for (int j = 0; j < nm; j++) if (mk[j] < x) F2 |= ND << mk[j];
      if (((x + b) & 1) == 0) F2 |= B((x + b) >> 1);
      mk[nm++] = x;
      bool ok = rec(D2, RD2, F2, S | B(x), x, cb);
      nm--;
      if (ok) return true;
    }
    return false;
  }
  // all Sidon tt-sets with minimum 0 inside Rr_ (relative coordinates); cb(A) returns true to stop
  template <class CB> bool enumSets(u128 Rr_, int tt, CB& cb, int blo = 0, int bhi = WB1) {
    if (tt == 1) return blo <= 0 ? cb((u128)1) : false;
    int top = min(top128(Rr_), bhi);
    const RulerTab& tb = tabs[tt];
    bool tabOk = useTab && tb.K == tt && tt >= 4;
    for (int bb = max(GOL[tt], blo); bb <= top; bb++) {
      if (!(Rr_ & B(bb))) continue;
      if (tt == 2) { if (cb((u128)1 | B(bb))) return true; continue; }
      bool useT = tabOk && bb <= tb.Lmax;
      if (useT && tabMaxTests > 0) {          // a long scan (dense R): the DFS is cheaper
        u64 tot = 0;
        for (u128 y = Rr_ & (B(bb) - 1) & ~(u128)1; y && tot <= (u64)tabMaxTests; y &= y - 1) { int m1 = ctz128(y);
          for (u128 z = y & (y - 1); z; z &= z - 1) { size_t kk = RulerTab::key(bb, m1, ctz128(z)); tot += tb.off[kk + 1] - tb.off[kk]; } }
        if (tot > (u64)tabMaxTests) useT = false;
      }
      if (useT) {
        u128 nR = ~Rr_;
        unsigned char inR[256];
        if (tb.cmp) { for (int x = 0; x < 256; x++) inR[x] = (x < 128 && ((Rr_ >> x) & 1)) ? 0xFF : 0; }
#ifdef __AVX512VBMI__
        __m512i tlo = _mm512_loadu_si512(inR), thi = _mm512_loadu_si512(inR + 64);
#else
        TabScan4 ts4; if (tb.cmp) ts4.init(inR, tt - 4);   // BIG5B
#endif
        for (u128 y = Rr_ & tb.ne1[bb]; y; y &= y - 1) {
          int m1 = ctz128(y);
          for (u128 z = Rr_ & tb.ne[bb * 128 + m1]; z; z &= z - 1) {
            size_t kk = RulerTab::key(bb, m1, ctz128(z)); u64 lo = tb.off[kk], hi = tb.off[kk + 1];
#ifdef __AVX512VBMI__
            if (tb.idx2) {           // scan only the (a, b) runs with a, b in R
              int bk = tb.bid[kk]; int m2 = ctz128(z); u128 mA = tb.ma[bk];
              const __m512i ones = _mm512_set1_epi8((char)0xFF);
              for (u128 xa = mA & Rr_; xa; xa &= xa - 1) {
                int a = ctz128(xa); int j2 = tb.aBeg[bk] + pc(mA & (B(a) - 1));
                u128 mB = idxLevel == 1 ? (u128)1 : tb.mb[j2];   // level 1: the whole a-run as one range
                for (u128 xb = (idxLevel == 1 ? mB : mB & Rr_); xb; xb &= xb - 1) {
                  u64 s0, s1;
                  if (idxLevel == 1) { s0 = tb.aS[j2]; s1 = tb.aS[j2 + 1]; }
                  else { int j3 = tb.bBeg[j2] + pc(mB & (B(ctz128(xb)) - 1)); s0 = tb.r3[j3]; s1 = tb.r3[j3 + 1]; }
                  tests += s1 - s0;
                  for (u64 i = s0; i < s1; i += 8) {
                    __mmask8 lm = s1 - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (s1 - i)) - 1);
                    __m512i v = _mm512_maskz_loadu_epi64(lm, tb.ent + i);
                    __m512i r = _mm512_permutex2var_epi8(tlo, v, thi);
                    __mmask8 okm = _mm512_mask_cmpeq_epi64_mask(lm, r, ones);
                    for (unsigned x = okm; x; x &= x - 1) { u64 e = tb.ent[i + __builtin_ctz(x)]; if (cb(tb.fromEnt(e, bb, m1, m2))) return true; }
                  }
                }
              }
              continue;
            }
#else
            if (tb.idx2) {           // BIG5B: the (a, b) runs of the AVX512-VBMI branch above, in the same order; entries tested by TabScan4
              int bk = tb.bid[kk]; int m2 = ctz128(z); u128 mA = tb.ma[bk];
              for (u128 xa = mA & Rr_; xa; xa &= xa - 1) {
                int a = ctz128(xa); int j2 = tb.aBeg[bk] + pc(mA & (B(a) - 1));
                u128 mB = idxLevel == 1 ? (u128)1 : tb.mb[j2];   // level 1: the whole a-run as one range
                for (u128 xb = (idxLevel == 1 ? mB : mB & Rr_); xb; xb &= xb - 1) {
                  u64 s0, s1;
                  if (idxLevel == 1) { s0 = tb.aS[j2]; s1 = tb.aS[j2 + 1]; }
                  else { int j3 = tb.bBeg[j2] + pc(mB & (B(ctz128(xb)) - 1)); s0 = tb.r3[j3]; s1 = tb.r3[j3 + 1]; }
                  tests += s1 - s0;
                  if (ts4.run(tb.ent, s0, s1, [&](u64 i) -> bool { return cb(tb.fromEnt(tb.ent[i], bb, m1, m2)); })) return true;
                }
              }
              continue;
            }
#endif
            tests += hi - lo;
            if (tb.cmp) {
              int nin = tt - 4; int m2 = ctz128(z);
#ifdef __AVX512VBMI__
              // 8 entries per vector: each byte (a mark, or 0 = padding; 0 is in R) is mapped through the 128-byte
              // table inR (0xFF = in R); an entry fits iff all 8 of its bytes map to 0xFF.
              const __m512i ones = _mm512_set1_epi8((char)0xFF);
              u64 i = lo;
              for (; i < hi; i += 8) {
                __mmask8 lm = hi - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (hi - i)) - 1);
                __m512i v = _mm512_maskz_loadu_epi64(lm, tb.ent + i);
                __m512i r = _mm512_permutex2var_epi8(tlo, v, thi);
                __mmask8 okm = _mm512_mask_cmpeq_epi64_mask(lm, r, ones);
                for (unsigned x = okm; x; x &= x - 1) { u64 e = tb.ent[i + __builtin_ctz(x)]; if (cb(tb.fromEnt(e, bb, m1, m2))) return true; }
              }
              (void)nin;
#else
              if (ts4.run(tb.ent, lo, hi, [&](u64 i) -> bool { return cb(tb.fromEnt(tb.ent[i], bb, m1, m2)); })) return true;   // BIG5B (was the plain loop, now inside TabScan4)
              (void)nin;
#endif
            } else
            for (u64 i = lo; i < hi; i++) { u128 m = tb.at(i); if (!(m & nR)) { if (cb(m)) return true; } }
          }
        }
        continue;
      }
      Rr = Rr_; t = tt; b = bb; mk[0] = 0; mk[1] = bb; nm = 2;
      u128 F = ((bb & 1) == 0) ? B(bb >> 1) : 0;
      if (rec(B(bb), B(WB1 - bb), F, (u128)1 | B(bb), 0, cb)) return true;
    }
    return false;
  }
  bool solve(u128 R) {
    nodes++;
    if (nleft == 0) return R == 0;
    int q = ctz128(R), hi = top128(R);
    if (nleft == 1) {
      for (int tt = 1; tt < 16; tt++) if (cnt[tt]) { if (pc(R) == tt && isSidon(R)) { out[nout++] = R; return true; } return false; }
    }
    // remaining classes have distinct minima <= hi - G(t) and distinct maxima >= q + G(t)
    int gmin = 99; for (int tt = 1; tt < 16; tt++) if (cnt[tt]) gmin = min(gmin, GOL[tt]);
    if (pc(R & LOW(hi - gmin + 1)) < nleft) return false;
    if (pc(R & ~LOW(q + gmin)) < nleft) return false;
    u128 Rr_ = R >> q;
    for (int tt = 15; tt >= 1; tt--) {
      if (!cnt[tt] || hi - q < GOL[tt]) continue;
      cnt[tt]--; nleft--;
      auto cb = [&](u128 A) -> bool {
        u128 Aq = A << q; out[nout++] = Aq;
        if (solve(R & ~Aq)) return true;
        nout--; return false;
      };
      // a local copy of the DFS state is needed because solve() recurses into enumSets
      LeafSolver* self = this; int smk[16]; int snm = nm, sb = b, st = t; u128 sRr = Rr; memcpy(smk, mk, sizeof mk);
      bool ok = self->enumSets(Rr_, tt, cb);
      nm = snm; b = sb; t = st; Rr = sRr; memcpy(mk, smk, sizeof mk);
      cnt[tt]++; nleft++;
      if (ok) return true;
    }
    return false;
  }
  // LS (used when >= seMin classes are left): one pass lists every Sidon t-subset of the leaf R (all needed
  // t), grouped by (minimum q, size t); per group, lazily, one bitset row per point of R (sets containing
  // it). Min-first cover: the class of q = min R' is a set of group (q, t) avoiding every covered point,
  // found by AND-NOT of the covered points' rows. Complete for the same reason as solve().
  vector<u128> lsSet; vector<u64> lsRows; u128 lsR = 0; int pidx[WB];
  struct Grp { int beg = 0, end = 0, W = 0; long long off = -1; unsigned long long ep = ~0ULL; } G[WB][16]; unsigned long long lsEp = epoch0;   // 64-bit: a 32-bit epoch wraps after 2^32 leaves and could revive stale lists
  vector<u64> lsCand[16];
  long long lsNodes = 0;
  void lsBuild(Grp& g) {
    int np = pc(lsR); g.W = (g.end - g.beg + 63) / 64; g.off = lsRows.size();
    lsRows.resize(lsRows.size() + (size_t)np * g.W, 0);
    for (int i = g.beg; i < g.end; i++) for (u128 y = lsSet[i]; y; y &= y - 1) lsRows[g.off + (size_t)pidx[ctz128(y)] * g.W + ((i - g.beg) >> 6)] |= 1ULL << ((i - g.beg) & 63);
  }
  bool lsRec(u128 R) {
    lsNodes++;
    if (nleft == 1) { int tt = 1; while (!cnt[tt]) tt++; if (pc(R) == tt && isSidon(R)) { out[nout++] = R; return true; } return false; }
    int q = ctz128(R), hi = top128(R);
    int gmin = 99; for (int tt = 1; tt < 16; tt++) if (cnt[tt]) gmin = min(gmin, GOL[tt]);
    if (pc(R & LOW(hi - gmin + 1)) < nleft) return false;
    if (pc(R & ~LOW(q + gmin)) < nleft) return false;
    u128 cov = lsR & ~R & ~LOW(q + 1);       // covered points above q (sets of group q lie in [q, ..])
    vector<u64>& cand = lsCand[nleft];
    for (int tt = 15; tt >= 1; tt--) {
      if (!cnt[tt]) continue;
      Grp& g = G[q][tt];
      if (g.ep != lsEp) {                         // first visit of group (q, tt) in this leaf: list it
        g.ep = lsEp; g.off = -1; g.beg = g.end = lsSet.size();
        if (top128(lsR) - q >= GOL[tt]) {
          auto cb = [&](u128 A) -> bool { lsSet.push_back(A << q); return false; };
          int sm[16]; int snm = nm, sb = b, st = t; u128 sRr = Rr; memcpy(sm, mk, sizeof mk);
          enumSets(lsR >> q, tt, cb);
          nm = snm; b = sb; t = st; Rr = sRr; memcpy(mk, sm, sizeof mk);
          g.end = lsSet.size();
        }
      }
      if (g.end == g.beg) continue;
      if (g.off < 0) lsBuild(g);
      int W = g.W; cand.assign(W, ~0ULL);
      int r = (g.end - g.beg) & 63; if (r) cand[W - 1] = (1ULL << r) - 1;
      for (u128 y = cov; y; y &= y - 1) { const u64* row = &lsRows[g.off + (size_t)pidx[ctz128(y)] * W]; for (int w = 0; w < W; w++) cand[w] &= ~row[w]; }
      cnt[tt]--; nleft--;
      for (int w = 0; w < W; w++) for (u64 x = cand[w]; x; x &= x - 1) {
        u128 A = lsSet[g.beg + (w << 6) + __builtin_ctzll(x)];
        out[nout++] = A;
        if (lsRec(R & ~A)) { cnt[tt]++; nleft++; return true; }
        nout--;
      }
      cnt[tt]++; nleft++;
    }
    return false;
  }
  bool lsLeaf(u128 R) {
    lsSet.clear(); lsRows.clear(); lsR = R; lsEp++;
    { int i = 0; for (u128 y = R; y; y &= y - 1) pidx[ctz128(y)] = i++; }
    return lsRec(R);
  }
  // SF (shortest first, used when >= sfMin classes are left). Idea: cost-ordered class selection as in Stevens'
  // SR(8) search (mraggi/sidon-ramsey-verification, sr8/README.md), with cost = length; see README.
  // The classes of a split of R have distinct minima and distinct maxima. Choose them in increasing order of the
  // key (length b, size t, index in list (t, b)); every later class has length >= max(b, G(t')).
  //  * sum bound: (sum of the lengths) <= (m largest points) - (m smallest points), m = classes left; so b is
  //    admissible only while sum over the remaining classes of max(b, G(t')) <= that budget.
  //  * bottleneck bound: with S_1 < .. < S_m the m smallest and T_1 < .. < T_m the m largest points, the shortest
  //    class has length <= min_i (T_i - S_i) (order the classes by minimum: classes i..m have minima >= S_i and
  //    m-i+1 distinct maxima, the smallest of which is <= T_i). Applied at the node (b <= bound) and to each child
  //    (bound of R \ A over the other classes must be >= b, since they are all at least as long as A).
  // Lists (t, b) = all Sidon t-subsets of the leaf of length b, built lazily from the ruler tables. Below the first
  // class the lists are propagated: level-1 list (t, b) = sets of the leaf list disjoint from the first class and
  // later in key order (bitset rows per point). Leaves with <= 64 points run on compressed u64 masks (bit i = i-th
  // point of the leaf), deeper scans 8 sets per AVX-512 instruction. Same search tree as the plain version.
  // Complete: any split, sorted by the key, is found. After sfCap nodes the leaf is redone by LS / min-first.
  vector<u128> sfL[16][WB]; unsigned long long sfEp[16][WB] = {}; unsigned long long sfE = epoch0; u128 sfR0 = 0;   // 64-bit epochs, never wrap
  long long sfNodes = 0, sfLeafNodes = 0, sfAborts = 0; bool sfAbort = false; const vector<u128>* preL = nullptr; u128 preR = 0; int preT = 0, preBot = -1;
  int sfTy[16], sfNTy = 0, sfMin1 = 0, sfHold = 0, sfStart = 0;
  const vector<u128>& sfList(int tt, int bb) {
    vector<u128>& L = sfL[tt][bb];
    if (sfEp[tt][bb] != sfE) {
      sfEp[tt][bb] = sfE; L.clear(); int hi = top128(sfR0);
      // --share3: the Sidon tt-subsets of the leaf of length bb are the sets of the group list (all Sidon tt-subsets of
      // preR, a superset of the leaf, of length bb, in table-enumeration order) that avoid preR \ leaf; same order
      if (preL && tt == preT && bb <= preBot) { u128 X = preR & ~sfR0; for (u128 A : preL[bb]) if (!(A & X)) L.push_back(A); return L; }
      for (u128 y = sfR0; y; y &= y - 1) { int q = ctz128(y); if (q + bb > hi) break; if (!(sfR0 & B(q + bb))) continue;
        auto cb = [&](u128 A) -> bool { L.push_back(A << q); return false; };
        enumSets(sfR0 >> q, tt, cb, bb, bb); }
    }
    return L;
  }
  // m smallest (lo, ascending) and m largest (tp, ascending) points of y
  static inline void extremes(u128 y, int m, int* lo, int* tp) {
    u128 z = y; for (int j = m - 1; j >= 0; j--) { tp[j] = top128(z); z &= ~B(tp[j]); }
    for (int j = 0; j < m; j++) { lo[j] = ctz128(y); y &= y - 1; }
  }
  static inline int bottleneck(u128 y, int m) { int lo[16], tp[16]; extremes(y, m, lo, tp); int bt = 999; for (int j = 0; j < m; j++) bt = min(bt, tp[j] - lo[j]); return bt; }
  // --sflast 1 (unique smallest short class held back to nleft == 1):
  // Applies iff sfMin > 0, nleft >= sfMin, sfNTy >= 2, and cnt[sfTy[0]] == 1. Write t_h = sfTy[0] < sfTy[1] < ...
  // The unique class C* of size t_h is omitted from the active branching loop and tested by isSidon at nleft == 1;
  // the remaining m - 1 active classes (all of size >= sfTy[1] > t_h) are chosen in increasing order of the key
  // (length b, size t, list index). Completeness: any partition of R has a unique C* of size t_h and a unique
  // key-sorted ordering A_1 < ... < A_{m-1} of the other classes, reached at lev = 0..m-2 with remainder C*.
  // Soundness of every bound at a node (R, m = nleft >= 2) with m smallest points S_0 < ... < S_{m-1} (lo[]) and
  // m largest points T_0 < ... < T_{m-1} (tp[]), where every remaining active class has length >= max(bb, G(t))
  // and C* has length >= G(t_h) (order all m classes of a partition by minimum as C_0, ..., C_{m-1}):
  //   (1) Sum bound: sum(len) = sum(max) - sum(min) <= sum_{i=0}^{m-1} (T_i - S_i) = bud, while every active
  //       class of size t has length >= max(bb, G(t)) and C* has length >= G(t_h); hence
  //       G(t_h) + sum_{t != t_h} cnt[t] * max(bb, G(t)) <= bud (non-decreasing in bb -> loop break is sound).
  //   (2) Global floor (in holdBotFromExt): for each i in [0, m-1], the m-i classes C_i..C_{m-1} all have
  //       min >= S_i and m-i distinct maxima; only m-1-i points of R exceed T_i, so by pigeonhole at least one
  //       class has min >= S_i and max <= T_i, hence length <= T_i - S_i. Since every remaining class has
  //       size >= t_h and GOL is non-decreasing, length >= G(t_h), so T_i - S_i < G(t_h) refutes the node (-1).
  //   (3) Shifted bottleneck (in holdBotFromExt): for each i in [0, m-2], C_i..C_{m-1} have m-i >= 2 distinct
  //       maxima and only m-i-2 points of R exceed T_{i+1}, so at least 2 classes in C_i..C_{m-1} have
  //       max <= T_{i+1}. At most one of them is C*, so at least one active class has span <= T_{i+1} - S_i,
  //       giving bb <= min_{0 <= i <= m-2} (T_{i+1} - S_i).
  //   (4) Cross bottleneck (in holdBotFromExt): if 0 <= p < q <= m-1 satisfy T_p - S_q < G(t_h) and
  //       bb > max(T_p - S_p, T_q - S_q), then by (2) at i = p some class C_a (a >= p) has len <= T_p - S_p < bb
  //       (cannot be active, so C_a = C* => max C* <= T_p), and at i = q some class C_b (b >= q) has
  //       len <= T_q - S_q < bb (so C_b = C* => min C* >= S_q), giving len(C*) <= T_p - S_q < G(t_h), impossible.
  //       Hence bb <= max(T_p - S_p, T_q - S_q) whenever T_p - S_q < G(t_h).
  //   (5) Child bottleneck (bt2, when m >= 3 so child has m-1 >= 2 classes, >= 1 active): all remaining active
  //       classes in R \ A have length >= bb, so holdBotFromExt(R \ A, m-1, G(t_h)) >= bb is necessary.
  //   (6) Initial lmin = G(sfTy[1]): every active class has size >= sfTy[1], hence length >= G(sfTy[1]).
  static inline int holdBotFromExt(int m, const int* lo, const int* tp, int gHold) {
    int bt = WB1;
    for (int i = 0; i < m; i++) if (tp[i] - lo[i] < gHold) return -1;
    for (int i = 0; i < m - 1; i++) bt = min(bt, tp[i + 1] - lo[i]);
    for (int p = 0; p < m - 1; p++)
      for (int q = p + 1; q < m; q++)
        if (tp[p] - lo[q] < gHold) bt = min(bt, max(tp[p] - lo[p], tp[q] - lo[q]));
    return bt;
  }
  static inline int botHold(u128 y, int m, int gHold) { int lo[16], tp[16]; extremes(y, m, lo, tp); return holdBotFromExt(m, lo, tp, gHold); }
  // u128 version (leaves with > 64 points, or no BMI2): level-1 lists filtered from the leaf list by a scan
  struct PL { vector<u128> s; long long stamp = -1; };
  PL sf1[16][WB]; long long sfId1 = 0; u128 sfA1 = 0; int sfKb = 0, sfKt = 0; size_t sfKpos = 0;
  const vector<u128>& sfGet1(int tt, int bb) {
    PL& p = sf1[tt][bb];
    if (p.stamp == sfId1) return p.s;
    p.stamp = sfId1; p.s.clear();
    const vector<u128>& P = sfList(tt, bb);
    for (size_t i = (tt == sfKt && bb == sfKb) ? sfKpos + 1 : 0; i < P.size(); i++) if (!(P[i] & sfA1)) p.s.push_back(P[i]);
    return p.s;
  }
  bool sfRec(u128 R, int lev, int lmin, int tmin, size_t from) {
    sfNodes++;
    if (++sfLeafNodes > sfCap) { sfAbort = true; return false; }
    W_ONLY(if (sfCount && nleft == 1) return sfLast1(R, lmin, tmin);)
    if (nleft == 1) { int tt = 1; while (!cnt[tt]) tt++; if (pc(R) == tt && isSidon(R)) { out[nout++] = R; return true; } return false; }
    int bud = 0, bot = WB1; { int tp[16], lo[16]; extremes(R, nleft, lo, tp); for (int i = 0; i < nleft; i++) bud += tp[i] - lo[i]; if (sfHold) bot = holdBotFromExt(nleft, lo, tp, GOL[sfHold]); else for (int i = 0; i < nleft; i++) bot = min(bot, tp[i] - lo[i]); }
    bool bt2 = nleft >= 3 && (sfHold || sfMin1 >= 2);
    for (int bb = lmin; bb <= bot; bb++) {
      int need = sfHold ? GOL[sfHold] : 0; for (int k = sfStart; k < sfNTy; k++) need += cnt[sfTy[k]] * max(bb, GOL[sfTy[k]]);
      if (need > bud) break;
      for (int k = sfStart; k < sfNTy; k++) { int tt = sfTy[k];
        if (!cnt[tt] || GOL[tt] > bb || (bb == lmin && tt < tmin)) continue;
        const vector<u128>& L = lev == 0 ? sfList(tt, bb) : sfGet1(tt, bb);
        cnt[tt]--; nleft--;
        for (size_t i = (lev > 1 && bb == lmin && tt == tmin) ? from : 0; i < L.size(); i++) {
          u128 A = L[i]; if (lev > 1 && (A & ~R)) continue;
          if (bt2 && (sfHold ? botHold(R & ~A, nleft, GOL[sfHold]) : bottleneck(R & ~A, nleft)) < bb) continue;
          out[nout++] = A;
          if (lev == 0) { sfA1 = A; sfKb = bb; sfKt = tt; sfKpos = i; sfId1++; }
          W_ONLY(sfPrevMin = ctz128(A);)
          if (sfRec(R & ~A, lev + 1, bb, tt, i + 1)) { cnt[tt]++; nleft++; return true; }
          nout--;
          if (sfAbort) { cnt[tt]++; nleft++; return false; }
        }
        cnt[tt]++; nleft++;
      }
    }
    return false;
  }
#if defined(__BMI2__)
  // compressed version (leaves with <= 64 points), same search tree as sfRec
  int cpt[64], cn = 0, cLoN = 0; u128 cR0 = 0;
  vector<u64> cL[16][WB], cRow[16][WB], c1[16][WB]; unsigned long long cEp[16][WB] = {}; long long c1St[16][WB] = {};
  u64 cA1 = 0, cOut[16]; int cKb = 0, cKt = 0; size_t cKpos = 0;
#ifdef WSTOCK
  inline u64 comp(u128 A) const { return _pext_u64((u64)A, (u64)cR0) | (_pext_u64((u64)(A >> 64), (u64)(cR0 >> 64)) << cLoN); }
  inline u128 decomp(u64 a) const { return (u128)_pdep_u64(a, (u64)cR0) | ((u128)_pdep_u64(a >> cLoN, (u64)(cR0 >> 64)) << 64); }
#else
  int cOff[NW];      // points of the leaf in the words below word j (a non-empty word has cOff < 64)
  inline u64 comp(const u128& A) const { u64 r = 0; for (int j = 0; j < NW; j++) if (cR0.w[j]) r |= _pext_u64(A.w[j], cR0.w[j]) << cOff[j]; return r; }
  inline u128 decomp(u64 a) const { u128 r; for (int j = 0; j < NW; j++) r.w[j] = cR0.w[j] ? _pdep_u64(a >> cOff[j], cR0.w[j]) : 0; return r; }
#endif
  const vector<u64>& cList(int tt, int bb) {
    vector<u64>& L = cL[tt][bb];
    if (cEp[tt][bb] != sfE) { cEp[tt][bb] = sfE; const vector<u128>& U = sfList(tt, bb); size_t N = U.size(), W = (N + 63) / 64;
      L.resize(N); for (size_t i = 0; i < N; i++) L[i] = comp(U[i]);
      vector<u64>& rows = cRow[tt][bb]; rows.assign(W * cn, 0);
      for (size_t i = 0; i < N; i++) for (u64 y = L[i]; y; y &= y - 1) rows[(size_t)__builtin_ctzll(y) * W + (i >> 6)] |= 1ULL << (i & 63); }
    return L;
  }
  const vector<u64>& cGet1(int tt, int bb) {
    vector<u64>& S = c1[tt][bb]; c1St[tt][bb] = sfId1; S.clear();
    const vector<u64>& P = cList(tt, bb); size_t N = P.size(), W = (N + 63) / 64;
    size_t st = (tt == cKt && bb == cKb) ? cKpos + 1 : 0;
    if (st >= N) return S;
    const u64* rows = cRow[tt][bb].data(); const u64* rp[64]; int na = 0; for (u64 y = cA1; y; y &= y - 1) rp[na++] = rows + (size_t)__builtin_ctzll(y) * W;
    for (size_t w = st >> 6; w < W; w++) {
      u64 acc = 0; for (int j = 0; j < na; j++) acc |= rp[j][w];
      acc = ~acc; if (w == (st >> 6)) acc &= ~0ULL << (st & 63);
      if (w == W - 1 && (N & 63)) acc &= (1ULL << (N & 63)) - 1;
      for (; acc; acc &= acc - 1) S.push_back(P[(w << 6) + __builtin_ctzll(acc)]);
    }
    return S;
  }
  inline void cExt(u64 y, int m, int* lo, int* tp) const { u64 z = y; for (int j = 0; j < m; j++) { lo[j] = cpt[__builtin_ctzll(y)]; y &= y - 1; }
    for (int j = m - 1; j >= 0; j--) { int x = 63 - __builtin_clzll(z); tp[j] = cpt[x]; z ^= 1ULL << x; } }
  inline int cBot(u64 y, int m) const { int lo[16], tp[16]; cExt(y, m, lo, tp); int bt = 999; for (int j = 0; j < m; j++) bt = min(bt, tp[j] - lo[j]); return bt; }
  inline int cBotHold(u64 y, int m, int gHold) const { int lo[16], tp[16]; cExt(y, m, lo, tp); return holdBotFromExt(m, lo, tp, gHold); }
  bool cRec(u64 R, int lev, int lmin, int tmin, size_t from) {
    sfNodes++;
    if (++sfLeafNodes > sfCap) { sfAbort = true; return false; }
    W_ONLY(if (sfCount && nleft == 1) return cLast1(R, lev, lmin, tmin);)
    if (nleft == 1) { int tt = 1; while (!cnt[tt]) tt++; if (__builtin_popcountll(R) == tt && isSidon(decomp(R))) { cOut[lev] = R; return true; } return false; }
    int bud = 0, bot = WB1; { int tp[16], lo[16]; cExt(R, nleft, lo, tp); for (int i = 0; i < nleft; i++) bud += tp[i] - lo[i]; if (sfHold) bot = holdBotFromExt(nleft, lo, tp, GOL[sfHold]); else for (int i = 0; i < nleft; i++) bot = min(bot, tp[i] - lo[i]); }
    bool bt2 = nleft >= 3 && (sfHold || sfMin1 >= 2);
    for (int bb = lmin; bb <= bot; bb++) {
      int need = sfHold ? GOL[sfHold] : 0; for (int k = sfStart; k < sfNTy; k++) need += cnt[sfTy[k]] * max(bb, GOL[sfTy[k]]);
      if (need > bud) break;
      for (int k = sfStart; k < sfNTy; k++) { int tt = sfTy[k];
        if (!cnt[tt] || GOL[tt] > bb || (bb == lmin && tt < tmin)) continue;
        const vector<u64>& L = lev == 0 ? cList(tt, bb) : (c1St[tt][bb] == sfId1 ? c1[tt][bb] : cGet1(tt, bb));
        cnt[tt]--; nleft--;
        size_t N = L.size(); const u64* Lp = L.data();
        auto visit = [&](size_t i) -> bool {       // true: stop (found or abort)
          u64 A = Lp[i];
          if (bt2 && (sfHold ? cBotHold(R & ~A, nleft, GOL[sfHold]) : cBot(R & ~A, nleft)) < bb) return false;
          cOut[lev] = A;
          if (lev == 0) { cA1 = A; cKb = bb; cKt = tt; cKpos = i; sfId1++; }
          W_ONLY(sfPrevMin = cpt[__builtin_ctzll(A)];)
          if (cRec(R & ~A, lev + 1, bb, tt, i + 1)) return true;
          return sfAbort;
        };
        bool stop = false;
        if (lev <= 1) { for (size_t i = 0; i < N && !stop; i++) stop = visit(i); }
        else {
          size_t i = (bb == lmin && tt == tmin) ? from : 0;
#ifdef __AVX512F__
          const __m512i nr = _mm512_set1_epi64((long long)~R);
          for (; i < N && !stop; i += 8) {
            __mmask8 lm = N - i >= 8 ? (__mmask8)0xFF : (__mmask8)((1u << (N - i)) - 1);
            __mmask8 km = _mm512_mask_testn_epi64_mask(lm, _mm512_maskz_loadu_epi64(lm, Lp + i), nr);
            for (unsigned x = km; x && !stop; x &= x - 1) stop = visit(i + __builtin_ctz(x));
          }
#else
          for (; i < N && !stop; i++) if (!(Lp[i] & ~R)) stop = visit(i);
#endif
        }
        cnt[tt]++; nleft++;
        if (stop) return !sfAbort;
      }
    }
    return false;
  }
  bool cRun(u128 R) {
    cR0 = R; cn = 0; for (u128 y = R; y; y &= y - 1) cpt[cn++] = ctz128(y);
#ifdef WSTOCK
    cLoN = __builtin_popcountll((u64)R);
#else
    { int a_ = 0; for (int j = 0; j < NW; j++) { cOff[j] = a_; a_ += __builtin_popcountll(R.w[j]); } }
#endif
    int nl = nleft;
    int l0 = sfHold ? GOL[sfTy[1]] : 0;
    if (!cRec(cn == 64 ? ~0ULL : (1ULL << cn) - 1, 0, l0, 1, 0)) return false;
    nout = 0; for (int i = 0; i < nl; i++) out[nout++] = decomp(cOut[i]);
    return true;
  }
#endif
#ifndef WSTOCK
#include "linemode_sf.h"
#endif
  bool runMix(u128 R, int t, int m, int r, int q) { for (int i = 0; i < 16; i++) cnt[i] = 0; cnt[t] = m; cnt[r] = q; nleft = m + q; return runCnt(R); }   // m classes of size t, q of size r
  bool runEqual(u128 R, int t, int m) { for (int i = 0; i < 16; i++) cnt[i] = 0; cnt[t] = nleft = m; return runCnt(R); }   // m classes of size t
  bool run(u128 R) {
    for (int i = 0; i < 16; i++) cnt[i] = 0;
    nleft = 0; for (int j = 0; j < d; j++) if (T[j] > 0) { cnt[T[j]]++; nleft++; }   // empty classes impose nothing
    return runCnt(R);
  }
  bool runCnt(u128 R) {
    calls++;
    nout = 0;
    if (sfMin > 0 && nleft >= sfMin) {
      sfR0 = R; sfE++; sfLeafNodes = 0; sfAbort = false;
      sfNTy = 0; sfMin1 = 99; for (int tt = 1; tt < 16; tt++) if (cnt[tt]) { sfTy[sfNTy++] = tt; sfMin1 = min(sfMin1, tt); }
      sfHold = (sfLast && sfNTy >= 2 && cnt[sfTy[0]] == 1) ? sfTy[0] : 0;
      sfStart = sfHold ? 1 : 0;
      int l0 = sfHold ? GOL[sfTy[1]] : 0;
#if defined(__BMI2__)
      bool ok = pc(R) <= 64 W_ONLY(&& !sfNoComp) ? cRun(R) : sfRec(R, 0, l0, 1, 0);
#else
      bool ok = sfRec(R, 0, l0, 1, 0);
#endif
      if (ok) return true;
      if (!sfAbort) return false;
      sfAborts++; nout = 0;
    }
    if (nleft >= seMin) return lsLeaf(R);
    return solve(R);
  }
};


#include "leaf_costw.h"
// BIG5 --leaflist FILE: the listed leaves (point set, line number in the file), sorted by point set. State 0 not met, 1 met (and solved).
static vector<pair<u128, long long>> leafList; static vector<atomic<char>>* leafState = nullptr; static bool leafListOn = false; static string leafListFn; static atomic<long long> leafListSkipped(0);
static inline bool leafListed(const u128& U) { size_t a = 0, b = leafList.size(); while (a < b) { const size_t h = (a + b) / 2; if (leafList[h].first < U) a = h + 1; else b = h; }
  if (a == leafList.size() || !(leafList[a].first == U)) return false; (*leafState)[a].store(1, memory_order_relaxed); return true; }
// BIG5 --rowlist FILE: the listed pairs (task, row), sorted. State as for --sublist: 0 task not run here, 1 task run and row not reached, 2 reached, 3 no such task.
static vector<pair<long long, long long>> rowList; static vector<atomic<char>>* rowState = nullptr; static bool rowListOn = false; static string rowListFn;
static inline bool rowListTask(long long task) { auto it = lower_bound(rowList.begin(), rowList.end(), make_pair(task, (long long)-1)); return it != rowList.end() && it->first == task; }
static inline void rowListRan(long long task) { for (auto it = lower_bound(rowList.begin(), rowList.end(), make_pair(task, (long long)-1)); it != rowList.end() && it->first == task; ++it) { char z = 0; (*rowState)[it - rowList.begin()].compare_exchange_strong(z, 1); } }
static inline bool rowListed(long long task, long long row) { auto it = lower_bound(rowList.begin(), rowList.end(), make_pair(task, row)); if (it == rowList.end() || it->first != task || it->second != row) return false; (*rowState)[it - rowList.begin()].store(2, memory_order_relaxed); return true; }
static bool rowSkipOn = false; static string rowSkipFn;   // BIG5 --rowskip FILE: the complement of --rowlist
// BIG5 --hotrows S (mode 1) / --coldrows S (mode 2): see FamKernel::node. rowOutside: leaves solved outside the family form while a row switch was on.
static int rowCostMode = 0, rowCostS = 0; static long long rowKeptAll = 0, rowCutAll = 0; static atomic<long long> rowOutside(0);
// BIG5B --hotleaves S / --coldleaves S: a leaf of a node with two full sets left is hot iff its full sets cost <= S together;
// mode 1 decides only the hot leaves, mode 2 only the others
static int leafCostMode = 0, leafCostS = 0; static long long leafKeptAll = 0, leafCutAll = 0;
// BIG5B: a leaf cost switch with --leafskip counts the leaves it keeps instead of deciding them, and with --dump FILE writes each of them as
// one line "0 d T.. | points | task row cost" (row = the number --famrow counts, cost = cost of the full sets of the leaf)
static bool famLeafDump = false, famDumpBad = false; static atomic<long long> famDumpN(0); static void famDumpLine(const u128& L, long long task, int row, int cost);
#ifdef LEAFBENCH
#include <time.h>
static string leafFileFn;   // BIG5B: --leaffile FILE of the leaf-file build
#endif
#include "pair_famw_s.h"
#if defined(USE_GPU) && !defined(WSTOCK)
#error "the GPU leaf kernel packs sets into two 64-bit words: stock build only"
#endif
#ifdef USE_GPU
#include "../gpu_leaf/gpu_fam.h"
static int gpuOn = 0; static vector<atomic<long long>>* gpuTask = nullptr; static atomic<long long> gpuSurv{0}, gpuBatches{0}, gpuYes{0};   // --gpu SLOTS (with --fam)
#endif
// the cost rule needs one short size; the catalogue is rebuilt when a profile changes it
static bool costOn() { if (costK < 0 || d < 2) return false; for (int j = 1; j < d; j++) if (T[j] != T[0]) return false; return T[0] >= 4; }
static FILE* famLog = nullptr;   // --famlog FILE: write every feasible leaf and go on
static bool famOn = false;   // --fam, see pair_fam.h
static int mixN() { int q = 0; while (q < d && T[d - 1 - q] == T[d - 1]) q++; return q; }
static bool mixOn() { if (!famOn || costK < 0 || d < 3) return false; int q = mixN(); if (d - q < 2) return false; for (int j = 1; j < d - q; j++) if (T[j] != T[0]) return false; return T[d - 1] < T[0] && T[d - 1] >= 3; }   // t, .., t, r, .., r (at least two t, any number of r)
#ifdef FINDRUN
// any mix of sizes with the layered lists (recG): every profile that costOn and mixOn do not cover; GENALL=1: two-size profiles too
static bool genOn() { if (!famOn || !layerOn || costK < 0 || d < 2 || T[0] < 5 || T[d - 1] < 3) return false; if (mixOn()) return getenv("GENALL") != nullptr; for (int j = 1; j < d; j++) if (T[j] != T[0]) return true; return false; }
static void genSetup(int n, const std::function<void(int)>& open) {
  gQ = 0; for (int j = 0; j < d; j++) { if (!gQ || gT[gQ - 1] != T[j]) { gT[gQ] = T[j]; gC[gQ++] = 0; } gC[gQ - 1]++; }
  for (int i = 0; i < gQ; i++) { const int t = gT[i]; const string e = "K" + to_string(t), f = "LONG" + to_string(t); open(t); if (t > 10) open(t - 2);
    if (catG[i].t != t) { catG[i] = CostCat(); if (t == T[0]) catG[i].longFile = costCat.longFile; else if (getenv(f.c_str())) catG[i].longFile = getenv(f.c_str()); catG[i].build(n, t, t == T[0] ? costK : getenv(e.c_str()) ? atoi(getenv(e.c_str())) : 330); }
    int v = catG[i].K >= 0 ? (catG[i].cost.empty() ? catG[i].K + 1 : catG[i].cost[0]) : 0; if (t < costCat.t) { costCat.buildLast(t); v = max(v, costCat.lastMin); } gMin[i] = v;
    printf("GEN size %d: %d classes, list to cost %d (%zu sets), each costs >= %d\n", t, gC[i], catG[i].K, catG[i].cost.size(), v); } }
#endif /* FINDRUN */
static int famRowR = 0, famRowN = 1;
static bool costReady() { return costOn() && costCat.t == T[0]; }

#ifdef USE_HIGHS
// ---------------- LP filter (fractional exact cover) with exact integer weight certificates ----------------
// Node: uncovered set U, r more full classes from the candidate list C, short classes as in the profile
// (any Sidon t-subset of U). If the LP {x >= 0: each point of U covered once, #full = r, #short of size t =
// c_t} is infeasible, column generation (HiGHS) returns point duals y. They are rounded to integers Y and
// checked EXACTLY: Y(U) > r * max_{S in C} Y(S) + sum_t c_t * max_{Sidon t-set A in U} Y(A) contradicts any
// completion (its classes partition U, so Y(U) = sum of their weights). Only then is the node pruned.
struct LpFilter {
  long long calls = 0, cuts = 0, certFail = 0, cacheHits = 0; double secs = 0, enumSecs = 0;
  vector<u128> sh; vector<char> shT;
  vector<array<long long, WB>> ycache; size_t ypos = 0;
  bool checkY(u128 U, const vector<u128>& C, int r, const long long* Y, const int* cntT) {
    long long YU = 0; for (u128 z = U; z; z &= z - 1) YU += Y[ctz128(z)];
    auto W = [&](u128 m) { long long s0 = 0; for (u128 z = m; z; z &= z - 1) s0 += Y[ctz128(z)]; return s0; };
    long long bound = 0;
    if (r > 0) { long long mx = LLONG_MIN; for (u128 m : C) mx = max(mx, W(m)); bound += (long long)r * mx; }
    long long mxT[16]; for (int t = 0; t < 16; t++) mxT[t] = LLONG_MIN;
    for (size_t j = 0; j < sh.size(); j++) mxT[(int)shT[j]] = max(mxT[(int)shT[j]], W(sh[j]));
    for (int t = 1; t < 16; t++) if (cntT[t]) { if (mxT[t] == LLONG_MIN) return true; bound += cntT[t] * mxT[t]; }
    return YU > bound;
  }
  bool prune(u128 U, const vector<u128>& C, int r, LeafSolver& leaf) {
    auto t0 = chrono::steady_clock::now(); calls++;
    bool res = run(U, C, r, leaf);
    secs += chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (res) cuts++;
    return res;
  }
  bool run(u128 U, const vector<u128>& C, int r, LeafSolver& leaf) {
    int cntT[16] = {0}; for (int j = 0; j < d; j++) if (T[j] > 0) cntT[T[j]]++;
    sh.clear(); shT.clear(); auto tE = chrono::steady_clock::now();
    int top = top128(U);
    for (int t = 1; t < 16; t++) if (cntT[t])
      for (u128 y = U; y; y &= y - 1) { int q = ctz128(y); if (top - q < GOL[t]) break;
        auto cb = [&](u128 A) -> bool { sh.push_back(A << q); shT.push_back(t); return false; };
        leaf.enumSets(U >> q, t, cb); }
    enumSecs += chrono::duration<double>(chrono::steady_clock::now() - tE).count();
    for (auto& Yc : ycache) if (checkY(U, C, r, Yc.data(), cntT)) { cacheHits++; return true; }
    int idx[WB], n = 0; for (u128 y = U; y; y &= y - 1) idx[ctz128(y)] = n++;
    int rowT[16], nr = n + 1; for (int t = 1; t < 16; t++) rowT[t] = cntT[t] ? nr++ : -1;
    int rowF = n;
    Highs h; h.setOptionValue("output_flag", false); h.setOptionValue("presolve", "off");
    vector<double> lo(nr), up(nr); for (int i = 0; i < n; i++) lo[i] = up[i] = 1; lo[rowF] = up[rowF] = r;
    for (int t = 1; t < 16; t++) if (rowT[t] >= 0) lo[rowT[t]] = up[rowT[t]] = cntT[t];
    h.addRows(nr, lo.data(), up.data(), 0, nullptr, nullptr, nullptr);
    for (int i = 0; i < nr; i++) for (int sg : {1, -1}) { int ix = i; double v = sg; h.addCol(1.0, 0, kHighsInf, 1, &ix, &v); }
    vector<int> ix; vector<double> vv;
    auto addSet = [&](u128 m, int crow) { ix.clear(); vv.clear(); for (u128 y = m; y; y &= y - 1) { ix.push_back(idx[ctz128(y)]); vv.push_back(1); } ix.push_back(crow); vv.push_back(1); h.addCol(0.0, 0, kHighsInf, ix.size(), ix.data(), vv.data()); };
    for (u128 m : C) addSet(m, rowF);
    vector<char> in(sh.size(), 0);
    size_t stride = max<size_t>(1, sh.size() / 500);
    for (size_t j = 0; j < sh.size(); j += stride) { addSet(sh[j], rowT[(int)shT[j]]); in[j] = 1; }
    static thread_local double Tb[WBYTES][256];
    vector<pair<double, size_t>> neg;
    for (int it = 0; it < 300; it++) {
      h.run();
      if (h.getModelStatus() != HighsModelStatus::kOptimal) return false;
      if (h.getInfo().objective_function_value < 1e-6) return false;          // LP feasible
      const vector<double>& y = h.getSolution().row_dual;
      for (int bt = 0; bt < WBYTES; bt++) for (int v = 0; v < 256; v++) { double s0 = 0; for (int k = 0; k < 8; k++) if (v >> k & 1) { int p = bt * 8 + k; if ((U >> p) & 1) s0 += y[idx[p]]; } Tb[bt][v] = s0; }
      neg.clear();
      for (size_t j = 0; j < sh.size(); j++) { if (in[j]) continue; u128 m = sh[j]; double s0 = y[rowT[(int)shT[j]]];
        for (int bt = 0; bt < WBYTES; bt++) s0 += Tb[bt][(unsigned)(m >> (8 * bt)) & 255];
        if (s0 > 1e-9) neg.push_back({-s0, j}); }
      if (neg.empty()) return certify(U, C, r, y, n, idx, cntT);
      if (neg.size() > 300) { nth_element(neg.begin(), neg.begin() + 300, neg.end()); neg.resize(300); }
      for (auto& pr : neg) { addSet(sh[pr.second], rowT[(int)shT[pr.second]]); in[pr.second] = 1; }
    }
    return false;
  }
  bool certify(u128 U, const vector<u128>& C, int r, const vector<double>& y, int n, const int* idx, const int* cntT) {
    for (int sg : {1, -1}) {
      long long Y[WB]; long long YU = 0;
      for (u128 z = U; z; z &= z - 1) { int p = ctz128(z); Y[p] = llround(sg * y[idx[p]] * 1048576.0); YU += Y[p]; }
      auto W = [&](u128 m) { long long s0 = 0; for (u128 z = m; z; z &= z - 1) s0 += Y[ctz128(z)]; return s0; };
      long long bound = 0;
      if (r > 0) { long long mx = LLONG_MIN; for (u128 m : C) mx = max(mx, W(m)); bound += (long long)r * mx; }
      long long mxT[16]; for (int t = 0; t < 16; t++) mxT[t] = LLONG_MIN;
      for (size_t j = 0; j < sh.size(); j++) mxT[(int)shT[j]] = max(mxT[(int)shT[j]], W(sh[j]));
      bool ok = true;
      for (int t = 1; t < 16; t++) if (cntT[t]) { if (mxT[t] == LLONG_MIN) ok = false; else bound += cntT[t] * mxT[t]; }
      if (!ok) return true;            // some short size has no Sidon t-subset of U at all: infeasible outright
      if (YU > bound) { array<long long, WB> a; a.fill(0); for (u128 z = U; z; z &= z - 1) a[ctz128(z)] = Y[ctz128(z)];
        if (ycache.size() < 8) ycache.push_back(a); else ycache[ypos++ % 8] = a; return true; }
    }
    certFail++;
    return false;
  }
};
#endif

// ---------------- packing ----------------
struct Index {
  int ns = 0, W = 0;
  vector<u128> sets; vector<int> span, lo, hi; vector<u64> pt;
  void build(const u128* src, int cnt) {
    ns = cnt; W = max(1, (cnt + 63) / 64);
    sets.assign(src, src + cnt); span.resize(cnt); lo.resize(cnt); hi.resize(cnt);
    pt.assign((size_t)(PHI + 1) * W, 0);
    for (int i = 0; i < cnt; i++) {
      u128 s = sets[i]; lo[i] = ctz128(s); hi[i] = top128(s); span[i] = hi[i] - lo[i];
      for (u128 y = s; y; y &= y - 1) pt[(size_t)ctz128(y) * W + (i >> 6)] |= 1ULL << (i & 63);
    }
  }
};
static Index rootIx;
static vector<u64> rootAv;

static int splitDepth = 1; static bool sub2 = false; static int subPart = 0, subN = 1;   // --subpart r m: only subtasks with sid % m == r (as pack_v2)
// BIG3: SUBHASH=1 or --subhash: subtask sid of a task is in subpart r of m iff splitmix64(task * 2^32 + sid) mod m == r (a sample that does not follow the
// numbering inside a task). splitmix64(x): z = x + 0x9E3779B97F4A7C15; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9; z = (z ^ (z >> 27)) * 0x94D049BB133111EB; z ^ (z >> 31), all mod 2^64.
static bool subHash = getenv("SUBHASH") && atoi(getenv("SUBHASH"));
static inline bool subSel0(long long task, long long sid) {
  if (!subHash) return sid % subN == subPart;
  unsigned long long z = ((unsigned long long)task << 32) + (unsigned long long)sid + 0x9E3779B97F4A7C15ULL; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; z ^= z >> 31;
  return z % (unsigned long long)subN == (unsigned long long)subPart; }
// BIG4 --sublist FILE: the listed pairs (task, sid), sorted. State of a pair: 0 its task was not run here, 1 its task was run and the pair not met (yet),
// 2 met in the numbering of its task's children, 3 reported (task number not in the profile).
static vector<pair<long long, long long>> subList; static vector<atomic<char>>* subState = nullptr; static bool subListOn = false; static string subListFn;
static bool subSkipOn = false; static string subSkipFn; static bool quietSub = false;   // BIG5
static void subSay(FILE* f, const char* fmt, ...) { fputs(subSkipOn ? "subskip: " : "sublist: ", f); va_list ap; va_start(ap, fmt); vfprintf(f, fmt, ap); va_end(ap); }   // BIG5
static inline bool subListTask(long long task) { auto it = lower_bound(subList.begin(), subList.end(), make_pair(task, (long long)-1)); return it != subList.end() && it->first == task; }
static inline void subListRan(long long task) { for (auto it = lower_bound(subList.begin(), subList.end(), make_pair(task, (long long)-1)); it != subList.end() && it->first == task; ++it) { char z = 0; (*subState)[it - subList.begin()].compare_exchange_strong(z, 1); } }
static inline bool subSel(long long task, long long sid) {
  if (subListOn) { auto it = lower_bound(subList.begin(), subList.end(), make_pair(task, sid)); const bool in = it != subList.end() && it->first == task && it->second == sid; if (in) (*subState)[it - subList.begin()].store(2); if (in == subSkipOn) return false; }   // BIG5: --subskip runs the complement
  return subSel0(task, sid); }
static int part = 0, nparts = 1; static long long taskLo = 0, taskHi = LLONG_MAX;
static set<long long> doneTasks; static set<pair<long long, long long>> doneSub;
static FILE* logF = nullptr; static mutex logMu;
static atomic<bool> foundAny(false);
#ifdef FINDRUN
static double cpuT() { timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
#endif /* FINDRUN */
static vector<vector<int>> solution; static mutex solMu;
static chrono::steady_clock::time_point T0;
static double secs() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
static vector<atomic<char>>* claimed = nullptr;
// BIG5E-L --leafsplit M (default 1: the program as it was). Every task is handed out in M parts; part q walks the task as a plain run does and
// decides, in every row it keeps, the leaves at the positions q mod M of the row's list (FamKernel::node). A thread claims (task, part) and
// leaves a task only when all its parts are handed out. One task line per task, when its last part has ended: the packing nodes of part 0,
// the leaves decided and the time summed over the parts. lsOpen: tasks that were started and did not get all their parts (must be 0).
struct LsTask { std::atomic<int> next{0}; int done = 0; bool line = false; long long nodes = 0, leaves = 0; double time = 0; };
static int leafSplit = 1; static vector<LsTask>* lsTasks = nullptr; static long long lsPartsRun = 0, lsOpen = 0, lsFoundTask = -1; static int lsFoundPart = -1; static unsigned long long lsWantSum = 0, lsGotSum = 0;
static FILE* dumpF = nullptr; static long long dumpStride = 1;   // --dumpstride S: dump every S-th leaf (per thread)
static void famDumpLine(const u128& L, long long task, int row, int cost) {   // BIG5B: one kept leaf; the line is built outside the lock
  famDumpN.fetch_add(1, memory_order_relaxed); if (!dumpF) return;
  char b[4096]; int q = snprintf(b, 256, "0 %d", d); for (int j = 0; j < d; j++) q += snprintf(b + q, 16, " %d", T[j]); b[q++] = ' '; b[q++] = '|';
  for (u128 y = L; y; y &= y - 1) { const int v = OUTP(ctz128(y)); b[q++] = ' '; if (v >= 100) b[q++] = (char)('0' + v / 100); if (v >= 10) b[q++] = (char)('0' + v / 10 % 10); b[q++] = (char)('0' + v % 10); }
  q += snprintf(b + q, 64, " | %lld %d %d\n", task, row, cost);
  lock_guard<mutex> g(logMu); if (fwrite(b, 1, q, dumpF) != (size_t)q) famDumpBad = true; }
// ---------------- proof trace (--trace) ----------------
static FILE* traceF = nullptr; static mutex traceMu; static vector<int> traceProf;
static inline u64 leafMix(u128 R) {      // order-independent leaf hash: sum of leafMix over the leaves
  W_ONLY(R = UNSH(R);)
  u64 x = (u64)R * 0x9E3779B97F4A7C15ULL ^ (u64)(R >> 64);
  x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29; return x;
}
static void tVar(string& b, u64 v) { while (v >= 128) { b.push_back((char)((v & 127) | 128)); v >>= 7; } b.push_back((char)v); }
static void tU64(string& b, u64 v) { for (int i = 0; i < 8; i++) b.push_back((char)(v >> (8 * i))); }
static void tMask(string& b, u128 m) { W_ONLY(m = UNSH(m);) tU64(b, (u64)m); tU64(b, (u64)(m >> 64)); }
static void tChunk(char type, long long id, u128 s1, const string& body) {   // one chunk, written atomically
  string c; c.push_back(type); c.push_back((char)traceProf.size()); for (int p : traceProf) c.push_back((char)p);
  tVar(c, id); tMask(c, s1); tVar(c, body.size()); c += body;
  lock_guard<mutex> g(traceMu); fwrite(c.data(), 1, c.size(), traceF); fflush(traceF);
}
static long long wPrune = 0, wLeaf = 0; static bool pairDirect = true; static const int MAXD = 64; 
#ifndef CMAXBIG
#define CMAXBIG 262144
#endif
static const int CMAX0 = 32768; static const int CMAX = CMAXBIG; static int preMax = CMAX0, famMax = CMAXBIG; static std::atomic<long long> bigCnt{0};   // BIG: CMAX0 = limit of the frozen build; preMax (--premax, test only) = limit of the early compact branch; famMax (--fammax) = limit of the family form at a node with two full sets left
static int cliqueMax = 32768, cliqueNF = 5, preNF = 2, lvlPrune = 3;
static long long chFill[2][12], chScan[2][12], chMissT = 0; static int chFromT = -1;   // BIG3: totals of the chain counters
// Clique rules (proofs: Appendix B of the paper); none of these changes the set of leaves:
//   --fep 0|1|2   forced-endpoint filter: off / at clique roots (default) / at clique roots and at every level
//   --look L      endpoint lookahead in the clique levels: 0 off, 1 distinct-endpoint test on suffix masks, 2 also the
//                 span budget and bottleneck tests
//   --looknode L  the distinct-endpoint test at generic nodes (never on numbered children): 0 off, 1 on. The budget and
//                 bottleneck tests are not used there: the trace has no record for them, so with --trace
//                 such a child had to be visited anyway and the node count depended on --trace; without --trace
//                 they gained 1.00x (profile 1) to 1.13x (one profile-0 task).
//   --small N     clique lists of <= N candidates (default 256, max 1024) are enumerated on an explicit index list
//   the older rules (same leaves): --fep 0 --look 0 --looknode 0 --small 0 --cliquenf 4 --cliquemax 16384
static int fepMode = 1, lookC = 2, lookN = 1, smallN = 256;

struct alignas(64) Searcher {
  int NF = 0; u128 covered = 0; vector<u128> stack;
  long long nodes = 0, leaves = 0, taskCounter = 0, subCounter = 0, curTask = -1, tasksRun = 0; long long subRunN = 0, subLeavesN = 0;   // BIG5: subtasks run for the current task, their leaves
  bool countMode = false, found = false;
  int lsPart = 0; bool lsSecond = false;   // BIG5E-L: the part this thread is running; lsSecond: the second solve of a hit
  LeafSolver leaf;
#ifdef USE_HIGHS
  LpFilter lp; vector<u128> lpC;
#endif
  string* tb = nullptr; u64 thash = 0;          // trace buffer of the current task (nullptr = not tracing)
  void tClose(long long l0, u64 h0) { if (tb) { tVar(*tb, leaves - l0); tU64(*tb, thash - h0); } }   // clique: leaf count + hash
  // P5 witness: maximum matching from scratch, then Koenig: Z = vertices reachable from unmatched minima
  // by alternating paths; cover = (minima not in Z) + (maxima in Z), |cover| = matching size < NF
  void tCover(u128 minPts, const u128* adj) {
    int matchOf[WB]; for (int v = 0; v < WB; v++) matchOf[v] = -1;
    u128 matchedL = 0;
    function<bool(int, u128&)> aug = [&](int u, u128& seen) -> bool {
      for (u128 y = adj[u] & ~seen; y; y &= y - 1) { int v = ctz128(y); seen |= B(v); if (matchOf[v] < 0 || aug(matchOf[v], seen)) { matchOf[v] = u; return true; } }
      return false;
    };
    for (u128 y = minPts; y; y &= y - 1) { u128 seen = 0; if (aug(ctz128(y), seen)) matchedL |= B(ctz128(y)); }
    u128 ZL = minPts & ~matchedL, ZR = 0, frontier = ZL;
    while (frontier) {
      u128 nr = 0; for (u128 y = frontier; y; y &= y - 1) nr |= adj[ctz128(y)];
      nr &= ~ZR; ZR |= nr; frontier = 0;
      for (u128 y = nr; y; y &= y - 1) { int v = ctz128(y); if (matchOf[v] >= 0 && !(ZL & B(matchOf[v]))) { ZL |= B(matchOf[v]); frontier |= B(matchOf[v]); } }
    }
    u128 cL = minPts & ~ZL, cR = ZR; string& b = *tb;
    b.push_back('5'); b.push_back((char)(pc(cL) + pc(cR)));
    for (u128 y = cL; y; y &= y - 1) b.push_back((char)OUTP(ctz128(y)));
    for (u128 y = cR; y; y &= y - 1) b.push_back((char)(128 | OUTP(ctz128(y))));
  }
  Index idxPool[MAXD]; vector<u64> availBuf[MAXD], reAvail[MAXD];
  // compact index (<= CMAX candidates)
  u128 cs[CMAX];

  // --share3: leaves produced by one clique context with 2 sets left (rem == 2) are buffered and decided together:
  // the Sidon t-subsets of length <= bmax (max of the leaves' bottleneck bounds) of the union of the leaves are
  // listed once, and each leaf's sf lists are filtered from them. Decisions and their order are unchanged.
  int grpDepth = 0; vector<u128> gR, gA, gB, gC, gD; vector<u128> gL2[WB]; vector<u128> gL[WB], gL3[WB];
  size_t gBase = 0; vector<u128> gTail;   // stack entries above the group's base, per leaf (base..top)
  void grpBegin() { if (grpDepth++ == 0) gBase = stack.size(); }
  void grpEnd() {
    if (--grpDepth > 0) return;
    size_t N = gR.size(); if (!N) return;
    if (N == 1 || found) { for (size_t i = 0; i < N && !found; i++) decide(gR[i], i); gR.clear(); gA.clear(); gB.clear(); gC.clear(); gD.clear(); gTail.clear(); return; }
    int t = T[0], bmax = -1; u128 U = 0;
    for (size_t i = 0; i < N; i++) { U |= gR[i]; bmax = max(bmax, LeafSolver::bottleneck(gR[i], d)); }
    for (int bb = 0; bb <= bmax && bb < WB; bb++) gL[bb].clear();
    int hi = top128(U);
    for (int bb = GOL[t]; bb <= bmax; bb++) for (u128 y = U; y; y &= y - 1) { int q = ctz128(y); if (q + bb > hi) break; if (!(U & B(q + bb))) continue;
      auto cb = [&](u128 A) -> bool { gL[bb].push_back(A << q); return false; }; leaf.enumSets(U >> q, t, cb, bb, bb); }
    for (size_t j0 = 0; j0 < N && !found;) {
      size_t j1 = j0; u128 U2 = 0; int b2 = -1;
      while (j1 < N && gD[j1] == gD[j0]) { U2 |= gR[j1]; b2 = max(b2, LeafSolver::bottleneck(gR[j1], d)); j1++; }
      const vector<u128>* top = gL;
      if (share1) { for (int bb = GOL[t]; bb <= b2; bb++) { gL2[bb].clear(); for (u128 A : gL[bb]) if (!(A & ~U2)) gL2[bb].push_back(A); } top = gL2; }
    for (size_t i0 = j0; i0 < j1 && !found;) {
      size_t i1 = i0; u128 U3 = 0; int b3 = -1;
      while (i1 < j1 && gC[i1] == gC[i0]) { U3 |= gR[i1]; b3 = max(b3, LeafSolver::bottleneck(gR[i1], d)); i1++; }
      const vector<u128>* use = top;
      if (share2) { for (int bb = GOL[t]; bb <= b3; bb++) { gL3[bb].clear(); for (u128 A : top[bb]) if (!(A & ~U3)) gL3[bb].push_back(A); } use = gL3; }
      leaf.preL = use; leaf.preR = share2 ? U3 : U; leaf.preT = t; leaf.preBot = share2 ? b3 : bmax;
      for (size_t i = i0; i < i1 && !found; i++) decide(gR[i], i);
      i0 = i1;
    }
      j0 = j1;
    }
    leaf.preL = nullptr; leaf.preBot = -1;
    gR.clear(); gA.clear(); gB.clear(); gC.clear(); gD.clear(); gTail.clear();
  }
  void decide(u128 R, size_t li) {
    if (leaf.run(R)) {
      found = true; foundAny = true;
      lock_guard<mutex> g(solMu);
      if (solution.empty()) {
        for (size_t i = 0; i < stack.size(); i++) { vector<int> v; for (u128 y = stack[i]; y; y &= y - 1) v.push_back(OUTP(ctz128(y))); solution.push_back(v); }
        size_t w = gTail.size() / gR.size(); for (size_t j = li * w; j < (li + 1) * w; j++) { u128 s2 = gTail[j]; vector<int> v; for (u128 y = s2; y; y &= y - 1) v.push_back(OUTP(ctz128(y))); solution.push_back(v); }
        for (int i = 0; i < leaf.nout; i++) { vector<int> v; for (u128 y = leaf.out[i]; y; y &= y - 1) v.push_back(OUTP(ctz128(y))); solution.push_back(v); }
      }
    }
  }
  CostLeaf cl; FamKernel fam;
  static void logYes(u128 L) { lock_guard<mutex> g(logMu); fprintf(famLog, "0 %d", d); for (int j = 0; j < d; j++) fprintf(famLog, " %d", T[j]); fprintf(famLog, " |"); for (u128 y = L; y; y &= y - 1) fprintf(famLog, " %d", OUTP(ctz128(y))); fprintf(famLog, "\n"); fflush(famLog); }
#ifndef FINDRUN
  bool famUse() const { return famOn && (costReady() || (mixOn() && costCat.t == T[0])) && (famLeafDump || (!leafSkip && !dumpF)) && !tb && KW == 0 && !lpLevels; }
#else /* FINDRUN */
  bool famUse() const { return famOn && (costReady() || ((mixOn() || genOn()) && costCat.t == T[0])) && (famLeafDump || (!leafSkip && !dumpF)) && !tb && KW == 0 && !lpLevels; }
#endif /* FINDRUN */
#ifdef USE_GPU
  GBatch gb; vector<long long> gbTask; vector<vector<u128>> gbStack; vector<unsigned> gbN; vector<GSurv> gbS;
  void gpuFlush() {
    if (gb.nd.empty()) return; double g0 = secs(); gpuRun(gb, gbN, gbS); double g1 = secs(); gpuBatches++; sort(gbS.begin(), gbS.end(), [](const GSurv& x, const GSurv& y) { return x.node != y.node ? x.node < y.node : x.c != y.c ? x.c < y.c : x.d < y.d; });
    struct Rep { double g0, g1; size_t n, s; ~Rep() { if (getenv("GPUSTAT")) { lock_guard<mutex> g(logMu); printf("batch nodes %zu survivors %zu gpu %.2fs cpu %.2fs\n", n, s, g1 - g0, secs() - g1); fflush(stdout); } } } rep{g0, g1, gb.nd.size(), gbS.size()}; gpuSurv += (long long)gbS.size(); fam.stock = &leaf;
    for (size_t i = 0; i < gb.nd.size(); i++) { (*gpuTask)[gbTask[i]] += gbN[i]; fam.pairs += gbN[i]; leaves += gbN[i]; }
    for (auto& z : gbS) { const GNode& N = gb.nd[z.node]; auto at = [&](int j) { return ((u128)gb.h[N.pOff + j] << 64) | gb.l[N.pOff + j]; }; u128 R = ((u128)N.rh << 64) | N.rl, c = at(z.c), e = at(z.d); fam.tl = N.tl; fam.wl = N.wl; fam.nt = N.pad;
      if (fam.one(R, N.W, N.m, c, e)) { gpuYes++; if (famLog) { logYes(R & ~c & ~e); continue; }
        size_t keep = stack.size(); vector<u128> sv(stack.begin(), stack.end()); stack.assign(gbStack[z.node].begin(), gbStack[z.node].end()); stack.push_back(c); stack.push_back(e); famOn = false; leafAt(R & ~c & ~e); stack.assign(sv.begin(), sv.end()); (void)keep; if (found) break; } }
    gb.clear(); gbTask.clear(); gbStack.clear();
  }
#endif
  // BIG5C: the hit line. When the rule answers "feasible" for a leaf (the callback in famNode), one line is written at once to stdout and to the
  // log, before the leaf is solved again for its classes (leafAt). If leafAt comes back without classes, the two answers disagree: a second
  // line is written and the process ends with status 4 without a RESULT line, so that such a unit cannot be read as "none".
  //   HIT task <task> sub <subtask or -1> row <row> cost <W> cap <W/d> fullcost <F> : 0 <d> <T1> .. <Td> | <points of the leaf> | full {..} {..} ..
  // task, sub: as in the log lines; row: the number that --famrow and the row switches count in this node; W: cost of the leaf's points;
  // F: cost of the full sets (what --hotrows and --hotleaves compare with S). From "0 <d>" on the line is a leaf line (--leaffile, --leaflist:
  // both readers stop at the second bar); the sets after "full" are the full sets of the leaf. With --famlog the line is printed too (and the
  // leaf written to that file as before); the search then goes on as it does today with that switch.
  int hitRow = -1;
  void hitSay(FILE* f, const char* head, u128 L) {
    const int W = costCat.costOf(L);
    fprintf(f, "%s task %lld sub %lld row %d cost %d cap %d fullcost %d : 0 %d", head, curTask, sub2 ? subCounter - 1 : -1LL, hitRow, W, W / d, costCat.costOf(ALL) - W, d);
    for (int j = 0; j < d; j++) fprintf(f, " %d", T[j]);
    fprintf(f, " |"); for (u128 y = L; y; y &= y - 1) fprintf(f, " %d", OUTP(ctz128(y)));
    fprintf(f, " | full"); for (u128 s : stack) { fprintf(f, " {"); bool fst = true; for (u128 y = s; y; y &= y - 1) { fprintf(f, "%s%d", fst ? "" : ",", OUTP(ctz128(y))); fst = false; } fprintf(f, "}"); }
    fprintf(f, "\n"); fflush(f); }
  void hitLine(u128 L, int c) { hitRow = -1; for (int q = 0; q < fam.P.n; q++) if (fam.P.tag[q] == c) { hitRow = q; break; }
    lock_guard<mutex> g(logMu); hitSay(stdout, "HIT", L); if (logF) hitSay(logF, "HIT", L); }
  void hitFail(u128 L) { { lock_guard<mutex> g(logMu); hitSay(stdout, "HIT NOT CONFIRMED by the second solve", L); if (logF) hitSay(logF, "HIT NOT CONFIRMED by the second solve", L); }
    fflush(nullptr); _exit(4); }
  void famNode(long long left, u128 R) {        // fam.P is filled by the caller (key order)
#ifdef USE_GPU
    if (gpuOn) {
      if (gb.nd.size() + 1 > (size_t)GP_NODES || gb.l.size() + fam.P.n > GP_CAND) gpuFlush(); if (found) return;
      GNode N{}; N.rl = (u64)R; N.rh = (u64)(R >> 64); N.pOff = (int)gb.l.size(); N.pN = fam.P.n; N.m = d; N.tl = mixOn() ? T[d - 1] : 0; N.wl = mixOn() ? costCat.lastMin : 0; N.pad = mixOn() ? mixN() : 1; N.left = (int)left; N.W = costCat.costOf(R);
      gb.nd.push_back(N); gbTask.push_back(curTask); gbStack.emplace_back(stack.begin(), stack.end()); fam.nodes++;
      for (int i = 0; i < fam.P.n; i++) { gb.l.push_back(fam.P.lo[i]); gb.h.push_back(fam.P.hi[i]); gb.s.push_back(csp[fam.P.tag[i]]); gb.c.push_back(costCat.costOf(((u128)fam.P.hi[i] << 64) | fam.P.lo[i])); }
      return; }
#endif
#ifndef FINDRUN
    fam.rowR = famRowR; fam.rowN = famRowN; fam.rowTask = curTask; fam.stock = &leaf; if (mixOn()) { fam.tl = T[d - 1]; fam.wl = costCat.lastMin; fam.nt = mixN(); } else fam.tl = 0; long long p0 = fam.pairs;
#else /* FINDRUN */
    fam.gen = genOn(); fam.rowR = famRowR; fam.rowN = famRowN; fam.rowTask = curTask; fam.stock = &leaf; if (mixOn()) { fam.tl = T[d - 1]; fam.wl = costCat.lastMin; fam.nt = mixN(); } else fam.tl = 0; long long p0 = fam.pairs;
#endif /* FINDRUN */
    const long long q0 = fam.leavesPk + fam.leavesOld + fam.leavesFree;   // BIG5E-L
    if (!famLeafDump) fam.chainSet(stack.data(), (int)stack.size(), R, ALL);   // BIG3: the lists of the prefixes above this node
    fam.node(R, d, left, csp, [&](int c, int e) { if (famLog) { stack.push_back(cs[c]); stack.push_back(cs[e]); hitLine(R & ~cs[c] & ~cs[e], c); stack.pop_back(); stack.pop_back(); logYes(R & ~cs[c] & ~cs[e]); return false; }   // BIG5C: the hit line also with --famlog
      stack.push_back(cs[c]); stack.push_back(cs[e]); famOn = false; lsSecond = true; hitLine(R & ~cs[c] & ~cs[e], c); leafAt(R & ~cs[c] & ~cs[e]); if (!found) hitFail(R & ~cs[c] & ~cs[e]); stack.pop_back(); stack.pop_back(); return (bool)found; });   // BIG5C: the hit line; a hit that leafAt does not confirm ends the process
    leaves += leafSplit > 1 ? fam.leavesPk + fam.leavesOld + fam.leavesFree - q0 : fam.pairs - p0;   // BIG5E-L: with --leafsplit the leaves this part decided
  }
  void leafAt(u128 R) {
    if (lsPart && !lsSecond) return;   // BIG5E-L: a leaf outside the family form is decided in part 0 only
    if (leafListOn && !leafListed(R)) { leafListSkipped.fetch_add(1, memory_order_relaxed); return; }   // BIG5: leaf filter of the one-leaf path
    leaves++;
    if ((rowListOn || rowCostMode || leafCostMode) && famOn) rowOutside.fetch_add(1, memory_order_relaxed);   // BIG5: a leaf outside the family form
    if (tb) thash += leafMix(R);
    if (dumpF && !famLeafDump && leaves % dumpStride == 0) { lock_guard<mutex> g(logMu); fprintf(dumpF, "0 %d", d); for (int j = 0; j < d; j++) fprintf(dumpF, " %d", T[j]); fprintf(dumpF, " |"); for (u128 y = R; y; y &= y - 1) fprintf(dumpF, " %d", OUTP(ctz128(y))); fprintf(dumpF, "\n"); }
    for (int kk = 0; kk < KW; kk++) {         // the short classes' total weight is W(R)
      long long WR = 0; for (u128 z = R; z; z &= z - 1) WR += wv[kk][ctz128(z)];
      if (WR < shortMinW[kk] || WR > shortMaxW[kk]) { wLeaf++; return; }
    }
    if (locOk() && wOf(R) < locFloor(R, d)) { locCutLeaves++; return; }
    if (leafSkip) return;
    if (grpDepth > 0) { size_t z = stack.size(); gR.push_back(R); gA.push_back(stack[z - 2]); gB.push_back(stack[z - 1]); gC.push_back(z >= 3 ? stack[z - 3] : 0); gD.push_back(z >= 4 ? stack[z - 4] : 0); for (size_t j = gBase; j < z; j++) gTail.push_back(stack[j]); return; }
    if (costReady()) { cl.stock = &leaf; if (cl.run(R, d)) { if (famLog) { logYes(R); return; } leaf.nout = cl.nout; for (int i = 0; i < cl.nout; i++) leaf.out[i] = cl.out[i]; } else return; }
    else if (!leaf.run(R)) return;
    {
      found = true; foundAny = true;
      lock_guard<mutex> g(solMu);
      if (solution.empty()) {
        for (u128 s : stack) { vector<int> v; for (u128 y = s; y; y &= y - 1) v.push_back(OUTP(ctz128(y))); solution.push_back(v); }
        for (int i = 0; i < leaf.nout; i++) { vector<int> v; for (u128 y = leaf.out[i]; y; y &= y - 1) v.push_back(OUTP(ctz128(y))); solution.push_back(v); }
      }
    }
  }
  // Direct enumeration of all NF-subsets of pairwise disjoint candidates of the live list (= all leaves
  // below this node; the list is in key order, spans non-decreasing). Adjacency rows "later and disjoint"
  // are computed lazily from a point -> candidate bit index. P3 span budget applied at every level.
  bool bigFam = false;   // BIG: this compact() call is a family node above the old limit
  int cm = 0, cW = 0; int csp[CMAX]; unsigned char clo[CMAX], chi[CMAX]; int cwS[CMAX][4]; vector<u64> cadj; vector<char> cdone; u64 crows[WB][CMAX / 64];
  long long cbudget = LLONG_MAX; int clast[WB]; int cM1 = WB1;   // cM1 = (set size) - 1   // clast[v] = last index with span <= v (-1 if none)
  const u64* adjOf(int i) {
    u64* o = &cadj[(size_t)i * cW];
    if (cdone[i]) return o;
    cdone[i] = 1;
    for (int w = 0; w < cW; w++) o[w] = (w < (i >> 6)) ? 0 : ~0ULL;
    o[i >> 6] = (i & 63) == 63 ? 0 : (~0ULL << ((i & 63) + 1));
    if (cm & 63) o[cW - 1] &= (1ULL << (cm & 63)) - 1;
    for (u128 y = cs[i]; y; y &= y - 1) { const u64* r = crows[ctz128(y)]; for (int w = (i >> 6); w < cW; w++) o[w] &= ~r[w]; }
    return o;
  }
  // Endpoint lookahead. A set c of span sc has been chosen first (key order: spans non-decreasing); r1 more
  // pairwise disjoint sets, all later than c and disjoint from c, are needed. a / b = supersets of the minima /
  // maxima of those later sets (minima and maxima of the later candidates, minus the points of c).
  // Returns 1 if r1 distinct minima or r1 distinct maxima do not exist (P2 on the child list), 2 (only if x) if
  //   budget:     (r1 largest of b) - (r1 smallest of a) < r1 * sc   (the r1 sets have distinct minima and maxima,
  //               so their span sum is <= the left side, and each span is >= sc), or
  //   bottleneck: T_i - S_i < sc for some i, S = the r1 smallest of a, T = the r1 largest of b, both ascending
  //               (the i-th smallest chosen minimum is >= S_i; the r1-i+1 sets with the largest minima all have
  //               maximum >= that minimum + sc, so the i-th smallest chosen maximum, which is <= T_i, is >= S_i + sc).
  // In every case no r1 such sets exist, so no leaf lies below c: the leaf set is unchanged.
  static inline int endTest(u128 a, u128 b, int r1, int sc, bool x) {
    if (pc(a) < r1 || pc(b) < r1) return 1;
    if (!x) return 0;
    int Sv[16], Tv[16]; long long tp = 0, bt = 0; u128 y = b;
    for (int i = 0; i < r1; i++) { int q = top128(y); Tv[r1 - 1 - i] = q; tp += q; y &= ~Bt(q); }
    y = a; for (int i = 0; i < r1; i++) { Sv[i] = ctz128(y); bt += Sv[i]; y &= y - 1; }
    if (tp - bt < (long long)r1 * sc) return 2;
    for (int i = 0; i < r1; i++) if (Tv[i] - Sv[i] < sc) return 2;
    return 0;
  }
  vector<u128> sufA[17], sufB[17], nsA[MAXD], nsB[MAXD];   // suffix endpoint masks per clique level / per generic depth
  // The same enumeration on an explicit index list (key order) for short lists (<= --small candidates): the
  // bitset levels cost O(words of the root list) per pass whatever the list length; here every pass is O(list)
  // and the child list is built by direct disjointness tests. Same rules as cliqueRec (P2, FEP, P3, lookahead,
  // span limit of the later sets), so the same leaves. Not used with --weights, --lp or --nopairdirect.
  static const int SMALLMAX = 1024;
  static inline int smallLim() { return (KW || lpLevels || !pairDirect) ? 0 : smallN; }
  int locB = INT_MAX, locAcc = 0;   // locMode 1: budget fixed at the clique record, weight of the 13-sets chosen below it
  void cliqueSmall(int rem, const int* id0, int k2, long long left, u128 R, bool fresh = false) {
    if (rem == (share1 ? 4 : share2 ? 3 : 2) && shareOk()) { grpBegin(); cliqueSmall0(rem, id0, k2, left, R, fresh); grpEnd(); return; }
    cliqueSmall0(rem, id0, k2, left, R, fresh);
  }
  void cliqueSmall0(int rem, const int* id0, int k2, long long left, u128 R, bool fresh = false) {
    if (rem == 1) {
      for (int i = 0; i < k2 && !found; i++) { int c = id0[i]; if (csp[c] > left) return; stack.push_back(cs[c]); leafAt(R & ~cs[c]); stack.pop_back(); }
      return;
    }
    if (rem == 2 && famUse()) { fam.P.room(k2); for (int i = 0; i < k2; i++) { u128 z = cs[id0[i]]; FL_PUT(fam.P, i, z); fam.P.tag[i] = id0[i]; } fam.P.n = k2; famNode(left, R); return; }
    int lbs = INT_MAX; if (rem == 2 && locOk()) lbs = locMode == 1 ? locB - locAcc : wOf(R) - locFloor(R, d);
    if (rem == 2) {
      for (int i = 0; i < k2 && !found; i++) {
        int c = id0[i]; if ((long long)csp[c] * 2 > left) return;
        u128 sc = cs[c];
        for (int j = i + 1; j < k2 && !found; j++) {
          int d2 = id0[j]; if (csp[c] + csp[d2] > left) break;
          if (sc & cs[d2]) continue;
          if (lbs != INT_MAX && wOf(sc) + wOf(cs[d2]) > lbs) { locCutPairs++; continue; } stack.push_back(sc); stack.push_back(cs[d2]); leafAt(R & ~sc & ~cs[d2]); stack.pop_back(); stack.pop_back();
        }
      }
      return;
    }
    int id[SMALLMAX], msp[WB]; u128 mn = 0, mx = 0;
    for (int i = 0; i < k2; i++) { int c = id0[i]; id[i] = c; int l = clo[c]; if (!(mn & Bt(l))) { mn |= Bt(l); msp[l] = csp[c]; } mx |= Bt(chi[c]); }
    if (pc(mn) < rem || pc(mx) < rem) return;
    if (fepMode >= 2 && !fresh) for (;;) {
      int ea = pc(mn) - rem, eb = pc(mx) - rem, k3 = 0; u128 mn2 = 0, mx2 = 0;
      if (ea >= cM1 && eb >= cM1) break;
      for (int i = 0; i < k2; i++) {
        int c = id[i], l = clo[c], h = chi[c];
        if (pc(cs[c] & mn & ~Bt(l)) > ea || pc(cs[c] & mx & ~Bt(h)) > eb) continue;
        id[k3++] = c; if (!(mn2 & Bt(l))) { mn2 |= Bt(l); msp[l] = csp[c]; } mx2 |= Bt(h);
      }
      mn = mn2; mx = mx2;
      if (pc(mn) < rem || pc(mx) < rem) return;
      if (k3 == k2) break;
      k2 = k3;
    }
    { long long top = 0, bot = 0, low = 0; u128 y = mx;
      for (int i = 0; i < rem; i++) { int q = top128(y); top += q; y &= ~Bt(q); }
      y = mn; for (int i = 0; i < rem; i++) { bot += ctz128(y); y &= y - 1; }
      if (top - bot < left) left = top - bot;
      int vals[WB], nv = 0; for (u128 z = mn; z; z &= z - 1) vals[nv++] = msp[ctz128(z)];
      if (nv > rem) nth_element(vals, vals + rem - 1, vals + nv);
      for (int i = 0; i < rem; i++) low += vals[i];
      if (low > left) return; }
    u128 SA[SMALLMAX], SB[SMALLMAX];
    if (lookC) { u128 a = 0, b = 0; for (int i = k2 - 1; i >= 0; i--) { int c = id[i]; SA[i] = a; SB[i] = b; a |= Bt(clo[c]); b |= Bt(chi[c]); } }
    int lb3 = INT_MAX, lmin3 = 0;
    if (rem >= 3 && locOk()) { lb3 = locMode == 1 ? locB - locAcc : wOf(R) - locFloor(R, d); lmin3 = INT_MAX; for (int i = 0; i < k2; i++) lmin3 = min(lmin3, wOf(cs[id[i]])); }
    int sub[SMALLMAX];
    for (int i = 0; i < k2 && !found; i++) {
      int c = id[i];
      if ((long long)csp[c] * rem > left) return;
      if (lb3 != INT_MAX && wOf(cs[c]) + (rem - 1) * lmin3 > lb3) { locCutPairs++; continue; }
      long long lim = left - (long long)(rem - 1) * csp[c];        // every later set has span <= lim
      u128 sc = cs[c];
      if (lookC && endTest(SA[i] & ~sc, SB[i] & ~sc, rem - 1, csp[c], lookC >= 2)) continue;
      int n2 = 0;
      for (int j = i + 1; j < k2; j++) { int d2 = id[j]; if (csp[d2] > lim) break; if (!(sc & cs[d2])) sub[n2++] = d2; }
      if (n2 < rem - 1) continue;
      stack.push_back(sc);
      { int wc = locMode == 1 ? wOf(sc) : 0; locAcc += wc; cliqueSmall(rem - 1, sub, n2, left - csp[c], R & ~sc); locAcc -= wc; }
      stack.pop_back();
    }
  }
  // left = span budget still available for the rem sets to be chosen. P is modified in place (FEP at levels);
  // fresh = the list has just been filtered by compact(); only the words [from >> 6, we) of P are meaningful
  // (a child's candidates lie at or below the parent's hiIdx, and its own hiIdx is not larger)
  void cliqueRec(int rem, u64* P, int from, int we, long long left, u128 R, bool fresh = false) {
    if (rem == (share1 ? 4 : share2 ? 3 : 2) && shareOk()) { grpBegin(); cliqueRec0(rem, P, from, we, left, R, fresh); grpEnd(); return; }
    cliqueRec0(rem, P, from, we, left, R, fresh);
  }
  void cliqueRec0(int rem, u64* P, int from, int we, long long left, u128 R, bool fresh = false) {
    // choose rem more sets from P (bits >= from)
#ifdef USE_HIGHS
    if (rem == 2 && (lpLevels & 1) && !countMode) {
      lpC.clear(); for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) { int c = (w << 6) + __builtin_ctzll(x); if (c >= from && csp[c] <= left) lpC.push_back(cs[c]); }
      if ((int)lpC.size() >= lpMin2 && lp.prune(R, lpC, 2, leaf)) return;
    }
#endif
    if (rem == 1) {
      for (int w = from >> 6; w < we && !found; w++) for (u64 x = P[w]; x && !found; x &= x - 1) {
        int c = (w << 6) + __builtin_ctzll(x);
        if (csp[c] > left) return;
        stack.push_back(cs[c]); leafAt(R & ~cs[c]); stack.pop_back();
      }
      return;
    }
    if (rem >= lvlPrune) {
      // P2 / P3 on the candidates of this level: rem disjoint sets need rem distinct minima and maxima,
      // and their span sum is <= (rem largest maxima) - (rem smallest minima), >= sum of the rem smallest
      // per-minimum spans (spans of disjoint sets with distinct minima)
      u128 mn = 0, mx = 0; int msp[WB];
      for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) {
        int c = (w << 6) + __builtin_ctzll(x); int l = clo[c];
        if (!(mn & Bt(l))) { mn |= Bt(l); msp[l] = csp[c]; }      // list order = span order: first is smallest
        mx |= Bt(chi[c]);
      }
      if (pc(mn) < rem || pc(mx) < rem) return;
      if (fepMode >= 2 && !fresh) {
        // forced-endpoint filter (proof at compact()) on the list of this level, to its fixed point: a candidate
        // that contains more than (#minima - rem) minima of the level other than its own, or the same for maxima,
        // is in no rem-clique of the level and is removed from P
        for (;;) {
          int ea = pc(mn) - rem, eb = pc(mx) - rem; bool ch = false; u128 mn2 = 0, mx2 = 0;
          if (ea >= cM1 && eb >= cM1) break;              // a set has only cM1 points besides its minimum (maximum)
          for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) {
            int c = (w << 6) + __builtin_ctzll(x); int l = clo[c], h = chi[c];
            if (pc(cs[c] & mn & ~Bt(l)) > ea || pc(cs[c] & mx & ~Bt(h)) > eb) { P[w] &= ~(1ULL << (c & 63)); ch = true; continue; }
            if (!(mn2 & Bt(l))) { mn2 |= Bt(l); msp[l] = csp[c]; }
            mx2 |= Bt(h);
          }
          mn = mn2; mx = mx2;
          if (pc(mn) < rem || pc(mx) < rem) return;
          if (!ch) break;
        }
      }
      long long top = 0, bot = 0, low = 0; u128 y = mx;
      for (int i = 0; i < rem; i++) { int q = top128(y); top += q; y &= ~Bt(q); }
      y = mn; for (int i = 0; i < rem; i++) { bot += ctz128(y); y &= y - 1; }
      if (top - bot < left) left = top - bot;
      int vals[WB], nv = 0; for (u128 z = mn; z; z &= z - 1) vals[nv++] = msp[ctz128(z)];
      if (nv > rem) nth_element(vals, vals + rem - 1, vals + nv);
      for (int i = 0; i < rem; i++) low += vals[i];
      if (low > left) return;
      // weights: the rem future full sets have total weight W(R) - (weight of the short classes), which lies
      // in [W(R) - shortMaxW, W(R) - shortMinW]; it is also between the sums of the rem smallest / largest
      // candidate weights of this level
      for (int kk = 0; kk < KW; kk++) {
        long long WR = 0; for (u128 z = R; z; z &= z - 1) WR += wv[kk][ctz128(z)];
        int sm[8], lg[8], ns = 0;
        for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) {
          int v = cwS[(w << 6) + __builtin_ctzll(x)][kk];
          if (ns < rem) { sm[ns] = v; lg[ns] = v; ns++; continue; }
          int im = 0, il = 0; for (int i = 1; i < rem; i++) { if (sm[i] > sm[im]) im = i; if (lg[i] < lg[il]) il = i; }
          if (v < sm[im]) sm[im] = v; if (v > lg[il]) lg[il] = v;
        }
        long long sMin = 0, sMax = 0; for (int i = 0; i < rem; i++) { sMin += sm[i]; sMax += lg[i]; }
        if (sMin > WR - shortMinW[kk] || sMax < WR - shortMaxW[kk]) { wPrune++; return; }
      }
    }
    if (rem == 2 && (bigFam || famUse())) { int q = 0; fam.P.room(cm); for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) { int c = (w << 6) + __builtin_ctzll(x); FL_PUT(fam.P, q, cs[c]); fam.P.tag[q++] = c; } fam.P.n = q; famNode(left, R); return; }
    int lbud = INT_MAX; if (rem == 2 && locOk()) lbud = locMode == 1 ? locB - locAcc : wOf(R) - locFloor(R, d);
    if (rem == 2 && pairDirect) {                     // last two sets from a short list: direct disjointness tests
      int id[64], k2 = 0; bool big = false;
      for (int w = from >> 6; w < we && !big; w++) for (u64 x = P[w]; x; x &= x - 1) { if (k2 == 64) { big = true; break; } id[k2++] = (w << 6) + __builtin_ctzll(x); }
      if (!big) {
        for (int i = 0; i < k2 && !found; i++) {
          int c = id[i]; if ((long long)csp[c] * 2 > left) return;
          u128 sc = cs[c];
          for (int j = i + 1; j < k2 && !found; j++) {
            int d2 = id[j]; if (csp[c] + csp[d2] > left) break;
            if (sc & cs[d2]) continue;
            if (lbud != INT_MAX && wOf(sc) + wOf(cs[d2]) > lbud) { locCutPairs++; continue; } stack.push_back(sc); stack.push_back(cs[d2]); leafAt(R & ~sc & ~cs[d2]); stack.pop_back(); stack.pop_back();
          }
        }
        return;
      }
    }
    int lb3 = INT_MAX, lmin3 = 0;
    if (rem >= 3 && locOk()) { lb3 = locMode == 1 ? locB - locAcc : wOf(R) - locFloor(R, d); lmin3 = INT_MAX; for (int w = from >> 6; w < we; w++) for (u64 x = P[w]; x; x &= x - 1) lmin3 = min(lmin3, wOf(cs[(w << 6) + __builtin_ctzll(x)])); if (lmin3 == INT_MAX) lmin3 = 0; }
    const bool lk = lookC && rem >= 3; const u128* SA = nullptr; const u128* SB = nullptr;
    if (lk) {          // SA[c] / SB[c] = minima / maxima of the candidates of this level after c
      if ((int)sufA[rem].size() < cm) { sufA[rem].resize(cm); sufB[rem].resize(cm); }
      u128 a = 0, b = 0; u128* wa = sufA[rem].data(); u128* wb = sufB[rem].data();
      for (int w = we - 1; w >= (from >> 6); w--) for (u64 x = P[w]; x;) { int bi = 63 - __builtin_clzll(x); x &= ~(1ULL << bi); int c = (w << 6) + bi; wa[c] = a; wb[c] = b; a |= Bt(clo[c]); b |= Bt(chi[c]); }
      SA = wa; SB = wb;
    }
    u64 Q[CMAX / 64]; const int sl = smallLim();
    for (int w = from >> 6; w < we && !found; w++) for (u64 x = P[w]; x && !found; x &= x - 1) {
      int c = (w << 6) + __builtin_ctzll(x);
      if ((long long)csp[c] * rem > left) return;
      if (lb3 != INT_MAX && wOf(cs[c]) + (rem - 1) * lmin3 > lb3) { locCutPairs++; continue; }
      // every later set has span <= left - (rem-1)*span(c): only words up to that index matter
      long long lim = left - (long long)(rem - 1) * csp[c];
      int hiIdx = lim >= WB1 ? cm - 1 : clast[lim];
      if (hiIdx <= c) continue;
      int hw = hiIdx >> 6;
      if (lk && endTest(SA[c] & ~cs[c], SB[c] & ~cs[c], rem - 1, csp[c], lookC >= 2)) continue;   // before the adjacency row is built
      const u64* A = adjOf(c);
      if (rem == 2) {                                  // fused last level
        int wc0 = lbud != INT_MAX ? wOf(cs[c]) : 0; if (wc0 > lbud) { locCutPairs++; continue; } stack.push_back(cs[c]); u128 R2 = R & ~cs[c];
#ifdef USE_HIGHS
        if ((lpLevels & 2) && !countMode) {
          lpC.clear(); for (int w2 = c >> 6; w2 <= hw; w2++) for (u64 y = P[w2] & A[w2]; y; y &= y - 1) { int d2 = (w2 << 6) + __builtin_ctzll(y); if (d2 > hiIdx) break; lpC.push_back(cs[d2]); }
          if ((int)lpC.size() >= max(1, lpMin1) && lp.prune(R2, lpC, 1, leaf)) { stack.pop_back(); continue; }
        }
#endif
        for (int w2 = c >> 6; w2 <= hw && !found; w2++) for (u64 y = P[w2] & A[w2]; y && !found; y &= y - 1) {
          int d2 = (w2 << 6) + __builtin_ctzll(y);
          if (d2 > hiIdx) break;
          if (lbud != INT_MAX && wc0 + wOf(cs[d2]) > lbud) { locCutPairs++; continue; } stack.push_back(cs[d2]); leafAt(R2 & ~cs[d2]); stack.pop_back();
        }
        stack.pop_back();
        continue;
      }
      int cnt = 0;
      for (int w2 = c >> 6; w2 < hw; w2++) { Q[w2] = P[w2] & A[w2]; cnt += __builtin_popcountll(Q[w2]); }
      Q[hw] = P[hw] & A[hw]; if ((hiIdx & 63) != 63) Q[hw] &= (1ULL << ((hiIdx & 63) + 1)) - 1;   // nothing beyond hiIdx
      cnt += __builtin_popcountll(Q[hw]);
      if (cnt < rem - 1) continue;
      stack.push_back(cs[c]);
      if (cnt <= sl) {                                 // short child list: continue on an explicit index list
        int ids[SMALLMAX], q = 0;
        for (int w2 = c >> 6; w2 <= hw; w2++) for (u64 y = Q[w2]; y; y &= y - 1) ids[q++] = (w2 << 6) + __builtin_ctzll(y);
        int wc = locMode == 1 ? wOf(cs[c]) : 0; locAcc += wc; cliqueSmall(rem - 1, ids, q, left - csp[c], R & ~cs[c]); locAcc -= wc;
      } else { int wc = locMode == 1 ? wOf(cs[c]) : 0; locAcc += wc; cliqueRec(rem - 1, Q, c + 1, hw + 1, left - csp[c], R & ~cs[c]); locAcc -= wc; }
      stack.pop_back();
    }
  }
  void compact(const Index* ix, const u64* av, int wl, int wh, long long budget = LLONG_MAX) {
    int m = 0;
    for (int w = wl; w <= wh; w++) for (u64 x = av[w]; x; x &= x - 1) { int i = (w << 6) + __builtin_ctzll(x); csp[m] = ix->span[i]; clo[m] = ix->lo[i]; chi[m] = ix->hi[i]; cs[m] = ix->sets[i];
      for (int kk = 0; kk < KW; kk++) { int ws = 0; for (u128 y = cs[m]; y; y &= y - 1) ws += wv[kk][ctz128(y)]; cwS[m][kk] = ws; }
      m++; }
    // the last set has span <= budget - (NF-1) * (smallest span)
    if (budget < LLONG_MAX) while (m > 0 && (long long)csp[0] * (NF - 1) + csp[m - 1] > budget) m--;
    if (m < NF) return;
    bool fresh = false;
    if (fepMode >= 1 && NF >= 2) {
      // Forced-endpoint filter (FEP). Let A = the set of minima of the list, e = |A| - NF. NF pairwise disjoint
      // sets of the list have NF distinct minima, all in A. If X is one of them, the other NF-1 minima are points
      // of sets disjoint from X, so they lie in A \ X: |A \ X| >= NF-1, and min X is in A and in X, hence
      // |(A and X) \ {min X}| <= |A| - 1 - (NF-1) = e. A candidate with more than e minima of the list besides its
      // own is therefore in no NF-clique and is deleted; the same holds for maxima. Deleting shrinks A, so the
      // rule is iterated to its fixed point. The P3 budget (NF largest maxima - NF smallest minima, an upper
      // bound on the span sum of every NF-clique of the list) only decreases with the list and is re-applied to
      // cut the tail: a last set of span > budget - (NF-1) * (smallest span) is in no NF-clique.
      // Only sets that lie in no NF-clique are removed: the leaves below this node are unchanged.
      cM1 = pc(cs[0]) - 1;
      for (;;) {
        u128 a = 0, b = 0; for (int i = 0; i < m; i++) { a |= B(clo[i]); b |= B(chi[i]); }
        int ea = pc(a) - NF, eb = pc(b) - NF;
        if (ea < 0 || eb < 0) return;
        { long long tp = 0, bt = 0; u128 y = b; for (int i = 0; i < NF; i++) { int q = top128(y); tp += q; y &= ~B(q); }
          y = a; for (int i = 0; i < NF; i++) { bt += ctz128(y); y &= y - 1; }
          if (tp - bt < budget) budget = tp - bt; }
        int m2 = (ea >= cM1 && eb >= cM1) ? m : 0;    // a set has only cM1 points besides its minimum (maximum)
        if (!m2) for (int i = 0; i < m; i++) {
          if (pc(cs[i] & a & ~B(clo[i])) > ea || pc(cs[i] & b & ~B(chi[i])) > eb) continue;
          if (m2 != i) { csp[m2] = csp[i]; clo[m2] = clo[i]; chi[m2] = chi[i]; cs[m2] = cs[i]; for (int kk = 0; kk < KW; kk++) cwS[m2][kk] = cwS[i][kk]; }
          m2++;
        }
        while (m2 > 0 && (long long)csp[0] * (NF - 1) + csp[m2 - 1] > budget) m2--;     // csp[0]: smallest surviving span
        if (m2 < NF) return;
        if (m2 == m) break;
        m = m2;
      }
      fresh = true;
    }
    cm = m; cW = (m + 63) / 64; cbudget = budget;
    locUseRec = false;
    if (locMode == 1) { locAcc = 0; locB = INT_MAX; if (locOk()) { u128 R0 = ALL & ~covered; locB = wOf(R0) - locFloor(R0, d); locRec.clear(); for (auto& p : locPool) if (!(p.second & ~R0)) locRec.push_back(p); locUseRec = true; } }
    if (NF >= 2 && m <= smallLim()) { int ids[SMALLMAX]; for (int i = 0; i < m; i++) ids[i] = i; cliqueSmall(NF, ids, m, budget, ALL & ~covered, fresh); return; }
    { int j = -1; for (int v = 0; v < WB; v++) { while (j + 1 < m && csp[j + 1] <= v) j++; clast[v] = j; } }
    u128 unc = ALL & ~covered;
    if (NF == 1) { for (int a = 0; a < m && !found; a++) { stack.push_back(cs[a]); leafAt(unc & ~cs[a]); stack.pop_back(); } return; }
    if (!bigFam) {   // BIG: the family form needs no adjacency rows
    u128 used = 0; for (int i = 0; i < m; i++) used |= cs[i];
    for (u128 y = used; y; y &= y - 1) { int p = ctz128(y); for (int w = 0; w < cW; w++) crows[p][w] = 0; }
    for (int i = 0; i < m; i++) for (u128 y = cs[i]; y; y &= y - 1) crows[ctz128(y)][i >> 6] |= 1ULL << (i & 63);
    if (cadj.size() < (size_t)m * cW) cadj.resize((size_t)m * cW);
    cdone.assign(m, 0);
    }
    u64 P[CMAX / 64]; for (int w = 0; w < cW; w++) P[w] = ~0ULL; if (m & 63) P[cW - 1] = (1ULL << (m & 63)) - 1;
    cliqueRec(NF, P, 0, cW, budget, unc, fresh);
  }
  void runNode(int depth, const Index* ix, const u64* av) {
    nodes++;
    u128 unc = ALL & ~covered;
    if (NF == 0) { if (tb) tb->push_back('L'); leafAt(unc); return; }
    int W = ix->W, wl = 0, wh = W - 1;
    while (wl < W && !av[wl]) wl++;
    while (wh >= wl && !av[wh]) wh--;
    if (wl > wh) { if (tb) tb->push_back('0'); return; }
    int tot = 0; for (int w = wl; w <= wh; w++) tot += __builtin_popcountll(av[w]);
    if (tot < NF) { if (tb) tb->push_back('0'); return; }                                   // P0'
    // children of this node carry task/subtask numbers -> must reproduce pack_v2 exactly
    bool numbered = depth < splitDepth + (sub2 ? 1 : 0);
    bool rootRefl = useRefl && stack.empty();
    const bool fbig = !numbered && !rootRefl && NF == 2 && tot <= famMax && famUse();   // BIG
    if (!numbered && !rootRefl && NF <= preNF && (tot <= preMax || fbig)) {
      long long l0 = leaves; u64 h0 = thash; if (tb) tb->push_back('c');
      bigFam = fbig && tot > preMax; if (bigFam && !lsPart) bigCnt++; compact(ix, av, wl, wh); bigFam = false; locUseRec = false; tClose(l0, h0); return;
    }
    // one pass over the live candidates: P2 (distinct minima/maxima), P5 ((min,max) matching),
    // P3 (span budget), D-size (points in no candidate must fit into the short classes)
    u128 minPts = 0, maxPts = 0, cover = 0; int minSpan[WB]; u128 adj[WB];
    for (u128 y = unc; y; y &= y - 1) { int p = ctz128(y); minSpan[p] = INT_MAX; adj[p] = 0; }
    for (int w = wl; w <= wh; w++) for (u64 x = av[w]; x; x &= x - 1) {
      int i = (w << 6) + __builtin_ctzll(x); int l = ix->lo[i], h = ix->hi[i];
      minPts |= B(l); maxPts |= B(h); cover |= ix->sets[i]; adj[l] |= B(h);
      if (ix->span[i] < minSpan[l]) minSpan[l] = ix->span[i];
    }
    if (pc(minPts) < NF || pc(maxPts) < NF) { if (tb) tb->push_back('2'); return; }
    {
      int matchOf[WB]; for (int v = 0; v < WB; v++) matchOf[v] = -1;
      int msize = 0, nu = pc(minPts), a = 0;
      int us[WB]; for (u128 y = minPts; y; y &= y - 1) us[a++] = ctz128(y);
      function<bool(int, u128&)> aug = [&](int u, u128& seen) -> bool {
        for (u128 y = adj[u] & ~seen; y; y &= y - 1) { int v = ctz128(y); seen |= B(v); if (matchOf[v] < 0 || aug(matchOf[v], seen)) { matchOf[v] = u; return true; } }
        return false;
      };
      for (int i = 0; i < nu && msize < NF; i++) { u128 seen = 0; if (aug(us[i], seen)) msize++; if (msize + (nu - i - 1) < NF) break; }
      if (msize < NF) { if (tb) tCover(minPts, adj); return; }
    }
    long long budget;
    {
      int vals[WB], nv = 0; for (u128 y = minPts; y; y &= y - 1) vals[nv++] = minSpan[ctz128(y)];
      if (nv > NF) nth_element(vals, vals + NF - 1, vals + nv);
      long long lowSum = 0; for (int i = 0; i < NF; i++) lowSum += vals[i];
      long long top = 0, bot = 0; int ct = 0;
      for (u128 y = maxPts; ct < NF; ct++) { int qq = top128(y); top += qq; y &= ~B(qq); }
      ct = 0; for (u128 y = minPts; ct < NF; ct++, y &= y - 1) bot += ctz128(y);
      budget = top - bot;
      if (lowSum > budget) { if (tb) tb->push_back('3'); return; }
    }
    { u128 D = unc & ~cover; if (D && pc(D) > sumT) { if (tb) tb->push_back('4'); return; } }
    if (!numbered && !rootRefl && NF <= cliqueNF && (tot <= cliqueMax || fbig)) {
      long long l0 = leaves; u64 h0 = thash; if (tb) tb->push_back('C');
      bigFam = fbig && tot > cliqueMax; if (bigFam && !lsPart) bigCnt++; compact(ix, av, wl, wh, budget); bigFam = false; locUseRec = false; tClose(l0, h0); return;
    }
    if (tb) tb->push_back('B');                                  // children follow, then 'E'
    // re-index when sparse
    const Index* cix = ix; const u64* cav = av;
    if (W > 2 && tot * 4 < W * 64) {
      static thread_local vector<u128> tmp; tmp.clear();
      for (int w = wl; w <= wh; w++) for (u64 x = av[w]; x; x &= x - 1) tmp.push_back(ix->sets[(w << 6) + __builtin_ctzll(x)]);
      Index& ni = idxPool[depth]; ni.build(tmp.data(), (int)tmp.size());
      vector<u64>& nb = reAvail[depth]; nb.assign(ni.W, 0);
      for (int i = 0; i < ni.ns; i++) nb[i >> 6] |= 1ULL << (i & 63);
      cix = &ni; cav = nb.data(); W = ni.W; wl = 0; wh = W - 1;
    }
    vector<u64>& child = availBuf[depth + 1]; child.resize(W);
    const bool lkn = lookN && !numbered && NF > 1; const u128* SA = nullptr; const u128* SB = nullptr;   // never on numbered children
    if (lkn) {         // SA[i] / SB[i] = minima / maxima of the candidates after i
      if ((int)nsA[depth].size() < W * 64) { nsA[depth].resize(W * 64); nsB[depth].resize(W * 64); }
      u128 a = 0, b = 0; u128* wa = nsA[depth].data(); u128* wb = nsB[depth].data();
      for (int w = wh; w >= wl; w--) for (u64 x = cav[w]; x;) { int bi = 63 - __builtin_clzll(x); x &= ~(1ULL << bi); int c = (w << 6) + bi; wa[c] = a; wb[c] = b; a |= B(cix->lo[c]); b |= B(cix->hi[c]); }
      SA = wa; SB = wb;
    }
    for (int w = wl; w <= wh && !found && !(foundAny && !countMode); w++) for (u64 x = cav[w]; x && !found; x &= x - 1) {
      int i = (w << 6) + __builtin_ctzll(x);
      if ((long long)cix->span[i] * NF > budget) { if (tb) tb->push_back('E'); return; }
      u128 s = cix->sets[i];
      if (rootRefl && reflect(s) < s) continue;
      if (depth + 1 == splitDepth) {                       // the child is task number taskCounter: skip it cheaply if not ours
        long long id = taskCounter;
        if (countMode || id % nparts != part || id < taskLo || id >= taskHi || doneTasks.count(id) || (subListOn && !subSkipOn && !subListTask(id)) || (rowListOn && !rowSkipOn && !rowListTask(id)) || (leafSplit > 1 ? (*lsTasks)[id].next.load() >= leafSplit : (*claimed)[id].load() != 0)) { taskCounter++; continue; }   // BIG5E-L
      }
      if (sub2 && depth == splitDepth && (!subSel(curTask, subCounter) || doneSub.count({curTask, subCounter}))) { subCounter++; continue; }
      if (lkn) {
        // endpoint lookahead before the child list is built (see endTest), distinct-endpoint test only: the child's
        // list (a subset of the later candidates disjoint from s) fails P2, trace record '2'. The same children are
        // cut with and without --trace.
        if (endTest(SA[i] & ~s, SB[i] & ~s, NF - 1, cix->span[i], false)) { if (tb) tb->push_back('2'); continue; }
      }
      for (int w2 = 0; w2 < W; w2++) child[w2] = 0;
      for (int w2 = w; w2 <= wh; w2++) child[w2] = cav[w2];
      child[w] &= (i & 63) == 63 ? 0 : (~0ULL << ((i & 63) + 1));
      for (u128 y = s; y; y &= y - 1) { const u64* row = &cix->pt[(size_t)ctz128(y) * W]; for (int w2 = w; w2 <= wh; w2++) child[w2] &= ~row[w2]; }
      if (!numbered && NF > 1) { int c = 0; for (int w2 = w; w2 <= wh && c < NF - 1; w2++) c += __builtin_popcountll(child[w2]); if (c < NF - 1) { if (tb) tb->push_back('0'); continue; } }
      covered |= s; NF--; stack.push_back(s);
      search(depth + 1, cix, child.data());
      stack.pop_back(); NF++; covered &= ~s;
    }
    if (tb) tb->push_back('E');
  }
  void search(int depth, const Index* ix, const u64* av) {
    if (found) return;
    if (depth == splitDepth) {
      long long id = taskCounter++;
      if (countMode) return;
      if (id % nparts != part || id < taskLo || id >= taskHi || doneTasks.count(id) || (subListOn && !subSkipOn && !subListTask(id)) || (rowListOn && !rowSkipOn && !rowListTask(id))) return;
      if (leafSplit > 1) {   // BIG5E-L: claim (task, part) until every part of this task is handed out
        LsTask& lt = (*lsTasks)[id];
        for (;;) {
          const int q = lt.next.fetch_add(1); if (q >= leafSplit) return;
          const long long n0 = nodes, l0 = leaves; const double t0 = secs();
          curTask = id; subCounter = 0; lsPart = q; fam.lsQ = q; fam.lsM = leafSplit; fam.lsStop = &foundAny;
          runNode(depth, ix, av);
          lsPart = 0; fam.lsQ = 0; const long long dn = q ? 0 : nodes - n0; if (q) nodes = n0;   // packing nodes are counted in part 0
          lock_guard<mutex> g(logMu); lsPartsRun++; lt.nodes += dn; lt.leaves += leaves - l0; lt.time += secs() - t0;
          if (found) { if (!lt.line) { lt.line = true; tasksRun++; lsFoundTask = id; lsFoundPart = q;
              if (logF) { fprintf(logF, "task %lld/%zu done nodes %lld colnodes %lld time %.3f result FOUND | leaves %lld\n", id, lsTasks->size(), lt.nodes, 0LL, lt.time, lt.leaves); fflush(logF); } }
            return; }
          if (foundAny) return;   // another thread has a split: this part may have been cut short, so no line for the task
          if (++lt.done == leafSplit && !lt.line) { lt.line = true; tasksRun++;
            if (logF) { fprintf(logF, "task %lld/%zu done nodes %lld colnodes %lld time %.3f result none | leaves %lld\n", id, lsTasks->size(), lt.nodes, 0LL, lt.time, lt.leaves); fflush(logF); } }
        }
      }
      if ((*claimed)[id].exchange(1)) return;               // another thread has it
      long long n0 = nodes, l0 = leaves; double t0 = secs();
      curTask = id; subCounter = 0; if (subListOn) subListRan(id); subRunN = subLeavesN = 0; if (rowListOn) rowListRan(id);   // BIG5
      string tbuf; if (traceF) { tb = &tbuf; thash = 0; }
      runNode(depth, ix, av);
      if (traceF) { tb = nullptr; if (!found) tChunk('T', id, stack.back(), tbuf); }
      tasksRun++;
      lock_guard<mutex> g(logMu);
      if (logF && !sub2) { fprintf(logF, "task %lld/%zu done nodes %lld colnodes %lld time %.3f result %s | leaves %lld\n", id, claimed->size(), nodes - n0, 0LL, secs() - t0, found ? "FOUND" : "none", leaves - l0); fflush(logF); }
      if (logF && sub2) { if (quietSub) fprintf(logF, "nsub %lld %lld subpart %d/%d finished time %.3f result %s | run %lld leaves %lld\n", id, subCounter, subPart, subN, secs() - t0, found ? "FOUND" : "none", subRunN, subLeavesN);   // BIG5
        else fprintf(logF, "nsub %lld %lld subpart %d/%d finished time %.3f result %s\n", id, subCounter, subPart, subN, secs() - t0, found ? "FOUND" : "none"); fflush(logF); }
      return;
    }
    if (sub2 && depth == splitDepth + 1) {
      long long sid = subCounter++;
      if (!subSel(curTask, sid) || doneSub.count({curTask, sid})) return;
      long long n0 = nodes, l0 = leaves; double t0 = secs();
      runNode(depth, ix, av);
      lock_guard<mutex> g(logMu);
      subRunN++; subLeavesN += leaves - l0;   // BIG5
      if (logF && (!quietSub || found)) { fprintf(logF, "sub %lld:%lld done nodes %lld time %.3f result %s | leaves %lld\n", curTask, sid, nodes - n0, secs() - t0, found ? "FOUND" : "none", leaves - l0); fflush(logF); }
      return;
    }
    runNode(depth, ix, av);
  }
};

#ifndef WSTOCK
#include "wide_main.h"
#endif
static bool verifyPartition(const vector<vector<int>>& P) {
  vector<int> seen(n + 1, 0);
  if ((int)P.size() > k) return false;
  for (auto& c : P) {
    set<int> diffs;
    for (size_t a = 0; a < c.size(); a++) {
      if (c[a] < 1 || c[a] > n || seen[c[a]]) return false;
      seen[c[a]] = 1;
      for (size_t b = 0; b < a; b++) if (!diffs.insert(abs(c[a] - c[b])).second) return false;
    }
  }
  for (int i = 1; i <= n; i++) if (!seen[i] W_ONLY(&& !(FX & PB(i)))) return false;
  return true;
}
static vector<vector<int>> profiles;
static void genProfiles(int s, int maxPart, vector<int>& cur) {
  if (s == 0) { if ((int)cur.size() <= k) profiles.push_back(cur); return; }
  if ((int)cur.size() >= k) return;
  for (int p = min(s, maxPart); p >= 1; p--) { cur.push_back(p); genProfiles(s - p, p, cur); cur.pop_back(); }
}
// all K-mark Golomb rulers of length <= L (both reflections), from a cache file or by enumeration
static vector<vector<int>> rulers; static int RK, RL; static int rmarks[20];
static void rdfs(int i, u128 D, u128 F) {
  if (i == RK) { rulers.emplace_back(rmarks, rmarks + RK); return; }
  int last = rmarks[i - 1]; int r = RK - i, s1 = 0, c = 0;
  for (int dd = 1; c < r - 1 && dd < WB; dd++) if (!(D & B(dd))) { s1 += dd; c++; }
  int xmax = min(RL - GOL[r], RL - s1);
  for (int x = last + 1; x <= xmax; x++) {
    if (F & B(x)) continue;
    u128 ND = 0; for (int j = 0; j < i; j++) ND |= B(x - rmarks[j]);
    u128 D2 = D | ND, F2 = 0; rmarks[i] = x;
    for (int j = 0; j <= i; j++) F2 |= (D2 << rmarks[j]);
    rdfs(i + 1, D2, F2);
  }
}
static void loadRulers(int K, int L, const string& dir) {
  for (int LL = L; LL <= WB2; LL++) {
    FILE* f = fopen((dir + "/rulers" + to_string(K) + "_L" + to_string(LL) + ".txt").c_str(), "r");
    if (!f) continue;
    vector<int> v(K);
    while (true) { bool ok = true; for (int j = 0; j < K; j++) if (fscanf(f, "%d", &v[j]) != 1) { ok = false; break; } if (!ok) break; if (v[K - 1] <= L) rulers.push_back(v); }
    fclose(f); return;
  }
  RK = K; RL = L; rmarks[0] = 0;
  if (K == 1) rulers.push_back({0}); else rdfs(1, 0, 0);
}

static string gTabDir;
static void openTab(int t) { for (int L = 126; L >= 1 && tabs[t].K == 0; L--) { string b0 = gTabDir + "/tab" + to_string(t) + "_L" + to_string(L); if (!tabs[t].open(b0 + ".cbin")) tabs[t].open(b0 + ".bin"); } }

static long long pkSum[32] = {0};   // PACKROW: rows and leaves by kernel, counts by level
// SMALLNODE (big5e): the line that names the program for the small nodes, with its counts
static string smallLine(const SmallHand& s) {
  char b[400]; string o = "small nodes: ";
  if (!smallMode) return o + "general solver";
  long long n = 0, y = 0; double c = 0; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { n += s.cnt[i][j]; y += s.yes[i][j]; c += s.cyc[i][j]; }
  snprintf(b, sizeof b, "%s, up to %d classes left: %lld nodes, %lld feasible, %.2f Gcycles;", smallMode == 2 ? "check (direct, and the general solver for comparison)" : "direct", smallMax, n, y, c / 1e9); o += b;
  for (int i = 5; i >= 0; i--) for (int j = 5; j >= 0; j--) if (s.cnt[i][j]) { snprintf(b, sizeof b, " %d+%d classes %lld (%.1f us each);", i, j, s.cnt[i][j], s.cyc[i][j] / 4300.0 / s.cnt[i][j]); o += b; }
  snprintf(b, sizeof b, " direct searches %lld, sets found %lld, listed sets tried %lld, nodes with two classes %lld", s.nSearch, s.nSet, s.nKnown, s.nTwo); o += b;
  if (s.nBand) { snprintf(b, sizeof b, ", searches point by point only %lld", s.nBand); o += b; }
  if (smallMode == 2) { snprintf(b, sizeof b, "; compared with the general solver %lld (every %d-th node of a thread), differences 0", s.asked, smallEvery); o += b; }
  if (smallCut >= 0) { snprintf(b, sizeof b, "; TEST SWITCH smallcut %lld: the direct searches are cut short, NOT a complete search", smallCut); o += b; }
  return o; }
static void smallAdd(SmallHand& t, const SmallHand& s) { for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { t.cnt[i][j] += s.cnt[i][j]; t.yes[i][j] += s.yes[i][j]; t.cyc[i][j] += s.cyc[i][j]; } t.asked += s.asked; t.nSearch += s.nSearch; t.nSet += s.nSet; t.nKnown += s.nKnown; t.nTwo += s.nTwo; t.nBand += s.nBand; }
static SmallHand smallSum;
// FREELIMITS (big5e): the line that names the rule for the limits of the two-size rule
static long long frSum[24] = {0};   // rows, leaves, rows of rec2 in spite of the switch, leaves with different answers, roots, catalogue sets scanned, hits of size t, of size r, hand-overs; [10 + n] hand-overs with n classes left
static string limitLine() {
  char b[600]; if (!limitMode) return "limits of the two-size rule: max (as many of the larger sets as the least cost of the smaller ones allows)";
  int q = snprintf(b, sizeof b, "limits of the two-size rule: %s (look-ahead %d and %d, up to %d of the larger sets alone); rows %lld leaves %lld, rows without packed form (rule max) %lld; hits %lld + %lld, hand-overs %lld", limitMode == 2 ? "check (free and max on every leaf)" : "free", freeH, freeHB, freeM0, frSum[0], frSum[1], frSum[2], frSum[6], frSum[7], frSum[8]);
  if (frSum[8]) { q += snprintf(b + q, sizeof b - q, " (classes left:"); for (int n = 2; n < 12; n++) if (frSum[10 + n]) q += snprintf(b + q, sizeof b - q, " %d: %lld", n, frSum[10 + n]); q += snprintf(b + q, sizeof b - q, ")"); }
  q += snprintf(b + q, sizeof b - q, "; root lists set up %lld, catalogue sets read for them %lld", frSum[4], frSum[5]); if (limitMode == 2) snprintf(b + q, sizeof b - q, "; leaves with different answers %lld", frSum[3]); return b; }
static void limitAdd(const FamKernel& f) { (void)f;
#ifdef FREELIMITS
  frSum[0] += f.rowsFree; frSum[1] += f.leavesFree; frSum[2] += f.rowsNoFree; frSum[3] += f.freeBad; frSum[4] += f.fr.roots; frSum[5] += f.fr.scanned; frSum[6] += f.fr.P.hitA; frSum[7] += f.fr.P.hitB; frSum[8] += f.fr.P.handed; for (int n = 0; n < 12; n++) frSum[10 + n] += f.fr.P.handN[n];
#endif
}
int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: pack_v3 n k [options]\n"); return 2; }
  setvbuf(stdout, nullptr, _IOLBF, 0);
  n = atoi(argv[1]); k = atoi(argv[2]);
  string logfn, solfn, rdir = "data", tdir = "data", dumpfn, tracefn; vector<string> resumefns; int onlyProfile = -1, nthreads = 1;
  for (int i = 3; i < argc; i++) {
    string a = argv[i];
    if (a == "--split") splitDepth = atoi(argv[++i]);
    else if (a == "--part") part = atoi(argv[++i]);
    else if (a == "--nparts") nparts = atoi(argv[++i]);
    else if (a == "--tasks") { taskLo = atoll(argv[++i]); taskHi = atoll(argv[++i]); }
    else if (a == "--log") logfn = argv[++i];
    else if (a == "--resume") resumefns.push_back(argv[++i]);
    else if (a == "--sol") solfn = argv[++i];
    else if (a == "--rulerdir") rdir = argv[++i];
    else if (a == "--tabdir") tdir = argv[++i];
    else if (a == "--profile") onlyProfile = atoi(argv[++i]);
    else if (a == "--threads") { nthreads = atoi(argv[++i]); catLoadThreads = nthreads; }   // BIG5B
    else if (a == "--norefl") useRefl = false;
    else if (a == "--notab") useTab = false;
    else if (a == "--leafskip") leafSkip = true;
    else if (a == "--sf") sfMin = atoi(argv[++i]);
    else if (a == "--sflast") sfLast = atoi(argv[++i]);
    else if (a == "--share3") share3 = true;
    else if (a == "--loc") locCap = atoi(argv[++i]);
    else if (a == "--locmode") locMode = atoi(argv[++i]);
    else if (a == "--cost") costK = atoi(argv[++i]);
    else if (a == "--fam") famOn = true;
    else if (a == "--famlog") { famOn = true; famLog = fopen(argv[++i], "w"); }
#ifdef USE_GPU
    else if (a == "--gpu") gpuOn = atoi(argv[++i]);
#endif
    else if (a == "--leafkernel") {   // PACKROW: which program decides the leaves of the family form
      const string v = argv[++i]; leafKernel = v == "lists" ? 0 : v == "packed" ? 1 : v == "check" ? 2 : -1; if (leafKernel < 0) { fprintf(stderr, "--leafkernel lists|packed|check\n"); return 2; }
#ifndef PACKROW
      if (leafKernel) { fprintf(stderr, "--leafkernel %s: this build has no packed kernel (it needs AVX-512 F, DQ, BW, VL and BMI2, and the build without FINDRUN)\n", v.c_str()); return 2; }
#endif
#ifndef PACKCHECK
      if (leafKernel == 2) { fprintf(stderr, "--leafkernel check needs a build with -DPACKCHECK\n"); return 2; }
#endif
    }
    else if (a == "--listwalk") listWalk = atoi(argv[++i]);   // big5e, see leaf_costw.h
    else if (a == "--smallnodes") {   // SMALLNODE (big5e): which program decides the nodes with few classes left that a cost rule hands over
      smallLog = &logF; const string v = argv[++i]; smallMode = v == "stock" ? 0 : v == "direct" ? 1 : v == "check" ? 2 : -1; if (smallMode < 0) { fprintf(stderr, "--smallnodes stock|direct|check\n"); return 2; }
#ifndef SMALLNODE
      if (smallMode) { fprintf(stderr, "--smallnodes %s: this build has no direct search (it needs AVX-512 F, DQ, BW, VL and BMI2, and the build without FINDRUN)\n", v.c_str()); return 2; }
#endif
    }
    else if (a == "--smallevery") { smallEvery = atoi(argv[++i]); if (smallEvery < 1) { fprintf(stderr, "--smallevery N, N >= 1\n"); return 2; } }
    else if (a == "--limits") {   // FREELIMITS (big5e): how the two-size rule chooses its limits
      const string v = argv[++i]; limitMode = v == "max" ? 0 : v == "free" ? 1 : v == "check" ? 2 : -1; if (limitMode < 0) { fprintf(stderr, "--limits max|free|check\n"); return 2; }
#ifndef FREELIMITS
      if (limitMode) { fprintf(stderr, "--limits %s: this build has no packed two-size kernel (it needs AVX-512 F, DQ, BW, VL and BMI2, and the build without FINDRUN)\n", v.c_str()); return 2; }
#endif
    }
    else if (a == "--limith") { const char* v = argv[++i]; if (sscanf(v, "%d,%d,%d", &freeH, &freeHB, &freeM0) != 3 || freeH < 1 || freeH > 64 || freeHB < 1 || freeHB > 64 || freeM0 < 0 || freeM0 > 1000) { fprintf(stderr, "--limith HA,HB,M0 (default 8,8,16)\n"); return 2; } }
    else if (a == "--smallmax") { smallMax = atoi(argv[++i]); if (smallMax < 2 || smallMax > 5) { fprintf(stderr, "--smallmax 2..5\n"); return 2; } }
    else if (a == "--smallcut") { smallCut = atoll(argv[++i]); if (smallCut < 0) { fprintf(stderr, "--smallcut N, N >= 0 (test switch)\n"); return 2; } }
    else if (a == "--layer") { layerOn = atoi(argv[++i]); if (getenv("SOFT")) soft12 = atoi(getenv("SOFT")); }
    else if (a == "--famrow") { famRowR = atoi(argv[++i]); famRowN = atoi(argv[++i]); }   // sample only
    else if (a == "--leafsplit") leafSplit = atoi(argv[++i]);   // BIG5E-L
    else if (a == "--costlong") costCat.longFile = argv[++i];
    else if (a == "--share2") share3 = share2 = true;
    else if (a == "--share1") share3 = share2 = share1 = true;
    else if (a == "--sfcap") sfCap = atoll(argv[++i]);
    else if (a == "--sub2") sub2 = true;
    else if (a == "--epoch0") epoch0 = strtoull(argv[++i], nullptr, 10);
    else if (a == "--subpart") { subPart = atoi(argv[++i]); subN = atoi(argv[++i]); }
    else if (a == "--subhash") subHash = true;   // BIG3
    else if (a == "--sublist") subListFn = argv[++i];   // BIG4
    else if (a == "--subskip") subSkipFn = argv[++i];   // BIG5
    else if (a == "--leaflist") leafListFn = argv[++i];   // BIG5
    else if (a == "--rowlist") rowListFn = argv[++i];   // BIG5
    else if (a == "--rowskip") rowSkipFn = argv[++i];   // BIG5
    else if (a == "--hotrows") { rowCostMode = rowCostMode ? 3 : 1; rowCostS = atoi(argv[++i]); }   // BIG5
    else if (a == "--coldrows") { rowCostMode = rowCostMode ? 3 : 2; rowCostS = atoi(argv[++i]); }   // BIG5
    else if (a == "--hotleaves") { leafCostMode = leafCostMode ? 3 : 1; leafCostS = atoi(argv[++i]); }   // BIG5B
    else if (a == "--coldleaves") { leafCostMode = leafCostMode ? 3 : 2; leafCostS = atoi(argv[++i]); }   // BIG5B
#ifdef LEAFBENCH
    else if (a == "--leaffile") leafFileFn = argv[++i];   // BIG5B
#endif
    else if (a == "--quietsub") quietSub = true;   // BIG5
    else if (a == "--prenf") preNF = atoi(argv[++i]);
    else if (a == "--cliquemax") cliqueMax = min(CMAX0, atoi(argv[++i]));
    else if (a == "--premax") preMax = min(CMAX0, atoi(argv[++i]));   // BIG, test only: limit of the early compact branch (frozen build: 32768)
    else if (a == "--fammax") famMax = min(CMAX, atoi(argv[++i]));     // BIG: family form at a node with two full sets left up to this many candidates (0: as the frozen build)
    else if (a == "--tabmax") tabMaxTests = atoll(argv[++i]);
    else if (a == "--semin") seMin = atoi(argv[++i]);
    else if (a == "--lp") lpLevels = atoi(argv[++i]);
    else if (a == "--lpmin") { lpMin2 = atoi(argv[++i]); lpMin1 = atoi(argv[++i]); }
    else if (a == "--nocompact") useCmp = false;
    else if (a == "--idx") { useIdx2 = true; idxLevel = atoi(argv[++i]); }
    else if (a == "--noidx") useIdx2 = false;
    else if (a == "--weights") { string v = argv[++i]; wStr = v; stringstream ss(v); string tok; while (getline(ss, tok, ',')) wParams.push_back(atoi(tok.c_str())); }
    else if (a == "--nopairdirect") pairDirect = false;
    else if (a == "--lvlprune") lvlPrune = atoi(argv[++i]);
    else if (a == "--cliquenf") cliqueNF = atoi(argv[++i]);
    else if (a == "--small") smallN = max(0, min((int)Searcher::SMALLMAX, atoi(argv[++i])));
    else if (a == "--fep") fepMode = atoi(argv[++i]);
    else if (a == "--look") lookC = atoi(argv[++i]);
    else if (a == "--looknode") lookN = atoi(argv[++i]);
    else if (a == "--dump") dumpfn = argv[++i];
    else if (a == "--dumpstride") dumpStride = max(1LL, atoll(argv[++i]));
    else if (a == "--trace") tracefn = argv[++i];
    else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
  }
  if (n < 1 || n > NTOP || splitDepth < 1) { fprintf(stderr, "bad n or split\n"); return 2; }
  if (leafSplit != 1) {   // BIG5E-L: only with the options it was tested with
    const char* why = leafSplit < 1 || leafSplit > 1024 ? "M must be 1 .. 1024" : splitDepth != 1 ? "needs --split 1" : !famOn ? "needs --fam" : !layerOn ? "needs --layer 1" : costK < 0 ? "needs --cost" :
      nparts != 1 || part != 0 ? "not with --part / --nparts" : sub2 || subN != 1 || subHash || !subListFn.empty() || !subSkipFn.empty() ? "not with --sub2, --subpart, --subhash, --sublist, --subskip" :
      !leafListFn.empty() || !rowListFn.empty() || !rowSkipFn.empty() ? "not with --leaflist, --rowlist, --rowskip" : leafCostMode ? "not with --hotleaves / --coldleaves" :
      leafSkip || !dumpfn.empty() || dumpStride != 1 ? "not with --leafskip, --dump, --dumpstride" : famLog ? "not with --famlog" : !tracefn.empty() ? "not with --trace" : !wParams.empty() || lpLevels ? "not with --weights, --lp" :
      locCap >= 0 ? "not with --loc" : share3 ? "not with --share1, --share2, --share3" : getenv("LEAFBENCH") || getenv("FAMROOT") ? "not with the test modes LEAFBENCH, FAMROOT" : nullptr;
#ifdef LEAFBENCH
    if (!why) why = "not in the leaf-file build (a leaf file has no rows)";
#endif
#ifdef FINDRUN
    if (!why) why = "not in the -DFINDRUN build";
#endif
#ifdef USE_GPU
    if (!why && gpuOn) why = "not with --gpu";
#endif
    if (why) { fprintf(stderr, "--leafsplit %d: %s\n", leafSplit, why); return 2; }
  }
  W_ONLY(if (OFF < 0) { fprintf(stderr, "bad OFFSET\n"); return 2; } if (!tracefn.empty() && n > 127) { fprintf(stderr, "--trace: n <= 127 only (its file format has 16-byte masks)\n"); return 2; } solWords = n <= 127 ? 2 : (n + 64) / 64;)
  if (!tracefn.empty() && (splitDepth != 1 || !resumefns.empty() || !wParams.empty() || lpLevels)) { fprintf(stderr, "--trace needs --split 1, no --resume and no --weights, no --lp\n"); return 2; }
  if (!tracefn.empty() && locCap >= 0 && (locMode != 1 || locCap < 1)) { fprintf(stderr, "--trace with --loc needs --locmode 1 and CAP >= 1\n"); return 2; }
  T0 = chrono::steady_clock::now(); gTabDir = tdir;
  ALL = 0; for (int i = 1; i <= n; i++) ALL |= PB(i);
#if !defined(WSTOCK) && defined(FINDRUN)
  if (getenv("LINEFILE")) return lineMode(nthreads);
#endif
#ifdef LEAFBENCH
  {   // BIG5B, leaf-file build. Every line "id m T1 .. Tm | points" of the file is a leaf: its points and the sizes of its m classes, largest first
      // (anything after a second '|' is ignored; lines starting with '#' and empty lines are skipped). Each leaf is decided by the leaf rule of the
      // family form with its lists (node2 / row2 / leaf2, the calls made below a node with two full sets left) and, where the rule hands a node
      // over, by the general solver. Lines are grouped by shape (m and the sizes); the lists are set up once per shape; --threads T leaves at a time.
      // Output: one "RULE line .." per leaf line, a final "RULE: .." line. Exit status: 0 = every leaf line decided, 1 = some line NOT DECIDED,
      // 2 = usage, 3 = a leaf is feasible by the rule but no verified classes were found for it.
    const char* lfn = !leafFileFn.empty() ? leafFileFn.c_str() : getenv("LEAFBENCH");
    if (!lfn) { printf("leaf file build: no leaf file (--leaffile FILE, or LEAFBENCH=FILE in the environment)\n"); return 2; }
    if (!layerOn) { printf("leaf file build: --layer 1 is needed (the leaf rule of the production units)\n"); return 2; }
    FILE* f = fopen(lfn, "r"); if (!f) { printf("leaf file: cannot open %s\n", lfn); return 2; }
    struct LRec { long long line, id; int d; int T[16]; u128 R; const char* why; }; vector<LRec> recs;
    { char* buf = nullptr; size_t cap = 0; long long ln = 0;
      while (getline(&buf, &cap, f) >= 0) { ln++; char* p = buf; while (*p == ' ' || *p == '\t') p++; if (*p == '#' || *p == '\n' || *p == '\r' || !*p) continue;
        LRec r; r.line = ln; r.id = 0; r.d = 0; r.R = 0; r.why = nullptr; int nn = 0, x = 0; long long sum = 0; bool ok = true;
        if (sscanf(p, "%lld %d%n", &r.id, &r.d, &nn) != 2 || r.d < 1 || r.d > 15) { r.d = 0; r.why = "not a leaf line 'id m T1 .. Tm | points'"; recs.push_back(r); continue; }
        p += nn; for (int j = 0; j < r.d && ok; j++) { if (sscanf(p, "%d%n", &r.T[j], &nn) != 1 || r.T[j] < 1 || r.T[j] > n || (j && r.T[j] > r.T[j - 1])) ok = false; else { p += nn; sum += r.T[j]; } }
        char* bar = ok ? strchr(p, '|') : nullptr; if (bar) for (char* q = p; q < bar; q++) if (*q != ' ' && *q != '\t') ok = false;
        if (!ok || !bar) { r.why = "not a leaf line 'id m T1 .. Tm | points' with m sizes, largest first"; recs.push_back(r); continue; }
        for (p = bar + 1; ok && *p && *p != '|' && *p != '\n';) { if (*p == ' ' || *p == '\t' || *p == '\r') { p++; continue; } if (sscanf(p, "%d%n", &x, &nn) != 1 || x < 1 || x > n || (r.R & PB(x))) ok = false; else { r.R |= PB(x); p += nn; } }
        if (!ok) r.why = "bad points (distinct numbers of the board are needed)"; else if ((long long)pc(r.R) != sum) r.why = "the number of points is not the sum of the sizes";
        recs.push_back(r); }
      free(buf); fclose(f); }
    vector<vector<size_t>> groups;
    for (size_t i = 0; i < recs.size(); i++) { if (recs[i].why) continue; size_t g = 0;
      for (; g < groups.size(); g++) { const LRec& a = recs[groups[g][0]]; bool same = a.d == recs[i].d; for (int j = 0; same && j < a.d; j++) same = a.T[j] == recs[i].T[j]; if (same) break; }
      if (g == groups.size()) groups.emplace_back(); groups[g].push_back(i); }
    long long nDec = 0, nYes = 0, nBad = 0, totHits = 0, totHand = 0, lsN = 0, lsT = 0, lsS = 0, lsA = 0; bool witBad = false; mutex omu;
    long long lfPk = 0, lfOld = 0, lfBad = 0, lfSp = 0;   // BIG5D-R: leaves by kernel, leaves on which the kernels differ (compare build), lists moved to memory
    printf("leaf file %s: %zu leaf lines, %zu shapes, %d threads\n", lfn, recs.size(), groups.size(), nthreads); fflush(stdout);
    for (auto& grp : groups) {
      { const LRec& a = recs[grp[0]]; d = a.d; for (int j = 0; j < d; j++) T[j] = a.T[j]; }
      if (d == 1) {   // one class: the leaf is feasible iff its points are a Sidon set (no list and no solver is needed)
        for (size_t i : grp) { const LRec& r = recs[i]; const bool ans = isSidon(r.R); nDec++; nYes += ans;
          if (ans) { const int W1 = costCat.t ? costCat.costOf(r.R) : -1; printf("HIT line %lld id %lld cost %d cap %d : %lld 1 %d |", r.line, r.id, W1, W1, r.id, (int)pc(r.R)); for (u128 y = r.R; y; y &= y - 1) printf(" %d", OUTP(ctz128(y))); printf("\n"); fflush(stdout); }   // BIG5C
          printf("RULE line %lld id %lld classes 1 points %d cost %d answer %d hits 0 handed 0 sec 0.000 | so far %lld lines, %lld feasible, hits %lld, handed %lld\n", r.line, r.id, (int)pc(r.R), costCat.t ? costCat.costOf(r.R) : -1, (int)ans, nDec, nYes, totHits, totHand);
          if (ans) { printf("RULE line %lld FEASIBLE classes verified=yes\n  {", r.line); bool fst = true; for (u128 y = r.R; y; y &= y - 1) { printf("%s%d", fst ? "" : ",", OUTP(ctz128(y))); fst = false; } printf("} size %d\n", (int)pc(r.R)); } }
        fflush(stdout); continue; }
      for (int j = 0; j < d; j++) if (useTab && T[j] >= 4 && tabs[T[j]].K == 0) for (int L = 126; L >= 1 && tabs[T[j]].K == 0; L--) { string b0 = tdir + "/tab" + to_string(T[j]) + "_L" + to_string(L); if (!(useCmp && tabs[T[j]].open(b0 + ".cbin"))) tabs[T[j]].open(b0 + ".bin"); }
#ifndef FINDRUN
      if ((costOn() || mixOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); }
#else /* FINDRUN */
      if ((costOn() || mixOn() || genOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); } if (genOn()) genSetup(n, openTab);
#endif /* FINDRUN */
      if (mixOn()) { openTab(T[d - 1]); costCat.buildLast(T[d - 1], layerOn && getenv("K2") && getenv("LONG2")); if (layerOn && getenv("K2") && costCat2.t != T[d - 1]) { costCat2 = CostCat(); openTab(T[d - 1] - 2); if (getenv("LONG2")) costCat2.longFile = getenv("LONG2"); costCat2.build(n, T[d - 1], atoi(getenv("K2"))); costCat.lastMin = max(costCat.lastMin, costCat2.cost.empty() ? 0 : min(costCat2.cost[0], costCat2.K + 1)); } }
#ifndef FINDRUN
      const bool haveRule = costReady() || (mixOn() && costCat.t == T[0]);
#else /* FINDRUN */
      const bool haveRule = costReady() || ((mixOn() || genOn()) && costCat.t == T[0]);
#endif /* FINDRUN */
      if (!haveRule) { for (size_t i : grp) { printf("RULE line %lld NOT DECIDED: no leaf rule for this shape with these options\n", recs[i].line); nBad++; } fflush(stdout); continue; }
      atomic<size_t> nx(0); vector<thread> tv;
      auto work = [&] { FamKernel* fk = new FamKernel; LeafSolver* l3 = new LeafSolver; fk->stock = l3;
        if (mixOn()) { fk->tl = T[d - 1]; fk->wl = costCat.lastMin; fk->nt = mixN(); } else fk->tl = 0;
#ifdef FINDRUN
        fk->gen = genOn();
#endif
        auto cpuT = [] { timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; };
        for (size_t q; (q = nx.fetch_add(1)) < grp.size();) { const LRec& r = recs[grp[q]]; const long long h0 = fk->handed, k0 = fk->hits; const double a0 = cpuT();
          const int Wr = costCat.costOf(r.R); fk->node2(r.R); fk->row2(ALL & ~r.R);
#ifdef PACKROW
          // BIG5D-R: the leaf by the kernel that --leafkernel names. For the packed kernel the leaf is a row without a second set: its points are
          // the row's free points. Same conditions as in the search: one class size, 8 classes of 13 points (any size, 2 to 8 classes with PACKANY).
          bool usePk = leafKernel && !fk->tl && T[d - 1] == T[0] && costCat.t == T[0] && (packAny ? d >= 2 && d <= 8 : d == 8 && T[0] == 13);
          if (usePk) { fk->pk.K = costCat.K; fk->pk.T = costCat.t; fk->sh.stock = l3; fk->pk.sh = &fk->sh; fk->pk.start(&fk->rowA, r.R); usePk = fk->pk.ok; }
          // FREELIMITS: a leaf of a two-size shape by the rule with free limits: the leaf is its own root, row and node
          bool useFr = false; if (limitMode && fk->tl && costCat2.K >= 0) { fk->fr.node(nullptr, 0, r.R, r.R, &costCat, &costCat2); useFr = fk->fr.ok; if (useFr) { fk->sh.stock = l3; fk->fr.sh = &fk->sh; fk->fr.row(u128(0)); fk->rowsFree++; } else fk->rowsNoFree++; }
          const bool ans = usePk ? fk->leafPack(r.R, u128(0), Wr, d) : useFr ? fk->leafFree(r.R, u128(0), Wr, d) : fk->leaf2(r.R, Wr, d);
#else
          const bool usePk = false; const bool ans = fk->leaf2(r.R, Wr, d);
#endif
          const double sec = cpuT() - a0;
          bool wok = true; vector<u128> wit;
          auto hit = [&](const char* head) { lock_guard<mutex> lk(omu); printf("%s line %lld id %lld cost %d cap %d : %lld %d", head, r.line, r.id, Wr, Wr / d, r.id, d); for (int j = 0; j < d; j++) printf(" %d", T[j]);
            printf(" |"); for (u128 y = r.R; y; y &= y - 1) printf(" %d", OUTP(ctz128(y))); printf("\n"); fflush(stdout); };   // BIG5C
          if (ans) {   // the classes: as the search does after a feasible leaf, the leaf is solved once more for its classes, which are then checked
            hit("HIT");   // BIG5C: at once, before the second solve
            LeafSolver* w = new LeafSolver; CostLeaf* bcl = new CostLeaf; bool r2;
            if (costReady()) { bcl->stock = w; r2 = bcl->run(r.R, d); w->nout = bcl->nout; for (int i = 0; i < bcl->nout; i++) w->out[i] = bcl->out[i]; } else r2 = w->run(r.R);
            if (!r2) hit("HIT NOT CONFIRMED by the second solve");   // BIG5C
            wok = r2 && w->nout == d; u128 U = 0; vector<int> sz;
            if (wok) for (int i = 0; i < w->nout; i++) { if (!isSidon(w->out[i]) || (U & w->out[i])) wok = false; U |= w->out[i]; sz.push_back((int)pc(w->out[i])); wit.push_back(w->out[i]); }
            if (wok) { sort(sz.rbegin(), sz.rend()); for (int j = 0; j < d; j++) if (sz[j] != T[j]) wok = false; if (!(U == r.R)) wok = false; }
            delete w; delete bcl; }
          lock_guard<mutex> lk(omu); nDec++; nYes += ans; totHits += fk->hits - k0; totHand += fk->handed - h0; (usePk ? lfPk : lfOld)++;
#ifdef PTSUM
          printf("NODESUM id %lld %016llx\n", r.id, (unsigned long long)fk->fr.P.ptSum); fk->fr.P.ptSum = 0;   // compare builds: see packtwo.h
#endif
          printf("RULE line %lld id %lld classes %d points %d cost %d answer %d hits %lld handed %lld sec %.3f | so far %lld lines, %lld feasible, hits %lld, handed %lld\n", r.line, r.id, d, (int)pc(r.R), Wr, (int)ans, fk->hits - k0, fk->handed - h0, sec, nDec, nYes, totHits, totHand);
          if (ans) { printf("RULE line %lld FEASIBLE classes verified=%s\n", r.line, wok ? "yes" : "NO"); if (!wok) witBad = true;
            for (auto& c : wit) { printf("  {"); bool fst = true; for (u128 y = c; y; y &= y - 1) { printf("%s%d", fst ? "" : ",", OUTP(ctz128(y))); fst = false; } printf("} size %d\n", (int)pc(c)); } }
          fflush(stdout); }
        { lock_guard<mutex> lk(omu); limitAdd(*fk); smallAdd(smallSum, fk->sh); lsN += l3->nodes; lsT += l3->tests; lsS += l3->sfNodes; lsA += l3->sfAborts;
#ifdef PACKROW
          lfBad += fk->pkBad; lfSp += fk->pk.spills;
#endif
        } delete fk; delete l3; };
      for (int t = 1; t < nthreads; t++) tv.emplace_back(work); work(); for (auto& t : tv) t.join();
    }
    for (auto& r : recs) if (r.why) { printf("RULE line %lld NOT DECIDED: %s\n", r.line, r.why); nBad++; }
#ifdef PACKROW
    printf("leaf kernel: %s%s; packed kernel: leaves %lld; list kernels: leaves %lld; lists moved to memory %lld", leafKernel == 2 ? "check (both kernels on every leaf the packed kernel takes)" : leafKernel ? "packed" : "lists", packAny && leafKernel ? " with the TEST SWITCH PACKANY (any class size, 2 to 8 classes)" : "", lfPk, lfOld, lfSp);
#ifdef PACKCHECK
    if (leafKernel == 2) printf("; leaves that differ %lld", lfBad);
#endif
    printf("\n"); if (lfBad) printf("KERNELS DIFFER on %lld leaves: exit status 5\n", lfBad);
#else
    printf("leaf kernel: lists; list kernels: leaves %lld (this build has no packed kernel)\n", lfOld);
#endif
    printf("%s\n%s\n", limitLine().c_str(), smallLine(smallSum).c_str());   // FREELIMITS, SMALLNODE
    printf("leaf solver: nodes %lld table tests %lld; sf nodes %lld aborts %lld\n", lsN, lsT, lsS, lsA);
    for (int j = 0; j < 8; j++) if (hsN[j]) printf("HS %d calls %lld yes %lld Gcycles %.2f us/call %.1f\n", j, (long long)hsN[j], (long long)hsY[j], hsT[j] / 1e9, hsT[j] / 4300.0 / hsN[j]);
    printf("RULE: %zu leaf lines, %lld decided, %lld feasible, %lld NOT DECIDED; hits %lld, nodes handed to the general solver %lld; %.1f s\n", recs.size(), nDec, nYes, nBad, totHits, totHand, secs());
    if (frSum[3]) printf("LIMIT RULES DIFFER on %lld leaves: exit status 8\n", frSum[3]);
    return witBad ? 3 : lfBad ? 5 : frSum[3] ? 8 : nBad ? 1 : 0;   // BIG5D-R: 5 = --leafkernel check found leaves on which the kernels differ
  }
#endif
  if (getenv("LEAFBENCH")) {      // time the leaf solver on dumped leaves: "ok d T1..Td | x1 x2 ..."
    FILE* f = fopen(getenv("LEAFBENCH"), "r"); char line[4096]; long long cnt = 0, yes = 0; LeafSolver ls; CostLeaf bcl; double worst = 0;
    while (fgets(line, sizeof line, f)) {
      char* p = line; int ok0, nn; sscanf(p, "%d %d%n", &ok0, &d, &nn); p += nn;
      for (int j = 0; j < d; j++) { sscanf(p, "%d%n", &T[j], &nn); p += nn; }
      for (int j = 0; j < d; j++) if (useTab && T[j] >= 4 && tabs[T[j]].K == 0) for (int L = 126; L >= 1 && tabs[T[j]].K == 0; L--) { string b0 = tdir + "/tab" + to_string(T[j]) + "_L" + to_string(L); if (!(useCmp && tabs[T[j]].open(b0 + ".cbin"))) tabs[T[j]].open(b0 + ".bin"); }
      p = strchr(p, '|') + 1; u128 R = 0; int x; while (sscanf(p, "%d%n", &x, &nn) == 1) { R |= PB(x); p += nn; }
#ifndef FINDRUN
      if ((costOn() || mixOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); }
#else /* FINDRUN */
      if ((costOn() || mixOn() || genOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); } if (genOn()) genSetup(n, openTab);
#endif /* FINDRUN */
      if (mixOn()) { openTab(T[d - 1]); costCat.buildLast(T[d - 1], layerOn && getenv("K2") && getenv("LONG2")); if (layerOn && getenv("K2") && costCat2.t != T[d - 1]) { costCat2 = CostCat(); openTab(T[d - 1] - 2); if (getenv("LONG2")) costCat2.longFile = getenv("LONG2"); costCat2.build(n, T[d - 1], atoi(getenv("K2"))); costCat.lastMin = max(costCat.lastMin, costCat2.cost.empty() ? 0 : min(costCat2.cost[0], costCat2.K + 1)); } }
#ifndef FINDRUN
      if (getenv("FAMTEST") && (costReady() || mixOn())) {   // FamKernel on a family around this leaf, every pair against the stock solver
#else /* FINDRUN */
      if (getenv("FORCE")) {   // FORCE: the line ends with "| class ; class ; ..." (the planted classes); two-size search restricted to them
        static FamKernel fk; static LeafSolver l3; static long long N0 = 0, ok = 0, und = 0, fl = 0; vector<u128> cl; char* z = strchr(line, '|'); z = z ? strchr(z + 1, '|') : nullptr; if (!z) continue; u128 s = 0; int x2, n2;
        for (z++; *z && *z != '\n';) { if (*z == ';') { cl.push_back(s); s = 0; z++; } else if (sscanf(z, "%d%n", &x2, &n2) == 1) { s |= PB(x2); z += n2; } else z++; } if (s) cl.push_back(s);
        fk.stock = &l3; fk.force = &cl; fk.gen = genOn(); const int nb = mixOn() ? mixN() : 0; fk.tl = nb ? T[d - 1] : 0; fk.wl = nb ? costCat.lastMin : 0; fk.nt = nb; u128 u = 0; for (u128 c : cl) { if ((u & c) || !isSidon(c)) printf("FORCE bad class line %lld\n", N0); u |= c; } if (u != R || (int)cl.size() != d) printf("FORCE bad line %lld\n", N0);
        long long h0 = fk.handed; fk.node2(R); fk.row2(ALL & ~R); bool r; { int Wr = 0; for (u128 y = R; y; y &= y - 1) Wr += costCat.w[ctz128(y)]; r = getenv("NOSTOCK") ? fk.leaf2(R, Wr, d) : fk.leaf2(R, Wr, d); }
        N0++; ok += r && fk.handed == h0; und += fk.handed != h0; if (!r && fk.handed == h0) { fl++; printf("FORCE MISS line %lld\n", N0); } printf("FORCE: %lld lines, %lld found on the path alone, %lld reached the old solver uncut (answer %d), %lld missed\n", N0, ok, und, (int)r, fl); fflush(stdout); cnt++; continue; }
      if (getenv("FAMTEST") && (costReady() || mixOn() || genOn())) {   // FamKernel on a family around this leaf, every pair against the stock solver
#endif /* FINDRUN */
        static FamKernel fk; static LeafSolver l2; static mt19937_64 g(atoi(getenv("FAMTEST"))); static long long np = 0, ny = 0, bad = 0; const int z = min(13, (n - pc(R)) / 2);
        auto pick = [&](u128 Z, int m) { u128 s = 0; vector<int> v; for (u128 y = Z; y; y &= y - 1) v.push_back(ctz128(y)); shuffle(v.begin(), v.end(), g); for (int i = 0; i < m; i++) s |= B(v[i]); return s; };
        u128 X = pick(ALL & ~R, 2 * z), N0 = R | X; vector<u128> cd; for (int i = 0; i < 8; i++) { u128 a = pick(X, z); cd.push_back(a); cd.push_back(X & ~a); } for (int i = 0; i < (d <= 3 ? 40 : 0); i++) cd.push_back(pick(N0, z));
        shuffle(cd.begin(), cd.end(), g); int q = (int)cd.size(); vector<int> sp(q); for (int i = 0; i < q; i++) sp[i] = 100 + i; long long left = 200 + q + (int)(g() % q);
#ifndef FINDRUN
        set<pair<int, int>> want, got; static long long clean = 0, hits0 = 0; long long h0 = fk.handed; const bool plant = getenv("FAMPLANT") != nullptr;   // FAMPLANT: every line is feasible by construction; only the 8 pairs that leave exactly R count, no stock run
#else /* FINDRUN */
        set<pair<int, int>> want, got; static long long clean = 0, hits0 = 0; long long h0 = fk.handed, r0 = fk.nRec; const bool plant = getenv("FAMPLANT") != nullptr;   // FAMPLANT: every line is feasible by construction; only the 8 pairs that leave exactly R count, no stock run
#endif /* FINDRUN */
        for (int i = 0; i < q; i++) for (int j = i + 1; j < q; j++) if (sp[i] + sp[j] <= left && !(cd[i] & cd[j])) { if (plant) { if ((N0 & ~cd[i] & ~cd[j]) == R) { np++; want.insert({i, j}); } } else { np++; if (l2.run(N0 & ~cd[i] & ~cd[j])) want.insert({i, j}); } }
#ifndef FINDRUN
        fk.stock = &l2; if (mixOn()) { fk.tl = T[d - 1]; fk.wl = costCat.lastMin; fk.nt = mixN(); } else fk.tl = 0; fk.P.room(q); for (int i = 0; i < q; i++) { FL_PUT(fk.P, i, cd[i]); fk.P.tag[i] = i; } fk.P.n = q;
#else /* FINDRUN */
        fk.gen = genOn(); fk.stock = &l2; if (mixOn()) { fk.tl = T[d - 1]; fk.wl = costCat.lastMin; fk.nt = mixN(); } else fk.tl = 0; fk.P.room(q); for (int i = 0; i < q; i++) { FL_PUT(fk.P, i, cd[i]); fk.P.tag[i] = i; } fk.P.n = q;
#endif /* FINDRUN */
        fk.node(N0, d, left, sp.data(), [&](int a, int b) { got.insert({a, b}); return false; }); if (plant) { for (auto it = got.begin(); it != got.end();) if ((N0 & ~cd[it->first] & ~cd[it->second]) != R) it = got.erase(it); else ++it; clean += fk.handed == h0; hits0 = fk.hits; if ((cnt + 1) % 10 == 0) printf("FAMPLANT: %lld families settled without handing any node over, hits %lld\n", clean, hits0); }
        ny += (long long)want.size(); if (want != got) { bad++; printf("FAMTEST line %lld: want %zu got %zu\n", cnt, want.size(), got.size()); }
        if ((cnt + 1) % 10 == 0) printf("FAMTEST: %lld families, %lld pairs (kernel %lld), %lld feasible, %lld families differ, handed %lld, branchB %lld, HS5 %.1f Gc HS4 %.1f, %.0f s\n", cnt + 1, np, fk.pairs, ny, bad, fk.handed, fk.nB, hsT[5] / 1e9, hsT[4] / 1e9, secs()); cnt++; continue; }
      double t0 = secs(); bool r; if (costReady()) { bcl.stock = &ls; r = bcl.run(R, d); ls.nout = bcl.nout; for (int i = 0; i < bcl.nout; i++) ls.out[i] = bcl.out[i]; } else r = ls.run(R); worst = max(worst, secs() - t0);
      if (r) { u128 U = 0; bool okp = true; for (int i = 0; i < ls.nout; i++) { okp &= isSidon(ls.out[i]) && !(U & ls.out[i]); U |= ls.out[i]; } if (!okp || U != R) printf("BAD WITNESS line %lld\n", cnt); }
      if (r && getenv("WITNESS")) for (int i = 0; i < ls.nout; i++) { printf("SET"); for (u128 y = ls.out[i]; y; y &= y - 1) printf(" %d", OUTP(ctz128(y))); printf("\n"); }
      if (getenv("PERLINE")) { if (getenv("PERTIME")) printf("%d %.6f\n", (int)r, secs() - t0); else printf("%d\n", (int)r); }
      cnt++; yes += r;
    }
    printf("leafbench: %lld leaves, %lld feasible, %.3fs (worst %.4fs), solver nodes %lld tests %lld cover %lld sf nodes %lld aborts %lld\n", cnt, yes, secs(), worst, ls.nodes, ls.tests, ls.lsNodes, ls.sfNodes, ls.sfAborts);
    return 0;
  }
  if (!tracefn.empty()) {
    traceF = fopen(tracefn.c_str(), "wb"); if (!traceF) { fprintf(stderr, "cannot open %s\n", tracefn.c_str()); return 2; }
    unsigned char h[12] = {'S', 'R', 'T', 'R', 'A', 'C', 'E', '1', (unsigned char)n, (unsigned char)k, (unsigned char)useRefl, (unsigned char)(locCap >= 0 ? locCap : 0)};
    fwrite(h, 1, 12, traceF);
  }
  M = maxSidon(n);
  W_ONLY(if (wideBoard()) return 2;)
  int s = k * M - n;
  W_ONLY(s += pc(FX);)
  printf("pack_v3 n=%d k=%d M=%d slack=%d\n", n, k, M, s);
  if (s < 0) { printf("RESULT none (k*M < n) nodes 0 time 0\n"); return 0; }
  loadRulers(M, n - 1, rdir);
  for (auto& r : rulers) { int L = r.back(); for (int off = 1; off + L <= n; off++) { u128 m = 0; for (int x : r) m |= B(x + PSH(off)); S0PUSH(m); } }
  sort(S0.begin(), S0.end(), [](u128 a, u128 b) { int sa = top128(a) - ctz128(a), sb = top128(b) - ctz128(b); if (sa != sb) return sa < sb; return a < b; });
  printf("M-sets: %zu rulers, %zu placements\n", rulers.size(), S0.size());
  rootIx.build(S0.data(), (int)S0.size());
  rootAv.assign(rootIx.W, 0); for (int i = 0; i < rootIx.ns; i++) rootAv[i >> 6] |= 1ULL << (i & 63);
  for (auto& fn : resumefns) {
    FILE* f = fopen(fn.c_str(), "r"); if (!f) continue;
    char line[512]; while (fgets(line, sizeof line, f)) { long long id, sid;
      if (sscanf(line, "task %lld/", &id) == 1 && strstr(line, "result none")) doneTasks.insert(id);
      if (sscanf(line, "sub %lld:%lld", &id, &sid) == 2 && strstr(line, "result none")) doneSub.insert({id, sid}); }
    fclose(f);
  }
  if (!resumefns.empty()) printf("resume: %zu tasks, %zu subtasks already done\n", doneTasks.size(), doneSub.size());
  if (!subSkipFn.empty()) { if (!subListFn.empty()) { printf("subskip: --sublist and --subskip cannot be combined\n"); return 2; } subListFn = subSkipFn; subSkipOn = true; }   // BIG5
  if (!leafListFn.empty()) {   // BIG5
    FILE* f = fopen(leafListFn.c_str(), "r"); if (!f) { printf("leaflist: cannot open %s\n", leafListFn.c_str()); return 2; } static char line[1 << 16]; long long ln = 0;
    while (fgets(line, sizeof line, f)) { ln++; if (line[0] == '#' || strspn(line, " \t\r\n") == strlen(line)) continue; const char* z = strchr(line, '|');
      if (!z) { printf("leaflist: line %lld of %s has no '|'\n", ln, leafListFn.c_str()); return 2; } u128 U = 0; int np = 0, x, nn; bool bad = false;
      for (z++; *z && *z != '|' && *z != '\n';) { if (sscanf(z, "%d%n", &x, &nn) == 1) { if (x < 1 || x > n || (U & PB(x))) bad = true; else { U |= PB(x); np++; } z += nn; } else if (*z == ' ' || *z == '\t' || *z == '\r') z++; else { bad = true; break; } }
      if (bad || !np) { printf("leaflist: line %lld of %s is not a leaf line 'id d T.. | points' with points in 1..%d\n", ln, leafListFn.c_str(), n); return 2; } leafList.push_back({U, ln}); }
    fclose(f); sort(leafList.begin(), leafList.end(), [](const pair<u128, long long>& a, const pair<u128, long long>& b) { if (!(a.first == b.first)) return a.first < b.first; return a.second < b.second; });
    const size_t n0 = leafList.size(); leafList.erase(unique(leafList.begin(), leafList.end(), [](const pair<u128, long long>& a, const pair<u128, long long>& b) { return a.first == b.first; }), leafList.end());
    leafState = new vector<atomic<char>>(leafList.size()); for (auto& x : *leafState) x.store(0); leafListOn = true;
    printf("leaflist: %zu leaves from %s (%zu repeated lines dropped); a leaf is solved iff its point set is listed\n", leafList.size(), leafListFn.c_str(), n0 - leafList.size()); }
  if (!rowSkipFn.empty()) { if (!rowListFn.empty()) { printf("rowskip: --rowlist and --rowskip cannot be combined\n"); return 2; } rowListFn = rowSkipFn; rowSkipOn = true; }   // BIG5
  if (rowCostMode == 3) { printf("hotrows: --hotrows and --coldrows cannot be combined (and each only once)\n"); return 2; }   // BIG5
  if (leafCostMode == 3) { printf("hotleaves: --hotleaves and --coldleaves cannot be combined (and each only once)\n"); return 2; }   // BIG5B
  if (leafCostMode && !rowListFn.empty()) { printf("hotleaves: --hotleaves / --coldleaves cannot be combined with --rowlist or --rowskip\n"); return 2; }   // BIG5B; BIG5C: --hotrows / --coldrows are allowed with the leaf switch
  if (leafCostMode && !leafSkip && !dumpfn.empty()) { printf("hotleaves: --dump with --hotleaves / --coldleaves needs --leafskip (the leaves are written, not decided)\n"); return 2; }   // BIG5B
  if (leafCostMode && dumpStride != 1) { printf("hotleaves: --dumpstride cannot be combined with --hotleaves / --coldleaves\n"); return 2; }   // BIG5B
  if (leafCostMode && leafSkip) famLeafDump = true;   // BIG5B
  if (leafCostMode) printf("%s %d: in every node with two full sets left only the leaves whose full sets cost %s %d together are %s\n", leafCostMode == 1 ? "hotleaves" : "coldleaves", leafCostS, leafCostMode == 1 ? "<=" : "more than", leafCostS, !famLeafDump ? "decided" : dumpfn.empty() ? "counted (--leafskip: nothing is decided)" : "written to the dump file (--leafskip: nothing is decided)");   // BIG5B
  if (rowCostMode) printf("%s %d: in every kernel node only the rows that hold %s family of full sets with cost sum <= %d are run\n", rowCostMode == 1 ? "hotrows" : "coldrows", rowCostS, rowCostMode == 1 ? "a" : "NO", rowCostS);
  if (!rowListFn.empty()) {   // BIG5
    FILE* f = fopen(rowListFn.c_str(), "r"); if (!f) { printf("rowlist: cannot open %s\n", rowListFn.c_str()); return 2; } char line[4096]; long long ln = 0;
    while (fgets(line, sizeof line, f)) { ln++; long long t, s; if (line[0] == '#' || strspn(line, " \t\r\n") == strlen(line)) continue;
      if (sscanf(line, "%lld %lld", &t, &s) != 2 || t < 0 || s < 0) { printf("rowlist: line %lld of %s is not 'task row'\n", ln, rowListFn.c_str()); return 2; } rowList.push_back({t, s}); }
    fclose(f); sort(rowList.begin(), rowList.end()); const size_t n0 = rowList.size(); rowList.erase(unique(rowList.begin(), rowList.end()), rowList.end());
    rowState = new vector<atomic<char>>(rowList.size()); for (auto& x : *rowState) x.store(0); rowListOn = true;
    printf("%s: %zu pairs 'task row' from %s (%zu repeated lines dropped); in the kernel nodes of a task %s\n", rowSkipOn ? "rowskip" : "rowlist", rowList.size(), rowListFn.c_str(), n0 - rowList.size(), rowSkipOn ? "the rows listed for it are skipped" : "only its listed rows are run"); }
  if (!subListFn.empty()) {   // BIG4
    if (!sub2) { subSay(stdout, "--sublist needs --sub2\n"); return 2; }
    FILE* f = fopen(subListFn.c_str(), "r"); if (!f) { subSay(stdout, "cannot open %s\n", subListFn.c_str()); return 2; } char line[4096]; long long ln = 0;
    while (fgets(line, sizeof line, f)) { ln++; long long t, s; if (line[0] == '#' || strspn(line, " \t\r\n") == strlen(line)) continue;
      if (sscanf(line, "%lld %lld", &t, &s) != 2 || t < 0 || s < 0) { subSay(stdout, "line %lld of %s is not 'task sid'\n", ln, subListFn.c_str()); return 2; } subList.push_back({t, s}); }
    fclose(f); sort(subList.begin(), subList.end()); const size_t n0 = subList.size(); subList.erase(unique(subList.begin(), subList.end()), subList.end());
    subState = new vector<atomic<char>>(subList.size()); for (auto& x : *subState) x.store(0); subListOn = true;
    subSay(stdout, "%zu pairs 'task sid' from %s (%zu repeated lines dropped); a subtask is run iff it is %slisted%s\n", subList.size(), subListFn.c_str(), n0 - subList.size(), subSkipOn ? "NOT " : "", (subN > 1) ? " and in the chosen subpart" : ""); }
  if (!dumpfn.empty()) dumpF = fopen(dumpfn.c_str(), "w");
  if (!dumpfn.empty() && !dumpF) { printf("dump: cannot write %s\n", dumpfn.c_str()); return 2; }   // BIG5B
  vector<int> cur; genProfiles(s, M, cur);
  if (!logfn.empty()) logF = fopen(logfn.c_str(), "a");
  long long famN = 0, famP = 0, famS = 0, famH = 0, famO = 0; long long ccC = 0, ccN = 0, ccS = 0, ccH = 0, ccT = 0, sfN = 0, sfA = 0, totNodes = 0, totLeaves = 0, totRun = 0, totTasks = 0, lfNodes = 0, lfTests = 0, lpCalls = 0, lpCuts = 0, lpFail = 0, lpHits = 0; double lpSecs = 0, lpEnum = 0;
  for (size_t pi = 0; pi < profiles.size() && !foundAny; pi++) {
    if (onlyProfile >= 0 && (int)pi != onlyProfile) continue;
    auto& prof = profiles[pi];
    d = prof.size();
    for (int j = 0; j < d; j++) T[j] = M - prof[j];
    sort(T, T + d, greater<int>());
    sumT = 0; for (int j = 0; j < d; j++) sumT += T[j];
    int NF0 = k - d;
    for (int j = 0; j < d; j++) if (useTab && tabs[T[j]].K == 0) {
      for (int L = 126; L >= 1 && tabs[T[j]].K == 0; L--) { string b0 = tdir + "/tab" + to_string(T[j]) + "_L" + to_string(L); if (!(useCmp && tabs[T[j]].open(b0 + ".cbin"))) tabs[T[j]].open(b0 + ".bin"); }
      if (tabs[T[j]].K) printf("table t=%d: %llu rulers, length <= %d\n", T[j], (unsigned long long)tabs[T[j]].count, tabs[T[j]].Lmax);
    }
    if (locCap >= 0 && !locReady && d >= 1 && all_of(T, T + d, [](int t) { return t == 12; })) {
      // the pool is every Sidon 12-subset of [n] of weight <= CAP only if the table holds every 12-mark ruler that can
      // weigh <= CAP: all lengths <= n - 1, or (n = 125) lengths <= 118 (every 12-set of span 119..124 weighs >= 140)
      if (tabs[12].K != 12 || !(tabs[12].Lmax >= n - 1 || ((n == 125 || n == 124) && tabs[12].Lmax >= 118))) { fprintf(stderr, "--loc: needs the 12-mark table of length >= %d\n", n == 125 ? 118 : n - 1); return 2; }
      if (n != 125 && n != 124 && n > 119) { fprintf(stderr, "--loc: weight minimum for 12-sets of span > 118 proved only for n = 125\n"); return 2; }
      if (locCap > 139) { fprintf(stderr, "--loc: CAP must be <= 139 (min weight of 12-sets with span >= 119 is 140, a = 45)\n"); return 2; }
      for (int x = 0; x < WB; x++) wv45[x] = (OUTP(x) < 1 || OUTP(x) > n) ? 0 : max({45 - OUTP(x), 0, OUTP(x) - (n + 1 - 45)});
      tabs[12].forEach([&](u128 r) { int L = top128(r); for (int off = 1; off + L <= n; off++) { int w = wOf(r << PSH(off)); if (w <= locCap) locPool.push_back({w, r << PSH(off)}); } });
      sort(locPool.begin(), locPool.end(), [](const pair<int, u128>& a, const pair<int, u128>& b) { return a.first != b.first ? a.first < b.first : a.second < b.second; });
      printf("loc: pool %zu sets with weight <= %d\n", locPool.size(), locCap);
      locReady = true;
      { set<u128> P; for (auto& p : locPool) P.insert(p.second); long long miss = 0;
        for (auto& p : locPool) { u128 m = 0; for (u128 y = p.second; y; y &= y - 1) m |= B(RSUM - ctz128(y)); if (!P.count(m)) miss++; }
        printf("loc: mirror check %lld missing\n", miss); if (miss) return 2; }
      { unsigned long long hs = 0; for (auto& p : locPool) { unsigned long long h = 1469598103934665603ULL; for (u128 y = p.second; y; y &= y - 1) { h ^= OUTP(ctz128(y)); h *= 1099511628211ULL; } hs += h; } printf("loc: pool hash %llx\n", hs); }
    }
    if (locCap >= 0 && getenv("LOCTEST")) {   // random feasible leaves: 5 disjoint Sidon 12-sets; the floor must never exceed W(R)
      vector<u128> all; tabs[12].forEach([&](u128 r) { all.push_back(r); });
      mt19937_64 rng(1); long long ok = 0, bad = 0, tries = atoll(getenv("LOCTEST")), light = 0;
      for (long long it = 0; it < tries; it++) {
        u128 R = 0; int got = 0;
        int want = (int)(it % (d + 1)); for (int att = 0; att < 20000 && got < want; att++) { u128 S = locPool[rng() % locPool.size()].second; if (S & R) continue; R |= S; got++; }
        for (int att = 0; att < 200000 && got < d; att++) { u128 r = all[rng() % all.size()]; int L = top128(r); if (L + 1 > n) continue;
          // bias toward light sets half of the time: place near the middle
          int off = (it & 1) ? 1 + (int)(rng() % (n - L)) : max(1, min(n - L, (n - L) / 2 + (int)(rng() % 7) - 3));
          u128 S = r << PSH(off); if (S & R) continue; R |= S; got++; }
        if (got < d) continue;
        int W = wOf(R), F = locFloor(R, d); if (F > W) { bad++; printf("BAD floor %d > W %d\n", F, W); } else ok++;
        int nl = 0; for (auto& p : locPool) if (!(p.second & ~R)) nl++; light += nl > 0;
      }
      printf("loctest: %lld ok, %lld bad, %lld with some light set\n", ok, bad, light); return bad ? 3 : 0;
    }
#ifndef FINDRUN
    if ((costOn() || mixOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); }
#else /* FINDRUN */
    if ((costOn() || mixOn() || genOn()) && costCat.t != T[0]) { if (T[0] > 10) openTab(T[0] - 2); costCat.build(n, T[0], costK); } if (genOn()) genSetup(n, openTab);
#endif /* FINDRUN */
    if (mixOn()) { openTab(T[d - 1]); costCat.buildLast(T[d - 1], layerOn && getenv("K2") && getenv("LONG2")); if (layerOn && getenv("K2") && costCat2.t != T[d - 1]) { costCat2 = CostCat(); openTab(T[d - 1] - 2); if (getenv("LONG2")) costCat2.longFile = getenv("LONG2"); costCat2.build(n, T[d - 1], atoi(getenv("K2"))); costCat.lastMin = max(costCat.lastMin, costCat2.cost.empty() ? 0 : min(costCat2.cost[0], costCat2.K + 1)); } }
#ifdef FINDRUN
    if (getenv("PROBE")) {   // PROBE="leaves probes depth seed": time estimate for one leaf by random descent (unbiased): at the first depth levels one child is picked at random among those the cost loop visits, below that the search is run and timed
      int nl, npr, dep, seed; sscanf(getenv("PROBE"), "%d %d %d %d", &nl, &npr, &dep, &seed); mt19937_64 g(seed); int sum = 0; for (int j = 0; j < d; j++) sum += T[j]; int nf = (n - sum) / M; const int b = mixOn() ? mixN() : 0; if (T[0] != 12 || nf < 1) continue;
      printf("PROBE profile %zu: %d full sets, %d classes of %d, %d of %d, K %d, K2 %d\n", pi, nf, d - b, T[0], b, b ? T[d - 1] : 0, costCat.K, costCat2.K); LeafSolver ls; FamKernel fk; fk.stock = &ls; fk.tl = b ? T[d - 1] : 0; fk.wl = b ? costCat.lastMin : 0; fk.nt = b;
      double lim = getenv("PLIM") ? atof(getenv("PLIM")) : 5; vector<double> LT; long long tried = 0, dis = 0; double s2 = secs();
      for (int q = 0; q < 2000000; q++) { u128 V = 0; bool ok = true; for (int i = 0; i < nf && ok; i++) { u128 z = S0[g() % S0.size()]; if (V & z) ok = false; V |= z; } tried++; dis += ok; }
      double cnt = 1; for (int i = 0; i < nf; i++) cnt = cnt * S0.size() / (i + 1); printf("PROBE leaves about %.4g (up to reflection %.4g), placements %zu, random draw %.1f s\n", cnt * dis / tried, cnt * dis / tried / 2, S0.size(), secs() - s2);
      for (int l = 0; l < nl; l++) { u128 V; for (;;) { V = 0; bool ok = true; for (int i = 0; i < nf && ok; i++) { u128 z = S0[g() % S0.size()]; if (V & z) ok = false; V |= z; } if (ok) break; }
        const u128 R = ALL & ~V; int W = 0; for (u128 y = R; y; y &= y - 1) W += costCat.w[ctz128(y)]; if (getenv("LEAFOUT")) { FILE* lf = fopen(getenv("LEAFOUT"), "a"); for (u128 y = R; y; y &= y - 1) fprintf(lf, "%d ", OUTP(ctz128(y))); fprintf(lf, "\n"); fclose(lf); if (atoi(getenv("PLIM")) == 0) continue; } fk.node2(R); fk.row2(V); double sumT = 0, mx = 0; int cut = 0; string br; double e0 = 0; long long h0 = fk.handed, r0 = fk.nRec;
        for (int pr = 0; pr < npr; pr++) { fk.la[0].reset(&fk.rowA, 0, -1, ~R); fk.lb[0].reset(&fk.rowB, 0, -1, ~R); u128 U = R; int w = W, na = d - b, nb = b, la = costCat.cost[0], lbb = b ? fk.wl : 0; double mult = 1; int k = 0; bool dead = false;
          for (; k < dep && na + nb > 2; k++) { if (na * la + nb * lbb > w || (nb && !fk.floorB(k, U, w, na, nb, la, lbb))) { dead = true; break; } const int KA = costCat.K, KB = costCat2.K; int x = (w - nb * lbb) / na, y = lbb - 1; if (x > KA) { if (!nb) break; y = (w - na * (KA + 1)) / nb; x = KA; if (y > KB) break; }
            vector<array<int, 3>> C; if (x >= la) { fk.la[k].need(x); int e = fk.la[k].upto(x); for (int i = 0; i < e; i++) { int c = fk.la[k].L.tag[i]; if (na * c + nb * lbb > w) break; C.push_back({0, i, c}); } }
            int from = 0, lA = max(la, x + 1); if (nb && y >= lbb) { fk.lb[k].need(y); int e = fk.lb[k].upto(y); fk.la[k].need(x); from = fk.la[k].upto(x); for (int i = 0; i < e; i++) { int c = fk.lb[k].L.tag[i]; if (na * lA + nb * c > w) break; C.push_back({1, i, c}); } }
            if (pr < 1) br += " " + to_string(C.size()); if (k == 0) e0 = C.size(); if (C.empty()) { dead = true; break; } auto s = C[g() % C.size()]; mult *= C.size(); u128 z = s[0] ? fk.lb[k].at(s[1]) : fk.la[k].at(s[1]); U &= ~z; w -= s[2];
            if (!s[0]) { fk.la[k + 1].reset(&fk.la[k], s[1] + 1, s[2] - 1, ~U); fk.lb[k + 1].reset(&fk.lb[k], 0, -1, ~U); la = s[2]; na--; } else { fk.la[k + 1].reset(&fk.la[k], from, x, ~U); fk.lb[k + 1].reset(&fk.lb[k], s[1] + 1, s[2] - 1, ~U); la = lA; lbb = s[2]; nb--; } if (na == 0) break; }
          double t = 0; if (!dead) { for (int j = 0; j <= k; j++) { if (na) fk.la[j].need(costCat.K); if (nb && costCat2.K >= 0) fk.lb[j].need(costCat2.K); }   // the lists above are shared with all siblings: fill them before the clock starts, or their one-time cost would be multiplied
          double t0 = cpuT(); bool r = fk.rec2(k, U, w, na, nb, la, lbb); t = cpuT() - t0; if (r) printf("PROBE ** FEASIBLE **\n"); } sumT += t * mult; mx = max(mx, t * mult); if (secs() - s2 > lim * (l + 1) + 60) { npr = max(pr + 1, 1); cut = 1; sumT *= 1.0; LT.push_back(sumT / (pr + 1)); goto nextleaf; } }
        LT.push_back(sumT / npr); nextleaf: printf("PROBE leaf %d: W %d, cap %d, first-level children %.0f, first path%s, est %.4g s (largest probe %.0f%%), handed %lld, nodes %lld\n", l, W, W / d, e0, br.c_str(), LT.back(), 100 * mx / max(1e-9, sumT), fk.handed - h0, fk.nRec - r0); fflush(stdout); if (cut) sscanf(getenv("PROBE"), "%d %d", &nl, &npr); }
      double mu = 0, va = 0; for (double x : LT) mu += x / LT.size(); for (double x : LT) va += (x - mu) * (x - mu); va = sqrt(va / max<size_t>(1, LT.size() - 1) / LT.size()); { double g = 0; for (int i = 0; i < 8; i++) if (hsN[i]) { printf("PROBE old solver, kind %d: %lld nodes, %.3g Gcycles, yes %lld\n", i, hsN[i].load(), hsT[i] / 1e9, hsY[i].load()); } (void)g; } printf("PROBE mean %.4g s +- %.2g per leaf; whole case up to reflection %.4g CPU-h\n", mu, va, mu * cnt * dis / tried / 2 / 3600); continue; }
    if (getenv("SPANS")) {   // SPANS=file or - (standard input, read as it comes): work spans for profiles with one or two full sets. SPANOUT=file: the log. SPANCAP=seconds.
      // A span is a line "i  j p q  j2 p2 q2": row i (first full set), and all positions from (j, p, q) up to, not including, (j2, p2, q2) in lexicographic order. j: second full
      // set, i < j < N, or 0 with one full set; p, q: see pair_fam.h. The row ends at (E, 0, 0), E = N with two full sets, 1 with one. A line with row -1 ends the input, one with -2 a batch.
      // Mirror images: with one full set only rows i <= mirror(i) exist; with two, a pair is searched if the smaller first number of it and its mirror pair is i (both if equal).
      // A span that runs longer than SPANCAP is logged up to where it got and the rest goes back to the front of the queue. Log: "span i j p q j2 p2 q2 leaves .. nodes .. handed .. feasible .. sec ..".
      // "NEED" is printed once per batch, when no more spans wait than there are threads, "DONE n" after every finished input line number n.
      int NF2 = 0; { int sum = 0; for (int j = 0; j < d; j++) sum += T[j]; NF2 = (n - sum) / M; } if (NF2 < 1 || NF2 > 2 || costCat.t != T[0] || !layerOn) { printf("SPANS: this profile is not covered\n"); return 2; }
      const int N = (int)S0.size(); vector<int> mr; { map<u128, int> ix; for (int j = 0; j < N; j++) ix[S0[j]] = j; for (auto& z : S0) { u128 y = 0; for (int e = 1; e <= n; e++) if (z >> PIX(e) & 1) y |= PB(n + 1 - e); mr.push_back(ix.at(y)); } }
      if (getenv("UNITDUMP")) {   // one line per placement: number, number of its mirror image, cost, number of first-level children if it is the only full set (UNITSETS=1: then its points)
        FILE* f = fopen(getenv("UNITDUMP"), "w"); const int WA = costCat.costOf(ALL); vector<long long> ct(N, 0); atomic<int> nx{0}; vector<thread> tv; for (int q = 0; q < nthreads; q++) tv.emplace_back([&] { for (int i; (i = nx++) < N;) if (NF2 == 1 && mr[i] >= i) { const int e = costCat.endOf[min(costCat.K, (WA - costCat.costOf(S0[i])) / d)]; WV_SPLIT(l, h, S0[i]); long long c = 0; for (int j = 0; j < e; j++) c += WV_DISJ(costCat, j, l, h); ct[i] = c; } }); for (auto& t : tv) t.join();
        for (int i = 0; i < N; i++) { fprintf(f, "%d %d %d %lld", i, mr[i], costCat.costOf(S0[i]), ct[i]); if (getenv("UNITSETS")) for (u128 y = S0[i]; y; y &= y - 1) fprintf(f, " %d", OUTP(ctz128(y))); fprintf(f, "\n"); } fclose(f); continue; }
      const bool in = string(getenv("SPANS")) == "-"; FILE* f = in ? stdin : fopen(getenv("SPANS"), "r"); if (!f) return 2; FILE* fo = fopen(getenv("SPANOUT"), "a"); const double cap = getenv("SPANCAP") ? atof(getenv("SPANCAP")) : 1e9; const long long E = NF2 == 1 ? 1 : N;
      double hz; { const u64 a = __rdtsc(); const double t = secs(); while (secs() - t < 0.2) {} hz = (__rdtsc() - a) / (secs() - t); }
      struct Sp { array<long long, 7> a; long long ln; }; deque<Sp> Q; mutex mu; condition_variable cv; bool eof = false, need = false; long long yes = 0, ns = 0, nl = 0; const int b = mixOn() ? mixN() : 0; vector<thread> tv; setvbuf(stdout, nullptr, _IOLBF, 1 << 16); printf("SPANS ready, %d placements\n", N);
      for (int q = 0; q < nthreads; q++) tv.emplace_back([&] { FamKernel* fk = new FamKernel; LeafSolver* ls = new LeafSolver; fk->stock = ls; fk->gen = genOn(); fk->tl = b ? T[d - 1] : 0; fk->wl = b ? costCat.lastMin : 0; fk->nt = b; fk->node2(ALL); long long row = -1;
        for (;;) { Sp u; { unique_lock<mutex> g(mu); for (;;) { if (!eof && (int)Q.size() <= nthreads && !need) { need = true; printf("NEED\n"); } if (eof || !Q.empty()) break; cv.wait(g); } if (Q.empty()) break; u = Q.front(); Q.pop_front(); }
          auto a = u.a; const double t0 = cpuT(); long long lv = 0, ny = 0, r0 = fk->nRec, h0 = fk->handed; fk->ch1 = fk->ch2 = 0; const u128 c = S0[a[0]]; if (row != a[0]) { fk->row2(c); row = a[0]; }
          fk->tEnd = __rdtsc() + (u64)min(9e18, cap * hz); fk->stopped = false; array<long long, 3> at{a[4], a[5], a[6]};
          for (long long j = a[1]; j < E && array<long long, 3>{j, 0, 0} < array<long long, 3>{a[4], a[5], a[6]}; j++) {
            u128 R = ALL & ~c; if (NF2 == 2) { if ((S0[j] & c) || min(mr[a[0]], mr[j]) < a[0]) continue; R &= ~S0[j]; }
            if (j > a[1] && __rdtsc() >= fk->tEnd) { at = {j, 0, 0}; break; }
            fk->span(j == a[1] ? a[2] : 0, j == a[1] ? a[3] : 0, j == a[4] ? a[5] : FamKernel::END, j == a[4] ? a[6] : 0); lv++;
            if (fk->leaf2(R, costCat.costOf(R), d)) { ny++; lock_guard<mutex> g(mu); fprintf(fo, "FEASIBLE %lld %lld line %lld :", a[0], j, u.ln); for (u128 y = R; y; y &= y - 1) fprintf(fo, " %d", OUTP(ctz128(y))); fprintf(fo, "\n"); fflush(fo); printf("FEASIBLE\n"); }
            if (fk->stopped) { at = {j, fk->atP, fk->atQ}; break; } }
          const bool part = at != array<long long, 3>{a[4], a[5], a[6]}; lock_guard<mutex> g(mu); yes += ny; ns++;
          fprintf(fo, "span %lld %lld %lld %lld %lld %lld %lld leaves %lld first %lld second %lld nodes %lld handed %lld feasible %lld sec %.3f line %lld\n", a[0], a[1], a[2], a[3], at[0], at[1], at[2], lv, fk->ch1, fk->ch2, fk->nRec - r0, fk->handed - h0, ny, cpuT() - t0, u.ln); fflush(fo);
#ifdef SOLREC
          if (!fk->tH.empty()) { fprintf(fo, "TERM line %lld n %lld :", u.ln, (long long)fk->tH.size()); for (auto& kv : fk->tH) fprintf(fo, " %u:%u:%u:%lld", kv.first >> 20, (kv.first >> 8) & 4095, kv.first & 255, kv.second); fprintf(fo, "\n"); fk->tH.clear(); }
          for (size_t si = 0; si < fk->sols.size(); si++) { fprintf(fo, "SOL line %lld row %lld k %d :", u.ln, a[0], fk->solK[si]); for (int z = 0; z < 14; z++) if (fk->sols[si][z]) SOLPRINT(fo, fk->sols[si][z]); fprintf(fo, "\n"); } if (!fk->sols.empty()) { fprintf(fo, "SOLW line %lld halves %lld\n", u.ln, fk->solW); fk->sols.clear(); fk->solK.clear(); } fk->solW = 0; fflush(fo);
#endif /* SOLREC */
          if (part) { Q.push_front({{a[0], at[0], at[1], at[2], a[4], a[5], a[6]}, u.ln}); cv.notify_one(); } else printf("DONE %lld\n", u.ln); }
        delete fk; delete ls; });
      bool bad = false; char ln[512]; while (fgets(ln, sizeof ln, f)) { array<long long, 7> a; const int c = sscanf(ln, "%lld %lld %lld %lld %lld %lld %lld", &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6]); if (c >= 1 && a[0] == -1) break; if (c >= 1 && a[0] == -2) { lock_guard<mutex> g(mu); need = false; cv.notify_all(); continue; }
        if (c != 7 || a[0] < 0 || a[0] >= N || (NF2 == 1 ? a[1] != 0 || mr[a[0]] < a[0] : a[1] <= a[0]) || a[2] < 0 || a[3] < 0 || a[5] < 0 || a[6] < 0 || a[4] > E || (a[4] == E && (a[5] || a[6])) || !(array<long long, 3>{a[1], a[2], a[3]} < array<long long, 3>{a[4], a[5], a[6]})) { printf("SPANS: bad line %s", ln); bad = true; break; }
        lock_guard<mutex> g(mu); Q.push_back({a, nl++}); cv.notify_one(); }
      { lock_guard<mutex> g(mu); eof = true; if (bad) Q.clear(); cv.notify_all(); } for (auto& t : tv) t.join(); fclose(fo); if (bad) return 2; printf("SPANS profile %zu: %lld lines, %lld spans done, feasible %lld\n", pi, nl, ns, yes); continue; }
#endif /* FINDRUN */
    if (getenv("FAMROOT") && costReady()) {   // test: a profile with two full sets as ONE family, node = [n], all placements, no reflection
      int NF2 = 0; { int sum = 0; for (int j = 0; j < d; j++) sum += T[j]; NF2 = (n - sum) / M; } if (NF2 != 2) continue;
      vector<int> sp; for (auto& z : S0) sp.push_back(top128(z) - ctz128(z)); atomic<int> nx{0}; vector<int> mr; if (getenv("ROOTMIR")) { map<u128, int> ix; for (size_t j = 0; j < S0.size(); j++) ix[S0[j]] = (int)j; for (auto& z : S0) { u128 y = 0; for (int e = 1; e <= n; e++) if (z >> PIX(e) & 1) y |= PB(n + 1 - e); mr.push_back(ix.at(y)); } } long long sk = 0;
      vector<thread> tv; mutex mu; long long np = 0, ny = 0, ho = 0; double t1 = secs(); FILE* fo = fopen(getenv("FAMROOT"), "w");
      for (int q = 0; q < nthreads; q++) tv.emplace_back([&] { FamKernel* fk = new FamKernel; LeafSolver* ls = new LeafSolver; fk->stock = ls; fk->rowNext = &nx; if (!mr.empty()) fk->mir = mr.data(); fk->rowR = famRowR; fk->rowN = famRowN; int N = (int)S0.size(); fk->P.room(N); for (int j = 0; j < N; j++) { FL_PUT(fk->P, j, S0[j]); fk->P.tag[j] = j; } fk->P.n = N;
        fk->node(ALL, d, 1000, sp.data(), [&](int a, int b) { lock_guard<mutex> g(mu); ny++; fprintf(fo, "0 %d", d); for (int j = 0; j < d; j++) fprintf(fo, " %d", T[j]); fprintf(fo, " |"); for (u128 y = ALL & ~S0[a] & ~S0[b]; y; y &= y - 1) fprintf(fo, " %d", OUTP(ctz128(y))); fprintf(fo, "\n"); fflush(fo); return false; });
        lock_guard<mutex> g(mu); np += fk->pairs - fk->mirSkip; sk += fk->mirSkip; ho += fk->handed; delete fk; delete ls; });
      for (auto& t : tv) t.join(); fclose(fo); { long long rr = 0; for (size_t j = 0; j < S0.size(); j++) rr += (long long)j % famRowN == famRowR; printf("FAMROOT-ROWS part %d/%d rows %lld mirror %s\n", famRowR, famRowN, rr, mr.empty() ? "no" : "yes"); }
      printf("FAMROOT profile %zu: rows %zu pairs %lld feasible %lld handed %lld time %.1fs\n", pi, S0.size(), np, ny, ho, secs() - t1); continue; }
    KW = 0;
    if (!wParams.empty()) {
      bool ok = true; for (int j = 0; j < d; j++) if (T[j] >= 4 && (tabs[T[j]].K != T[j] || tabs[T[j]].Lmax < n - 1)) ok = false;
      if (ok) {
        KW = min((int)wParams.size(), 4);
        for (int kk = 0; kk < KW; kk++) { int a = wParams[kk]; for (int x = 0; x < WB; x++) wv[kk][x] = (OUTP(x) < 1 || OUTP(x) > n) ? 0 : max({a - OUTP(x), 0, OUTP(x) - (n + 1 - a)}); shortMinW[kk] = shortMaxW[kk] = 0; }
        map<int, pair<array<long long, 4>, array<long long, 4>>> mm;
        for (int j = 0; j < d; j++) {
          int t = T[j]; if (t == 0) continue;
          if (!mm.count(t)) {
            array<long long, 4> lo, hi; lo.fill(LLONG_MAX); hi.fill(LLONG_MIN);
            if (t < 4) { for (int kk = 0; kk < KW; kk++) { lo[kk] = 0; long long h = 0; vector<int> ws(wv[kk] + PLO, wv[kk] + PHI + 1); sort(ws.rbegin(), ws.rend()); for (int i = 0; i < t; i++) h += ws[i]; hi[kk] = h; } }   // trivial bounds
            else tabs[t].forEach([&](u128 r) {
              int mk[16], c = 0; for (u128 y = r; y; y &= y - 1) mk[c++] = ctz128(y);
              int L = mk[c - 1];
              for (int off = 1; off + L <= n; off++) for (int kk = 0; kk < KW; kk++) { long long s2 = 0; for (int q = 0; q < c; q++) s2 += wv[kk][mk[q] + PSH(off)]; lo[kk] = min(lo[kk], s2); hi[kk] = max(hi[kk], s2); }
            });
            mm[t] = {lo, hi};
          }
          for (int kk = 0; kk < KW; kk++) { shortMinW[kk] += mm[t].first[kk]; shortMaxW[kk] += mm[t].second[kk]; }
        }
        for (int kk = 0; kk < KW; kk++) printf("weights a=%d: short classes total weight in [%lld, %lld]\n", wParams[kk], shortMinW[kk], shortMaxW[kk]);
      } else printf("weights: skipped for this profile (no full table for a short size)\n");
    }
    double t0 = secs();
    // count tasks
    Searcher* cntp = new Searcher(); Searcher& cnt = *cntp; cnt.NF = NF0; cnt.countMode = true;   // on the heap (about 2 MB), like the workers
    traceProf = prof; string rbuf; if (traceF) cnt.tb = &rbuf;     // the root record comes from the count pass
    cnt.search(0, &rootIx, rootAv.data());
    const long long ntask = cnt.taskCounter;
    if (traceF) { cnt.tb = nullptr; tChunk('R', ntask, 0, rbuf); }
    delete cntp;
    vector<atomic<char>> cl(max(1LL, ntask)); for (auto& c : cl) c = 0; claimed = &cl;
    vector<LsTask> lsv(leafSplit > 1 ? max(1LL, ntask) : 0); lsTasks = &lsv;   // BIG5E-L
    if (subListOn) for (size_t i = 0; i < subList.size(); i++) if (subList[i].first >= ntask && (*subState)[i].load() != 3) { (*subState)[i].store(3); subSay(stdout, "NOT FOUND %lld:%lld (profile %zu has %lld tasks)\n", subList[i].first, subList[i].second, pi, ntask); if (logF) subSay(logF, "NOT FOUND %lld:%lld (profile %zu has %lld tasks)\n", subList[i].first, subList[i].second, pi, ntask); }   // BIG4
    if (logF) { fprintf(logF, "# pack n=%d k=%d split=%d tasks=%lld part=%d/%d profile=%zu q1budget=0 refl=%d pairub=0 leafcol=5 shortlists=0 leafmode=-1 sub2=%d subpart=%d/%d engine=v3 table=%s idx=%d semin=%d weights=%s leafskip=%d cost=%d fam=%d sflast=%d loc=%d/%d\n", n, k, splitDepth, ntask, part, nparts, pi, (int)useRefl, (int)sub2, subPart, subN, !useTab ? "none" : useCmp ? "cbin" : "bin", useIdx2 ? idxLevel : 0, seMin, wStr.c_str(), (int)leafSkip, costK, (int)famOn, sfLast, locCap, locMode); fflush(logF); }
    vector<Searcher*> ws(nthreads); vector<thread> th;
#ifdef USE_GPU
    if (gpuOn) { if (!famOn || leafSkip || !(costReady() || mixOn())) gpuOn = 0; else { static bool ini = false; if (ini) { printf("--gpu: one profile per run\n"); return 2; } ini = true; gpuInit((const unsigned long long*)costCat.lo.data(), (const unsigned long long*)costCat.hi.data(), costCat.cost.data(), (int)costCat.cost.size(), costCat.K, gpuOn, getenv("GPUMA") ? atoi(getenv("GPUMA")) : 40, getenv("GPUMC") ? atoi(getenv("GPUMC")) : 25); gpuTask = new vector<atomic<long long>>(max(1LL, ntask)); for (auto& z : *gpuTask) z = 0; } }
#endif
    for (int t = 0; t < nthreads; t++) {
      ws[t] = new Searcher(); ws[t]->NF = NF0;
      th.emplace_back([t, &ws]() { ws[t]->search(0, &rootIx, rootAv.data());
#ifdef USE_GPU
        if (gpuOn) ws[t]->gpuFlush();
#endif
      });
    }
    for (auto& x : th) x.join();
#ifdef USE_GPU
    if (gpuOn) { printf("gpu: batches %lld survivors %lld feasible %lld\n", (long long)gpuBatches, (long long)gpuSurv, (long long)gpuYes); if (logF && !foundAny) for (long long z = 0; z < ntask; z++) if (z % nparts == part && z >= taskLo && z < taskHi) fprintf(logF, "gtask %lld leaves %lld\n", z, (long long)(*gpuTask)[z]); }
#endif
    long long pn = 0, pl = 0, pr = 0;
    if (leafSplit > 1 && !foundAny) for (auto& z : lsv) if (z.next.load() > 0 && !z.line) lsOpen++;   // BIG5E-L: started, not all parts ended
    for (auto* w : ws) { lsWantSum += w->fam.lsWant; lsGotSum += w->fam.lsGot; }   // BIG5E-L
    for (auto* w : ws) { limitAdd(w->fam); smallAdd(smallSum, w->fam.sh); pkSum[0] += w->fam.rowsPk; pkSum[1] += w->fam.leavesPk; pkSum[2] += w->fam.rowsOld; pkSum[3] += w->fam.leavesOld; pkSum[10] += w->fam.rowsUnfit;   // PACKROW; BIG5D-R: rowsUnfit
#ifdef PACKROW
      pkSum[4] += w->fam.pk.spills; pkSum[5] += w->fam.pkBad; for (int k = 1; k < 9; k++) pkSum[10 + k] += w->fam.pk.hl[k];
#ifdef PACKCHECK
      for (int k = 1; k < 9; k++) pkSum[20 + k] += w->fam.hlOld[k - 1];
      for (int k = 1; k < 5; k++) pkSum[5 + k] += w->fam.pkWhy[k];   // BIG5D-R
#endif
#endif
    }
    for (auto* w : ws) { leafKeptAll += w->fam.leavesKept; leafCutAll += w->fam.leavesCut; rowKeptAll += w->fam.rowsKept; rowCutAll += w->fam.rowsCut; pn += w->nodes; pl += w->leaves; pr += w->tasksRun; lfNodes += w->leaf.nodes; lfTests += w->leaf.tests; sfN += w->leaf.sfNodes; sfA += w->leaf.sfAborts; ccC += w->cl.calls; famN += w->fam.nodes; famP += w->fam.pairs; famS += w->fam.scanned; famH += w->fam.hits; famO += w->fam.handed; for (int z = 0; z < 2; z++) for (int l = 0; l < 12; l++) { chFill[z][l] += w->fam.lv[z][l][0]; chScan[z][l] += w->fam.lv[z][l][1]; } chMissT += w->fam.chMiss; chFromT = w->fam.chFrom; ccN += w->cl.nodes; ccS += w->cl.scanned; ccH += w->cl.handed; ccT += w->cl.handedTop;
#ifdef USE_HIGHS
      lpCalls += w->lp.calls; lpCuts += w->lp.cuts; lpFail += w->lp.certFail; lpSecs += w->lp.secs; lpHits += w->lp.cacheHits; lpEnum += w->lp.enumSecs;
#endif
      delete w; }
    if (logF) { fprintf(logF, "end profile %zu tasks %lld tasks_run %lld result %s\n", pi, ntask, pr, foundAny ? "FOUND" : "none"); fflush(logF); }
    printf("profile %zu (", pi); for (size_t i = 0; i < prof.size(); i++) printf("%s%d", i ? "," : "", prof[i]);
    printf(") done: tasks %lld/%lld packing nodes %lld leaves %lld time %.2fs%s\n", pr, ntask, pn, pl, secs() - t0, foundAny ? " FOUND" : "");
    totNodes += pn; totLeaves += pl; totRun += pr; totTasks += ntask;
  }
  if (famN) printf("fam: nodes %lld pairs %lld sets scanned %lld hits %lld nodes handed to the stock solver %lld\n", famN, famP, famS, famH, famO);
  {   // PACKROW: the kernel used. BIG5D-R: printed in every run and written to the log too; the rows that did not fit the packed form are counted;
      // the test switch is named; a last line and exit status 5 if the kernels differ on a leaf (compare build)
    char kl[1600]; int kq = 0;
    if (!famN) kq = snprintf(kl, sizeof kl, "leaf kernel: none (no node of the family form in this run)");
    else if (famLeafDump) kq = snprintf(kl, sizeof kl, "leaf kernel: none (the leaves were written, not decided)");
#ifdef PACKROW
    else {
      kq = snprintf(kl, sizeof kl, "leaf kernel: %s%s; packed kernel: rows %lld leaves %lld; list kernels: rows %lld leaves %lld, of these rows %lld did not fit the packed form", leafKernel == 2 ? "check (packed rows: both kernels on every leaf)" : leafKernel ? "packed" : "lists",
        packAny && leafKernel ? " with the TEST SWITCH PACKANY (any class size, 2 to 8 classes; levels counted so that level 8 is the last class)" : "", pkSum[0], pkSum[1], pkSum[2], pkSum[3], pkSum[10]);
      if (pkSum[1]) { kq += snprintf(kl + kq, sizeof kl - kq, "; classes chosen by level"); for (int k = 1; k < 9; k++) kq += snprintf(kl + kq, sizeof kl - kq, " %lld", pkSum[10 + k]); kq += snprintf(kl + kq, sizeof kl - kq, "; lists moved to memory %lld", pkSum[4]); }
#ifdef PACKCHECK
      if (leafKernel == 2) { kq += snprintf(kl + kq, sizeof kl - kq, "; by the list kernel"); for (int k = 1; k < 9; k++) kq += snprintf(kl + kq, sizeof kl - kq, " %lld", pkSum[20 + k]); kq += snprintf(kl + kq, sizeof kl - kq, "; leaves that differ %lld", pkSum[5]); }
#endif
    }
#else
    else kq = snprintf(kl, sizeof kl, "leaf kernel: lists; list kernels: rows %lld leaves %lld (this build has no packed kernel)", pkSum[2], pkSum[3]);
#endif
    (void)kq; printf("%s\n", kl); if (logF) { fprintf(logF, "%s\n", kl); fflush(logF); }
    if (famN && !famLeafDump) { const string sl = limitLine(); printf("%s\n", sl.c_str()); if (logF) { fprintf(logF, "%s\n", sl.c_str()); fflush(logF); } }   // FREELIMITS
    if (famN && !famLeafDump) { const string sl = smallLine(smallSum); printf("%s\n", sl.c_str()); if (logF) { fprintf(logF, "%s\n", sl.c_str()); fflush(logF); } }   // SMALLNODE
#ifdef PACKCHECK
    if (pkSum[5]) { snprintf(kl, sizeof kl, "KERNELS DIFFER on %lld leaves (answers %lld, hand-overs %lld, counts by level %lld, free points of the nodes %lld): exit status 5", pkSum[5], pkSum[6], pkSum[7], pkSum[8], pkSum[9]);
      printf("%s\n", kl); if (logF) { fprintf(logF, "%s\n", kl); fflush(logF); } }
#endif
  }
  printf("big: family nodes above the old candidate limit %lld (limits: early branch %d, clique %d, family form %d)\n", (long long)bigCnt, preMax, cliqueMax, famMax);   // BIG
  if (famN && layerOn) { printf("chain: lists kept from depth %d (CHAIN);", chFromT); const char* nm[2] = {"main size", "smaller sizes"};   // BIG3
    for (int z = 0; z < 2; z++) { bool any = false; for (int l = 0; l < 12; l++) any |= chFill[z][l] != 0; if (!any) continue; printf(" %s:", nm[z]);
      for (int l = 0; l < 12; l++) if (chFill[z][l]) { if (l == 10) printf(" node"); else if (l == 11) printf(" row"); else printf(" depth %d", l); printf(" fills %lld scanned %lld;", chFill[z][l], chScan[z][l]); } }
    printf(" nodes filled from the catalogue because the stack was not their prefix: %lld\n", chMissT); }
  if (subHash) printf("subhash: subtask (task, sid) selected iff splitmix64(task * 2^32 + sid) mod %d == %d\n", subN, subPart);   // BIG3
  if (costK >= 0) printf("cost rule: leaves %lld nodes %lld sets scanned %lld nodes handed to the stock solver %lld (whole leaves %lld)\n", ccC, ccN, ccS, ccH, ccT);
  printf("loc: leaves cut %lld, pairs cut %lld\n", (long long)locCutLeaves, (long long)locCutPairs);
  printf("leaf solver: nodes %lld table tests %lld; weight prunes %lld, leaves cut by weight %lld; sf nodes %lld aborts %lld\n", lfNodes, lfTests, wPrune, wLeaf, sfN, sfA);
  if (lpLevels) printf("lp filter: calls %lld cuts %lld (cache hits %lld, certificate check failed %lld) time %.1f s (enum %.1f s)\n", lpCalls, lpCuts, lpHits, lpFail, lpSecs, lpEnum);
  if (leafListOn) {   // BIG5
    long long met = 0; for (auto& x : *leafState) met += x.load();
    printf("leaflist: %zu leaves listed; met and solved %lld; not met %lld; leaves skipped %lld%s\n", leafList.size(), met, (long long)leafList.size() - met, leafListSkipped.load(), foundAny ? " (the run stopped at a split: leaves not met may only be unreached)" : "");
    long long shown = 0; for (size_t i = 0; i < leafList.size(); i++) if (!(*leafState)[i].load()) { if (shown++ < 50) { printf("leaflist: NOT MET line %lld of %s\n", leafList[i].second, leafListFn.c_str()); if (logF) fprintf(logF, "leaflist: NOT MET line %lld of %s\n", leafList[i].second, leafListFn.c_str()); } }
    if (shown > 50) printf("leaflist: .. and %lld more not met\n", shown - 50);
    if (logF) { fprintf(logF, "leaflist: %zu leaves listed; met and solved %lld; not met %lld; leaves skipped %lld\n", leafList.size(), met, (long long)leafList.size() - met, leafListSkipped.load()); fflush(logF); } }
  if (rowListOn) {   // BIG5
    const char* rt = rowSkipOn ? "rowskip" : "rowlist"; long long c[4] = {0, 0, 0, 0}; for (size_t i = 0; i < rowList.size(); i++) c[(int)(*rowState)[i].load()]++;
    printf("%s: %zu pairs listed; reached %lld; NOT FOUND %lld (task run, row not reached: %lld; no such task: %lld); in tasks this run did not do %lld%s\n", rt, rowList.size(), c[2], c[1] + c[3], c[1], c[3], c[0], foundAny ? " (the run stopped at a split: rows not reached may only be unreached)" : "");
    if (logF) fprintf(logF, "%s: %zu pairs listed; reached %lld; NOT FOUND %lld (task run, row not reached: %lld; no such task: %lld); in tasks this run did not do %lld\n", rt, rowList.size(), c[2], c[1] + c[3], c[1], c[3], c[0]);
    long long shown = 0; for (size_t i = 0; i < rowList.size(); i++) if ((*rowState)[i].load() == 1 && shown++ < 200) { printf("%s: NOT FOUND %lld:%lld (its task was run and no kernel node reached a row with that number: past the end of the list or past the span cut, no leaves there)\n", rt, rowList[i].first, rowList[i].second); if (logF) fprintf(logF, "%s: NOT FOUND %lld:%lld (its task was run and no kernel node reached a row with that number)\n", rt, rowList[i].first, rowList[i].second); }
    if (shown > 200) printf("%s: .. and %lld more rows not reached\n", rt, shown - 200);
    if (logF) fflush(logF); }
  if (rowCostMode) {   // BIG5
    printf("%s %d: rows run %lld, rows skipped by the rule %lld (a row is hot iff the cost of the full sets above the node + the row's set + its cheapest partner is <= %d)\n", rowCostMode == 1 ? "hotrows" : "coldrows", rowCostS, rowKeptAll, rowCutAll, rowCostS);
    if (logF) { fprintf(logF, "%s %d: rows run %lld, rows skipped by the rule %lld\n", rowCostMode == 1 ? "hotrows" : "coldrows", rowCostS, rowKeptAll, rowCutAll); fflush(logF); } }
  if (leafCostMode) {   // BIG5B
    printf("%s %d: leaves run %lld, leaves skipped by the rule %lld (a leaf is hot iff the cost of its full sets is <= %d)\n", leafCostMode == 1 ? "hotleaves" : "coldleaves", leafCostS, leafKeptAll, leafCutAll, leafCostS);
    if (logF) { fprintf(logF, "%s %d: leaves run %lld, leaves skipped by the rule %lld\n", leafCostMode == 1 ? "hotleaves" : "coldleaves", leafCostS, leafKeptAll, leafCutAll); fflush(logF); }
    if (rowOutside.load()) { printf("rows: WARNING %lld leaves were solved outside the family form; the leaf cost switch does not apply there\n", rowOutside.load());
      if (logF) { fprintf(logF, "rows: WARNING %lld leaves were solved outside the family form; the leaf cost switch does not apply there\n", rowOutside.load()); fflush(logF); } } }
  if ((rowListOn || rowCostMode) && rowOutside.load()) { printf("rows: WARNING %lld leaves were solved outside the family form; the row switches do not apply there\n", rowOutside.load()); if (logF) { fprintf(logF, "rows: WARNING %lld leaves were solved outside the family form; the row switches do not apply there\n", rowOutside.load()); fflush(logF); } }
  if (subListOn) {   // BIG4
    long long c[4] = {0, 0, 0, 0}; for (size_t i = 0; i < subList.size(); i++) c[(int)(*subState)[i].load()]++;
    subSay(stdout, "%zu pairs listed; met in the numbering %lld; NOT FOUND %lld (task run, no child with that number: %lld; no such task: %lld); in tasks this run did not do %lld%s\n", subList.size(), c[2], c[1] + c[3], c[1], c[3], c[0], foundAny ? " (the run stopped at a split: pairs not met may only be unreached)" : "");
    for (size_t i = 0; i < subList.size(); i++) if ((*subState)[i].load() == 1) { subSay(stdout, "NOT FOUND %lld:%lld (its task was run and has no child with that number)\n", subList[i].first, subList[i].second); if (logF) subSay(logF, "NOT FOUND %lld:%lld (its task was run and has no child with that number)\n", subList[i].first, subList[i].second); }
    if (logF) fflush(logF); }
  if (famLeafDump) {   // BIG5B
    if (dumpF && (fflush(dumpF) != 0 || ferror(dumpF))) famDumpBad = true;
    char dl[600]; if (dumpF) snprintf(dl, sizeof dl, "dump: %lld leaf lines written to %s%s", famDumpN.load(), dumpfn.c_str(), famDumpBad ? " -- WRITE ERROR, the file is NOT complete" : ""); else snprintf(dl, sizeof dl, "dump: %lld leaves counted, no --dump file", famDumpN.load());
    printf("%s\n", dl); if (logF) { fprintf(logF, "%s\n", dl); fflush(logF); } }
  if (leafSkip) printf("WARNING: --leafskip: leaves were NOT tested, result is meaningless\n");
  if (smallMode && smallCut >= 0) { const char* w = "WARNING: --smallcut: small nodes were NOT searched completely, result is meaningless"; printf("%s\n", w); if (logF) { fprintf(logF, "%s\n", w); fflush(logF); } }
  if (leafSplit > 1) {   // BIG5E-L: the one extra line of a run with --leafsplit (standard output only)
    printf("leafsplit %d: every task in %d parts (part q: the leaves at the positions q mod %d of each row's list); parts run %lld, tasks finished %lld, position sums %016llx %016llx", leafSplit, leafSplit, leafSplit, lsPartsRun, totRun, lsWantSum, lsGotSum);
    if (lsFoundTask >= 0) printf("; split found in part %d of task %lld", lsFoundPart, lsFoundTask); printf("\n"); }
  if (foundAny) {
    bool ok = verifyPartition(solution);
    printf("RESULT exists nodes %lld leaves %lld time %.3f verified=%s\n", totNodes, totLeaves, secs(), ok ? "yes" : "NO");
    for (auto& c : solution) { printf("  {"); for (size_t i = 0; i < c.size(); i++) printf("%s%d", i ? "," : "", c[i]); printf("} size %zu\n", c.size()); }
    if (!solfn.empty()) { FILE* f = fopen(solfn.c_str(), "w"); for (auto& c : solution) { for (size_t i = 0; i < c.size(); i++) fprintf(f, "%s%d", i ? " " : "", c[i]); fprintf(f, "\n"); } fclose(f); }
    return ok ? 0 : 3;
  }
  bool complete = !subListOn && !leafListOn && !rowListOn && !rowCostMode && !leafCostMode && nparts == 1 && subN == 1 && famRowN == 1 && taskLo == 0 && taskHi == LLONG_MAX && onlyProfile < 0 && doneTasks.empty() && doneSub.empty() && !leafSkip && !(smallMode && smallCut >= 0);
  for (int j = 0; j < 8; j++) if (hsN[j]) printf("HS %d calls %lld yes %lld Gcycles %.2f us/call %.1f\n", j, (long long)hsN[j], (long long)hsY[j], hsT[j] / 1e9, hsT[j] / 4300.0 / hsN[j]);
  if (leafSplit > 1 && (lsOpen || lsPartsRun != (long long)leafSplit * totRun || famP != pkSum[1] + pkSum[3] + frSum[1] || lsWantSum != lsGotSum)) {   // BIG5E-L: the guards; no RESULT line if one fails
    char b[400]; snprintf(b, sizeof b, "LEAFSPLIT %d: tasks without all their parts %lld; parts run %lld for %lld tasks; leaves decided %lld, pairs of the rows %lld; position sums %s: NO RESULT, exit status 6", leafSplit, lsOpen, lsPartsRun, totRun, pkSum[1] + pkSum[3] + frSum[1], famP, lsWantSum == lsGotSum ? "equal" : "DIFFERENT");
    printf("%s\n", b); if (logF) { fprintf(logF, "%s\n", b); fflush(logF); } return 6; }
  printf("RESULT %s nodes %lld leaves %lld time %.3f tasks_run %lld/%lld\n", complete ? "none" : "none-in-this-part", totNodes, totLeaves, secs(), totRun, totTasks);
  if (frSum[3]) printf("LIMIT RULES DIFFER on %lld leaves: exit status 8\n", frSum[3]);   // FREELIMITS
  return famDumpBad ? 4 : pkSum[5] ? 5 : frSum[3] ? 8 : 0;   // BIG5B: 4 = the leaf dump could not be written; BIG5D-R: 5 = --leafkernel check found leaves on which the kernels differ
}
