// wideset.h -- the point-set type and every width-dependent name of pack_v3w.cpp / leaf_costw.h / pair_famw.h.
//
//   -DWBITS=128 (default)  the stock program: sets are `unsigned __int128`. Every macro below then expands to exactly the
//                          tokens of the upstream source, so the preprocessed program is token-identical to upstream
//                          (a token check of the sources confirmed this for the three layers).
//   -DWBITS=192 | 256      sets are WSet: 3 or 4 uint64_t words with only the operations the solver uses.
//   -DWBITS=128 -DWSTRUCT  the wide code paths with a 2-word WSet (control build: separates "value type" from "width").
// Layers (as upstream):   none = scripts/exact_cover/pack_v3.cpp;  -DFINDRUN = + the find-run patch of the [121] search (span mode,
//                          PROBE, FORCE, any mix of sizes);  -DFINDRUN -DSOLREC = + the SOL / TERM / COUNTALL records.
// Only in the wide builds (nothing of this is compiled in the stock build):
//   OFFSET=s   test hook: the board is bits s+1 .. s+n of the set words instead of 1 .. n. Input and output keep the point
//              numbers 1 .. n, so a run with OFFSET must print exactly what the same run prints without it.
//   MOVR=m     full class size m instead of the largest Sidon size of [n] (classes larger than m are then NOT searched).
//   FIXED="x1 x2 .."  points already used by classes placed by hand: taken off the board; k = classes still to place.
//              The rest of the board must be mirror symmetric, or --norefl must be given.
//   SFNOCOMP=1 test hook: the SF leaf engine never uses its compressed (<= 64 points) version; same answers and node counts.
//   LINEFILE=file  line mode, see the comment at "line mode" in pack_v3w.cpp (needs -DFINDRUN).
#ifndef WIDESET_H
#define WIDESET_H
#ifndef WBITS
#define WBITS 128
#endif
#if WBITS != 128 && WBITS != 192 && WBITS != 256
#error "WBITS must be 128, 192 or 256"
#endif
#if defined(SOLREC) && !defined(FINDRUN)
#error "SOLREC needs FINDRUN"
#endif

#if WBITS == 128 && !defined(WSTRUCT)
// ============================== stock: upstream tokens ==============================
#define WSTOCK 1
#define WB 128                 // number of bit positions: arrays indexed by point, difference or length
#define WB1 127                // top bit position (reversed differences; "no limit" for a length)
#define WB2 126                // longest ruler-list file name looked for
#define NTOP 127               // largest n
#define WBYTES 16
#define KSEEN 130
#define GOLMAX 14
#define PB(i) B(i)             // point i of the board as a set
#define PLO 1                  // first and last point of the board (bit positions)
#define PHI n
#define RSUM n + 1             // the mirror image of bit x is bit RSUM - x
#define OUTP(x) x              // bit position -> point number
#define PSH(o) o               // placement offset -> shift
#define PIX(x) x               // point number -> bit position
#define TABMASK(m, p) memcpy(&m, p, 16)
#define S0PUSH(m) S0.push_back(m)
#define WV_DECL(T) T lo, hi
#define WV_ASSIGN(n_, v) lo.assign(n_, v); hi.assign(n_, v)
#define WV_RESIZE(n_, v) lo.resize(n_, v); hi.resize(n_, v)
#define WV_PUT(i, s) lo[i] = (u64)s; hi[i] = (u64)(s >> 64)
#define WV_GET(X, i) ((u128)X.hi[i] << 64) | X.lo[i]
#define WV_PP(X) X lo.data(), X hi.data()
#define FL_PUT(L, i, z) L.lo[i] = (u64)z; L.hi[i] = (u64)(z >> 64)
#define WV_SPLIT(l, h, s) const u64 l = (u64)s, h = (u64)(s >> 64)
#define WV_DISJ(C, j, l, h) !((C.lo[j] & l) | (C.hi[j] & h))
#define SOLPRINT(fo, X) fprintf(fo, " %016llx%016llx", (unsigned long long)(X >> 64), (unsigned long long)X)
#define W_ONLY(...)

#else
// ============================== wide ==============================
#define NW (WBITS / 64)
#define WB WBITS
#define WB1 (WBITS - 1)
#define WB2 (WBITS - 2)
#define NTOP (WBITS - 1 - OFF)
#define WBYTES (WBITS / 8)
#define KSEEN (WBITS + 2)
#define GOLMAX 20
#define PB(i) B((i) + OFF)
#define PLO (1 + OFF)
#define PHI (n + OFF)
#define RSUM (n + 1 + 2 * OFF)
#define OUTP(x) ((x) - OFF)
#define PSH(o) ((o) + OFF)
#define PIX(x) ((x) + OFF)
#define UNSH(m) ((m) >> OFF)
#define TABMASK(m, p) (m = 0, memcpy((m).w, p, 16))
#define S0PUSH(m) if (!(m & FX)) S0.push_back(m)
#define WV_DECL(T) WordVecs wd
#define WV_ASSIGN(n_, v) wd.assign(n_, v)
#define WV_RESIZE(n_, v) wd.resize(n_, v)
#define WV_PUT(i, s) wd.put(i, s)
#define WV_GET(X, i) X.wd.get(i)
#define WV_PP(X) X wd.ptr()
#define FL_PUT(L, i, z) L.wd.put(i, z)
#define WV_SPLIT(l, h, s) const u128 l = s
#define WV_DISJ(C, j, l, h) C.wd.disj(j, l)
#define SOLPRINT(fo, X) solPrint(fo, X)
#define W_ONLY(...) __VA_ARGS__

typedef uint64_t u64;
typedef uint32_t u32;
struct WSet {
  u64 w[NW];
  WSet() = default;
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>
  constexpr WSet(T v) : w{} { w[0] = (u64)v; if (v < (T)0) for (int j = 1; j < NW; j++) w[j] = ~0ULL; }     // as an integer conversion (sign extended)
  explicit operator bool() const { u64 a = 0; for (int j = 0; j < NW; j++) a |= w[j]; return a != 0; }
  template <class T, class = typename std::enable_if<std::is_integral<T>::value && !std::is_same<T, bool>::value>::type>
  explicit operator T() const { return (T)w[0]; }                                                            // the low bits, as an integer cast
  WSet& operator&=(const WSet& b) { for (int j = 0; j < NW; j++) w[j] &= b.w[j]; return *this; }
  WSet& operator|=(const WSet& b) { for (int j = 0; j < NW; j++) w[j] |= b.w[j]; return *this; }
  WSet& operator^=(const WSet& b) { for (int j = 0; j < NW; j++) w[j] ^= b.w[j]; return *this; }
};
static inline WSet operator&(const WSet& a, const WSet& b) { WSet r; for (int j = 0; j < NW; j++) r.w[j] = a.w[j] & b.w[j]; return r; }
static inline WSet operator|(const WSet& a, const WSet& b) { WSet r; for (int j = 0; j < NW; j++) r.w[j] = a.w[j] | b.w[j]; return r; }
static inline WSet operator^(const WSet& a, const WSet& b) { WSet r; for (int j = 0; j < NW; j++) r.w[j] = a.w[j] ^ b.w[j]; return r; }
static inline WSet operator~(const WSet& a) { WSet r; for (int j = 0; j < NW; j++) r.w[j] = ~a.w[j]; return r; }
static inline bool operator==(const WSet& a, const WSet& b) { u64 d = 0; for (int j = 0; j < NW; j++) d |= a.w[j] ^ b.w[j]; return d == 0; }
static inline bool operator!=(const WSet& a, const WSet& b) { return !(a == b); }
static inline bool operator<(const WSet& a, const WSet& b) { for (int j = NW - 1; j > 0; j--) if (a.w[j] != b.w[j]) return a.w[j] < b.w[j]; return a.w[0] < b.w[0]; }   // as unsigned integers
static inline bool operator>(const WSet& a, const WSet& b) { return b < a; }
static inline bool operator<=(const WSet& a, const WSet& b) { return !(b < a); }
static inline bool operator>=(const WSet& a, const WSet& b) { return !(a < b); }
// shifts by any count >= 0; a count >= WBITS gives the empty set (points shifted out are dropped, as in the stock type)
static inline WSet operator<<(const WSet& a, int s) {
  WSet r; const int ws = s >> 6, bs = s & 63;
  for (int j = NW - 1; j >= 0; j--) { u64 v = 0; const int i = j - ws; if (i >= 0) { v = a.w[i] << bs; if (bs && i >= 1) v |= a.w[i - 1] >> (64 - bs); } r.w[j] = v; }
  return r;
}
static inline WSet operator>>(const WSet& a, int s) {
  WSet r; const int ws = s >> 6, bs = s & 63;
  for (int j = 0; j < NW; j++) { u64 v = 0; const int i = j + ws; if (i < NW) { v = a.w[i] >> bs; if (bs && i + 1 < NW) v |= a.w[i + 1] << (64 - bs); } r.w[j] = v; }
  return r;
}
static inline WSet operator-(const WSet& a, u64 b) { WSet r; u64 bo = b; for (int j = 0; j < NW; j++) { const u64 v = a.w[j]; r.w[j] = v - bo; bo = v < bo; } return r; }   // the solver only uses "x - 1"
typedef WSet u128;             // the name of the set type in the solver source, whatever its width
static const int OFF = getenv("OFFSET") ? atoi(getenv("OFFSET")) : 0;
static inline u128 B(int i) { u128 r = 0; if ((unsigned)i < (unsigned)WBITS) r.w[i >> 6] = 1ULL << (i & 63); return r; }   // single point; out of range -> empty
static u128 BTAB[WBITS]; static struct BTabInit { BTabInit() { for (int i = 0; i < WBITS; i++) BTAB[i] = B(i); } } bTabInit;
static inline u128 Bt(int i) { return BTAB[i]; }
static inline u128 LOW(int i) { u128 r; for (int j = 0; j < NW; j++) { const int k = i - 64 * j; r.w[j] = k <= 0 ? 0 : k >= 64 ? ~0ULL : (1ULL << k) - 1; } return r; }   // points < i
static inline int pc(const u128& x) { int c = 0; for (int j = 0; j < NW; j++) c += __builtin_popcountll(x.w[j]); return c; }
static inline int ctz128(const u128& x) { for (int j = 0; j < NW; j++) if (x.w[j]) return 64 * j + __builtin_ctzll(x.w[j]); return WBITS; }          // lowest point (WBITS if empty)
static inline int top128(const u128& x) { for (int j = NW - 1; j >= 0; j--) if (x.w[j]) return 64 * j + 63 - __builtin_clzll(x.w[j]); return -1; }   // highest point (-1 if empty)
static u128 FX = 0; static int movr = 0;                 // FIXED points, MOVR
static const bool sfNoComp = getenv("SFNOCOMP") != nullptr;   // test hook: no compressed SF search
// candidate lists as a structure of arrays, one array per word (the stock lists are lo[], hi[])
struct WordPtr { const u64* p[NW]; };
struct WordVecs {
  std::vector<u64> v[NW];
  void assign(size_t n, u64 x) { for (int j = 0; j < NW; j++) v[j].assign(n, x); }
  void resize(size_t n, u64 x = 0) { for (int j = 0; j < NW; j++) v[j].resize(n, x); }
  size_t size() const { return v[0].size(); }
  void put(size_t i, const u128& s) { for (int j = 0; j < NW; j++) v[j][i] = s.w[j]; }
  u128 get(size_t i) const { u128 r; for (int j = 0; j < NW; j++) r.w[j] = v[j][i]; return r; }
  bool disj(size_t i, const u128& s) const { u64 a = 0; for (int j = 0; j < NW; j++) a |= v[j][i] & s.w[j]; return a == 0; }
  WordPtr ptr() const { WordPtr r; for (int j = 0; j < NW; j++) r.p[j] = v[j].data(); return r; }
};
// which of the (at most 8) entries i, i+1, .. selected by lm avoid F: the stock code's two-word AVX-512 test for NW words
struct WFilt {
  u128 F;
#ifdef __AVX512F__
  __m512i v[NW];
  explicit WFilt(const u128& F_) : F(F_) { for (int j = 0; j < NW; j++) v[j] = _mm512_set1_epi64((long long)F.w[j]); }
  inline __mmask8 hit(const WordPtr& P, size_t i, __mmask8 lm) const {
    __m512i x = _mm512_and_si512(_mm512_maskz_loadu_epi64(lm, P.p[0] + i), v[0]);
    for (int j = 1; j < NW; j++) x = _mm512_or_si512(x, _mm512_and_si512(_mm512_maskz_loadu_epi64(lm, P.p[j] + i), v[j]));
    return _mm512_mask_testn_epi64_mask(lm, x, x);
  }
#else
  explicit WFilt(const u128& F_) : F(F_) {}
#endif
  inline bool hit1(const WordPtr& P, size_t i) const { u64 a = 0; for (int j = 0; j < NW; j++) a |= P.p[j][i] & F.w[j]; return a == 0; }
};
// SOL masks in point numbers: 32 hex digits as upstream when n <= 127, else 16 digits per word
static int solWords = 2;
static inline void solPrint(FILE* fo, const u128& X0) { const u128 X = X0 >> OFF; fputc(' ', fo); for (int j = solWords - 1; j >= 0; j--) fprintf(fo, "%016llx", (unsigned long long)X.w[j]); }
#endif
#endif
