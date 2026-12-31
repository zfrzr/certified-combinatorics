// anneal2.cpp -- partitions of [n] into k Sidon sets, without mirror symmetry (n < 64 W; the last LQ = 3 classes are found exactly).
// anneal.cpp with other rules for the annealing: every new best remainder is solved, and copies of one state are limited.
// List files hold one byte per mark, so for n > 256 only rulers up to length 255 can come from lists; the fixed rulers are text.
// Fixes short algebraic rulers from FIXEDDIR/alg16, alg17, .. (short_rulers.py), optionally freezes or seeds from
// binary ruler lists K:rulers.bin, anneals the remaining middle classes with AVX-512 chain(),
// solves the last 3 classes exactly via leaf.h, independently verifies the partition, and prints k lines.
//
// Usage: anneal2 n k seconds seed threads FIXEDDIR [K:rulers.bin ..]
// Environment options (all optional; smart defaults chosen from n, k):
//   FIX=19:3,18:5 (or 19+19+18 or none)   FKMAX=a:b   FTOP=500:3500   FCMAX=auto   FPOOL=2048   GENSEC=5
//   LMIX=a:b (frozen listed counts; default 0 -> lists seed annealer)  LKMAX=a:b  LMAX=1500000  LBRANCH=4
//   TOT=1e9  CUT=-6.5  LSEC=5  MAXS=50  (used when f + sum(LMIX) == k - 3, pure list mode)
//   G=1.25  T0=0.6  SB=0  MAXD=5  RT=0.7  RE=0.2  SMIN=-3.0  FLOOR=-6.5  SHARE=0.45  LEAFLIM=10000000
//   PPOP=8  PREP=1500  PEPOCHS=15  PRSTEPS=60  PROBE_FRAC=0.25
//   DPOP=24 DREP=25000 DEPOCHS=36  DRSTEPS=90  TOP_DEEP=20

#ifndef W
#define W 7
#endif
#include "leaf.h"
static const int MW = W; // words of a mask of points (point x is bit x - 1)

static const int U42[42] = {
    100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,
    29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0
};

// ---------------- Global configuration & telemetry ----------------
static double g_T0 = 0.6, g_SB = 0.0, g_RT = 0.7, g_RE = 0.2;
static double g_SMIN = -3.0, g_FLOOR = -6.5, g_SHARE = 0.45, g_LEAFLIM = 1e7;
static double g_TOT = 1e9, g_CUT = -6.5, g_LSEC = 5.0, g_GENSEC = 5.0, g_PROBE_FRAC = 0.25;
static int g_MAXD = 5, g_FPOOL = 2048, g_LMAX = 1500000, g_LBRANCH = 4, g_MAXS = 50;
static int g_PPOP = 8, g_PREP = 1500, g_PEPOCHS = 15, g_PRSTEPS = 60;
static int g_DPOP = 24, g_DREP = 25000, g_DEPOCHS = 36, g_DRSTEPS = 90, g_TOP_DEEP = 20;

static atomic<long long> g_choices(0), g_leaves_solved(0);
static atomic<long long> g_cnt_m6(0), g_cnt_m4(0), g_cnt_m2(0);
static atomic<double> g_best_score(-1e9), g_next_rep(60.0);
static unordered_set<u> g_seen_solved, g_seen_warm;

static vector<double> g_wm; // w[x] - mean for x in 1..n

static double ev_num(const char* name, double defv) {
    const char* s = getenv(name);
    return (s && *s) ? atof(s) : defv;
}

static vector<double> ev_colon_nums(const char* name) {
    vector<double> out;
    const char* s = getenv(name);
    if (!s || !*s) return out;
    stringstream ss(s);
    string tok;
    while (getline(ss, tok, ':')) {
        if (!tok.empty()) out.push_back(stod(tok));
    }
    return out;
}

// ---------------- Bitset helpers & independent verifier ----------------
static inline bool b_less(const B& x, const B& y) {
    for (int i = 0; i < W; i++) {
        if (x.a[i] != y.a[i]) return x.a[i] < y.a[i];
    }
    return false;
}

static inline void b_add_all(B& dst, const B& src) {
    for (int i = 0; i < W; i++) dst.a[i] |= src.a[i];
}

static inline void b_sub_all(B& dst, const B& src) {
    for (int i = 0; i < W; i++) dst.a[i] &= ~src.a[i];
}

static inline u b_hash(const B& x) {
    u h = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < W; i++) {
        u z = x.a[i] + 0x9E3779B97F4A7C15ULL;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        h ^= z ^ (z >> 31);
        h *= 0x9E3779B97F4A7C15ULL;
    }
    return h ^ (h >> 29);
}

static inline u b_hash2(const B& x) {
    u h = 0x517CC1B727220A95ULL;
    for (int i = W - 1; i >= 0; i--) {
        u z = x.a[i] + 0x2545F4914F6CDD1DULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        h ^= z ^ (z >> 31);
        h *= 0xBF58476D1CE4E5B9ULL;
    }
    return h ^ (h >> 32);
}

static inline array<u, MW> to_mask5(const B& x) {
    array<u, MW> m = {0, 0, 0, 0, 0};
    for (int i = 0; i < MW; i++) {
        u lo = (i < W) ? (x.a[i] >> 1) : 0ULL;
        u hi = (i + 1 < W) ? (x.a[i + 1] << 63) : 0ULL;
        m[i] = lo | hi;
    }
    return m;
}

static inline B from_mask5(const array<u, MW>& m) {
    B b;
    b.a[0] = m[0] << 1;
    for (int i = 1; i < W; i++) b.a[i] = (m[i] << 1) | (m[i - 1] >> 63);
    return b;
}

static inline bool mask5_disj(const array<u, MW>& a, const array<u, MW>& b) {
    u z = 0; for (int i = 0; i < MW; i++) z |= a[i] & b[i]; return z == 0ULL;
}

static inline array<u, MW> mask5_union(const array<u, MW>& a, const array<u, MW>& b) {
    array<u, MW> r; for (int i = 0; i < MW; i++) r[i] = a[i] | b[i]; return r;
}

static bool is_valid_ruler(const vector<int>& r, int max_n) {
    if (r.empty() || r[0] != 0 || r.back() >= max_n) return false;
    vector<uint8_t> dseen(max_n, 0);
    for (size_t i = 0; i < r.size(); i++) {
        if (i > 0 && r[i] <= r[i - 1]) return false;
        for (size_t j = 0; j < i; j++) {
            int d = r[i] - r[j];
            if (d <= 0 || d >= max_n || dseen[d]) return false;
            dseen[d] = 1;
        }
    }
    return true;
}

// Completely independent partition & Sidon verifier (uses no leaf.h solver logic).
static bool verify_split(const vector<B>& cl, int N, int K, vector<vector<int>>& out_pts) {
    if ((int)cl.size() != K) return false;
    out_pts.assign(K, {});
    vector<int> cov(N + 1, 0);
    vector<int> dmark(N + 1, 0);
    int stamp = 0;
    for (int ci = 0; ci < K; ci++) {
        auto& v = out_pts[ci];
        for (int wi = 0; wi < W; wi++) {
            for (u mask = cl[ci].a[wi]; mask; mask &= mask - 1) {
                int x = wi * 64 + __builtin_ctzll(mask);
                if (x < 1 || x > N) return false;
                if (cov[x] != 0) return false;
                cov[x] = 1;
                v.push_back(x);
            }
        }
        sort(v.begin(), v.end());
        stamp++;
        for (size_t i = 0; i < v.size(); i++) {
            for (size_t j = i + 1; j < v.size(); j++) {
                int d = v[j] - v[i];
                if (d <= 0 || d >= N || dmark[d] == stamp) return false;
                dmark[d] = stamp;
            }
        }
    }
    for (int x = 1; x <= N; x++) {
        if (cov[x] != 1) return false;
    }
    return true;
}

static inline void update_best(double sc) {
    double cur = g_best_score.load(memory_order_relaxed);
    while (sc > cur && !g_best_score.compare_exchange_weak(cur, sc, memory_order_relaxed)) {}
}

static inline void record_warm(const B& R, double sc) {
    update_best(sc);
    if (sc <= -6.0) return;
    const u h = b_hash(R);
    bool fresh = false;
    #pragma omp critical(seen_w_lock)
    {
        if (g_seen_warm.size() < 2000000ULL) fresh = g_seen_warm.insert(h).second;
    }
    if (fresh) {
        g_cnt_m6.fetch_add(1, memory_order_relaxed);
        if (sc > -4.0) g_cnt_m4.fetch_add(1, memory_order_relaxed);
        if (sc > -2.0) g_cnt_m2.fetch_add(1, memory_order_relaxed);
    }
}

static void maybe_report(bool force = false) {
    double dt = now() - t0;
    if (!force && dt < g_next_rep.load(memory_order_relaxed)) return;
    #pragma omp critical(rep_lock)
    {
        dt = now() - t0;
        double nr = g_next_rep.load(memory_order_relaxed);
        if (force || dt >= nr) {
            if (!force) {
                while (nr <= dt) nr += 60.0;
                g_next_rep.store(nr, memory_order_relaxed);
            }
            fprintf(stderr,
                    "t=%.0fs choices=%lld leaves_solved=%lld best=%.2f above(-6,-4,-2)=%lld,%lld,%lld\n",
                    dt, g_choices.load(memory_order_relaxed),
                    g_leaves_solved.load(memory_order_relaxed),
                    g_best_score.load(memory_order_relaxed),
                    g_cnt_m6.load(memory_order_relaxed),
                    g_cnt_m4.load(memory_order_relaxed),
                    g_cnt_m2.load(memory_order_relaxed));
            fflush(stderr);
        }
    }
}

static void try_publish(const vector<B>& cl) {
    vector<vector<int>> pts_out;
    if (!verify_split(cl, n, k, pts_out)) {
        #pragma omp critical(io_lock)
        {
            fprintf(stderr, "INTERNAL ERROR: verify_split rejected candidate!\n");
            fflush(stderr);
        }
        return;
    }
    #pragma omp critical(io_lock)
    {
        if (!done.exchange(true)) {
            fprintf(stderr,
                    "FOUND n=%d k=%d t=%.2fs choices=%lld leaves_solved=%lld best=%.2f above(-6,-4,-2)=%lld,%lld,%lld\n",
                    n, k, now() - t0, g_choices.load(), g_leaves_solved.load(),
                    g_best_score.load(), g_cnt_m6.load(), g_cnt_m4.load(), g_cnt_m2.load());
            fflush(stderr);
            for (int i = 0; i < k; i++) {
                for (size_t j = 0; j < pts_out[i].size(); j++) {
                    if (j) putchar(' ');
                    printf("%d", pts_out[i][j]);
                }
                putchar('\n');
            }
            fflush(stdout);
        }
    }
}

// ---------------- 5-word (320-bit) AVX-512 disjointness filter ----------------
struct Ls5 {
    vector<u> w[MW];
    vector<int> id;
    size_t sz = 0;
    size_t cap = 0;
    void grow(size_t need_sz) {
        size_t nc = max(need_sz + 16, cap + cap / 2 + 64);
        for (int j = 0; j < MW; j++) w[j].resize(nc, 0ULL);
        id.resize(nc, 0);
        cap = nc;
    }
    void clear() { sz = 0; }
    array<u, MW> mask(size_t i) const { array<u, MW> r; for (int j = 0; j < MW; j++) r[j] = w[j][i]; return r; }
    void push(const array<u, MW>& m, int idx) {
        if (sz + 16 > cap) grow(sz + 16);
        for (int j = 0; j < MW; j++) w[j][sz] = m[j];
        id[sz++] = idx;
    }
};

static size_t filt_disj(const Ls5& s, size_t from, const array<u, MW>& q, Ls5& o) {
    if (from >= s.sz) { o.sz = 0; return 0; }
    size_t m = 0;
    __m512i Q[MW], x[MW];
    for (int i = 0; i < MW; i++) Q[i] = _mm512_set1_epi64((long long)q[i]);
    for (size_t j = from; j < s.sz; j += 8) {
        __m512i acc = _mm512_setzero_si512();
        for (int i = 0; i < MW; i++) { x[i] = _mm512_loadu_si512(&s.w[i][j]); acc = _mm512_ternarylogic_epi64(acc, x[i], Q[i], 0xF8); }
        __mmask8 g = _mm512_testn_epi64_mask(acc, acc);
        if (s.sz - j < 8) g &= (__mmask8)((1u << (s.sz - j)) - 1u);
        if (!g) continue;
        if (m + 16 > o.cap) o.grow(m + 16);
        for (int i = 0; i < MW; i++) _mm512_storeu_si512(&o.w[i][m], _mm512_maskz_compress_epi64(g, x[i]));
        _mm256_storeu_si256((__m256i*)&o.id[m],
            _mm256_maskz_compress_epi32(g, _mm256_loadu_si256((const __m256i*)&s.id[j])));
        m += (size_t)__builtin_popcount((unsigned)g);
    }
    o.sz = m;
    return m;
}

static inline size_t lower_grp(const Ls5& s, const vector<uint8_t>& grp_of, uint8_t target) {
    size_t lo = 0, hi = s.sz;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (grp_of[s.id[mid]] < target) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

// ---------------- AVX-512 single-class annealer (SYM = 0, n <= 320) ----------------
struct Sh512 {
    __m512i lo[8], hi[8], rlo[8], rhi[8];
    __mmask8 ml[8], mh[8], rml[8], rmh[8];
    Sh512() {
        for (int w = 0; w < 8; w++) {
            alignas(64) int64_t a[8], b[8], c[8], d[8];
            ml[w] = mh[w] = rml[w] = rmh[w] = 0;
            for (int i = 0; i < 8; i++) {
                a[i] = (i - w) & 7;
                b[i] = (i - w - 1) & 7;
                c[i] = (i + w) & 7;
                d[i] = (i + w + 1) & 7;
                if (i >= w) ml[w] |= (__mmask8)(1u << i);
                if (i > w) mh[w] |= (__mmask8)(1u << i);
                if (i + w < 8) rml[w] |= (__mmask8)(1u << i);
                if (i + w + 1 < 8) rmh[w] |= (__mmask8)(1u << i);
            }
            lo[w] = _mm512_load_si512(a);
            hi[w] = _mm512_load_si512(b);
            rlo[w] = _mm512_load_si512(c);
            rhi[w] = _mm512_load_si512(d);
        }
    }
};
static const Sh512 SH512;
typedef __m512i Z512;

static inline Z512 zshl(Z512 x, int s) {
    const int w = s >> 6;
    return _mm512_shldv_epi64(
        _mm512_maskz_permutexvar_epi64(SH512.ml[w], SH512.lo[w], x),
        _mm512_maskz_permutexvar_epi64(SH512.mh[w], SH512.hi[w], x),
        _mm512_set1_epi64(s & 63));
}

static inline Z512 zshr(Z512 x, int s) {
    const int w = s >> 6;
    return _mm512_shrdv_epi64(
        _mm512_maskz_permutexvar_epi64(SH512.rml[w], SH512.rlo[w], x),
        _mm512_maskz_permutexvar_epi64(SH512.rmh[w], SH512.rhi[w], x),
        _mm512_set1_epi64(s & 63));
}

static inline Z512 z_or(Z512 a, Z512 b) { return _mm512_or_si512(a, b); }

static const int MR = 64 * W;

template<class F>
static void chain_search(const B& R, int q, int steps, Rng& g, F emit_cb) {
    int p[MR];
    const int r = pts(R, p);
    if (r == 0) return;
    const int rv = (r + 15) >> 4, st = rv << 4;
    const int nw = (n >> 6) + 1, hw = (((n >> 1) + 1) >> 6) + 1;
    const float q1 = (float)max(1, q - 1);
    const float g4 = (float)(G / ((double)q1 * q1 * q1));
    const float g3 = (float)(G / ((double)q1 * q1));

    static thread_local vector<float> Mb;
    if (Mb.size() < (size_t)MR * MR + 16) Mb.resize((size_t)MR * MR + 16);
    float* M = (float*)(((uintptr_t)Mb.data() + 63ULL) & ~63ULL);
    static thread_local uint16_t P[4 * MR], C[2 * MR];
    static thread_local unsigned char H_[8 * MR];
    unsigned char* H = H_ + 3 * MR;
    static thread_local bool hi = false;
    if (!hi) { memset(H_, 0, sizeof H_); hi = true; }

    memset(P, 0, sizeof(uint16_t) * (2 * n + 2));
    memset(C, 0, sizeof(uint16_t) * (n + 1));
    alignas(64) float v[MR + 16];
    memset(v, 0, sizeof(float) * st);
    memset(M, 0, sizeof(float) * (size_t)r * st);

    for (int i = 0; i < r; i++) H[p[i]] = 1;
    for (int i = 0; i < r; i++) {
        const int x = p[i];
        for (int j = 0; j < i; j++) {
            const int y = p[j];
            P[x + y]++;
            C[x - y]++;
        }
    }
    for (int i = 0; i < r; i++) {
        const int x = p[i];
        float* mi = M + (size_t)i * st;
        float vi = 0.0f;
        for (int j = 0; j < i; j++) {
            const int y = p[j];
            const int e = H[2 * x - y] + H[2 * y - x];
            const int m3 = e + (((x + y) & 1) ? 0 : H[(x + y) >> 1]);
            const int m4 = (int)P[x + y] + (int)C[x - y] - 2 - e;
            const float t = g4 * m4 + g3 * m3;
            const float h = g4 * m4 * (1.0f / 3.0f) + g3 * m3 * 0.5f;
            mi[j] = M[(size_t)j * st + i] = t;
            vi += h;
            v[j] += h;
        }
        v[i] += vi;
    }
    const float v0 = (float)(g_SB - log((double)q1));
    for (int i = 0; i < r; i++) v[i] += v0;
    for (int i = 0; i < r; i++) H[p[i]] = 0;

    int pc[W];
    alignas(64) u ra[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    for (int wi = 0; wi < W; wi++) {
        ra[wi] = R.a[wi];
        pc[wi] = __builtin_popcountll(R.a[wi]);
    }
    const Z512 z0 = _mm512_setzero_si512();
    const Z512 zr = _mm512_load_si512(ra);
    const __m512i iota16 = _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15);
    const __m512 c_one = _mm512_set1_ps(1.0f), c_ln2 = _mm512_set1_ps(0.69314718f), c_zero = _mm512_setzero_ps();
    const __m512 c_u0 = _mm512_set1_ps(0x1p-23f), c_u1 = _mm512_set1_ps(0x1p-24f);
    const __m512 p3 = _mm512_set1_ps(-0.0587527f), p2 = _mm512_set1_ps(0.2256685f);
    const __m512 p1 = _mm512_set1_ps(-0.4712839f), p0 = _mm512_set1_ps(0.9974442f);

    alignas(64) uint32_t rs_init[16];
    for (int i = 0; i < 16; i++) {
        uint32_t xv = (uint32_t)(g.next() >> 32);
        rs_init[i] = xv ? xv : (uint32_t)(0x9E3779B9u + i);
    }
    __m512i rstate = _mm512_load_si512(rs_init);

    auto neg_log = [&](__m512 x) -> __m512 {
        const __m512 e = _mm512_getexp_ps(x);
        const __m512 t = _mm512_sub_ps(_mm512_getmant_ps(x, _MM_MANT_NORM_1_2, _MM_MANT_SIGN_zero), c_one);
        __m512 poly = _mm512_fmadd_ps(p3, t, p2);
        poly = _mm512_fmadd_ps(poly, t, p1);
        poly = _mm512_fmadd_ps(poly, t, p0);
        return _mm512_sub_ps(c_zero, _mm512_fmadd_ps(e, c_ln2, _mm512_mul_ps(poly, t)));
    };
    auto zset = [](Z512 z, int bit) -> Z512 {
        return _mm512_mask_or_epi64(z, (__mmask8)(1u << (bit >> 6)), z, _mm512_set1_epi64(1LL << (bit & 63)));
    };
    auto zclr = [](Z512 z, int bit) -> Z512 {
        return _mm512_mask_and_epi64(z, (__mmask8)(1u << (bit >> 6)), z, _mm512_set1_epi64(~(1LL << (bit & 63))));
    };
    auto prep_l = [&](Z512 src, Z512* dst, int cnt) {
        dst[0] = src;
        for (int w = 1; w <= cnt; w++)
            dst[w] = (w < 8) ? _mm512_maskz_permutexvar_epi64(SH512.ml[w], SH512.lo[w], src) : z0;
    };
    auto prep_r = [&](Z512 src, Z512* dst, int cnt) {
        dst[8] = z0;
        for (int w = 8 - cnt; w < 8; w++)
            dst[w] = _mm512_maskz_permutexvar_epi64(SH512.rml[w], SH512.rlo[w], src);
    };

    struct alignas(64) CSt { Z512 D, Dr, Sm, Sr, Sev, Sod; int s; uint16_t e[48]; };
    CSt S0, S1;
    S0.D = S0.Dr = S0.Sm = S0.Sr = S0.Sev = S0.Sod = z0;
    S0.s = 0;
    alignas(64) float W0[MR + 16], W1[MR + 16];
    CSt* curS = &S0;
    CSt* tryS = &S1;
    float* curW = W0;
    float* tryW = W1;

    auto del_pt = [&](CSt& a, int j) -> int {
        const int i = a.e[j];
        a.e[j] = a.e[--a.s];
        const int x = p[i];
        a.Sm = zclr(a.Sm, x);
        a.Sr = zclr(a.Sr, 511 - x);
        if (x & 1) a.Sod = zclr(a.Sod, x >> 1);
        else a.Sev = zclr(a.Sev, x >> 1);
        const Z512 rd = z_or(zshr(a.Sm, x), zshr(a.Sr, 511 - x));
        const Z512 rr = z_or(zshl(a.Sr, x), zshl(a.Sm, 511 - x));
        a.D = _mm512_andnot_si512(rd, a.D);
        a.Dr = _mm512_andnot_si512(rr, a.Dr);
        return i;
    };
    auto add_row = [&](float* w, int i) {
        const float* m = M + (size_t)i * st;
        for (int j = 0; j < st; j += 16)
            _mm512_store_ps(w + j, _mm512_add_ps(_mm512_load_ps(w + j), _mm512_load_ps(m + j)));
    };
    auto sub_row = [&](float* w, int i) {
        const float* m = M + (size_t)i * st;
        for (int j = 0; j < st; j += 16)
            _mm512_store_ps(w + j, _mm512_sub_ps(_mm512_load_ps(w + j), _mm512_load_ps(m + j)));
    };

    auto fill_set = [&](CSt& a, float* w, float& val, float T) {
        Z512 b = a.Sm;
        if (a.s) {
            Z512 Dl[9], Drl[9], El[6], Ol[6];
            prep_l(a.D, Dl, nw);
            prep_r(a.Dr, Drl, nw);
            prep_l(a.Sev, El, hw);
            prep_l(a.Sod, Ol, hw);
            Z512 b1 = z0, b2 = z0, b3 = z0;
            for (int j = 0; j < a.s; j++) {
                const int x = p[a.e[j]], xw = x >> 6, xb = x & 63;
                b1 = z_or(b1, _mm512_shldv_epi64(Dl[xw], Dl[xw + 1], _mm512_set1_epi64(xb)));
                b2 = z_or(b2, _mm512_shrdv_epi64(Drl[7 - xw], Drl[8 - xw], _mm512_set1_epi64(63 - xb)));
                if (x & 1) {
                    const int hk = (x >> 1) + 1;
                    b3 = z_or(b3, _mm512_shldv_epi64(Ol[hk >> 6], Ol[(hk >> 6) + 1], _mm512_set1_epi64(hk & 63)));
                } else {
                    const int hk = x >> 1;
                    b3 = z_or(b3, _mm512_shldv_epi64(El[hk >> 6], El[(hk >> 6) + 1], _mm512_set1_epi64(hk & 63)));
                }
            }
            b = z_or(b, z_or(z_or(b1, b2), b3));
        }
        const __m512 Tv = _mm512_set1_ps(T);
        for (;;) {
            const Z512 cv = _mm512_andnot_si512(b, zr);
            if (!_mm512_test_epi64_mask(cv, cv)) return;
            alignas(64) u ca[8];
            _mm512_store_si512(ca, cv);
            u cm64[8] = {0, 0, 0, 0, 0, 0, 0, 0};
            int bp = 0;
            for (int wi = 0; wi < W; wi++) {
                const int cnt = pc[wi];
                if (!cnt) continue;
                const u ex = _pext_u64(ca[wi], R.a[wi]);
                const int cw = bp >> 6, cb = bp & 63;
                cm64[cw] |= ex << cb;
                if (cb + cnt > 64) cm64[cw + 1] |= ex >> (64 - cb);
                bp += cnt;
            }
            __m512 best_v = _mm512_set1_ps(-1e30f);
            __m512i best_i = _mm512_set1_epi32(-1);
            for (int blk = 0; blk < rv; blk++) {
                const __mmask16 mk = (__mmask16)((cm64[blk >> 2] >> ((blk & 3) << 4)) & 0xFFFFu);
                if (!mk) continue;
                rstate = _mm512_xor_si512(rstate, _mm512_slli_epi32(rstate, 13));
                rstate = _mm512_xor_si512(rstate, _mm512_srli_epi32(rstate, 17));
                rstate = _mm512_xor_si512(rstate, _mm512_slli_epi32(rstate, 5));
                const __m512 uf = _mm512_fmadd_ps(_mm512_cvtepu32_ps(_mm512_srli_epi32(rstate, 9)), c_u0, c_u1);
                const __m512 y = _mm512_fmadd_ps(Tv, neg_log(neg_log(uf)), _mm512_load_ps(w + (blk << 4)));
                const __mmask16 gt = _mm512_mask_cmp_ps_mask(mk, y, best_v, _CMP_GT_OQ);
                best_v = _mm512_mask_mov_ps(best_v, gt, y);
                best_i = _mm512_mask_mov_epi32(best_i, gt, _mm512_add_epi32(iota16, _mm512_set1_epi32(blk << 4)));
            }
            const float mx = _mm512_reduce_max_ps(best_v);
            const __mmask16 eq = _mm512_cmp_ps_mask(best_v, _mm512_set1_ps(mx), _CMP_EQ_OQ);
            alignas(64) int bi_arr[16];
            _mm512_store_si512(bi_arr, best_i);
            const int bi = bi_arr[__builtin_ctz((unsigned)eq)];
            if (bi < 0 || bi >= r || a.s >= 48) return;

            val += w[bi];
            sub_row(w, bi);
            const int x = p[bi];
            const Z512 nd = z_or(zshr(a.Sm, x), zshr(a.Sr, 511 - x));
            const Z512 nr = z_or(zshl(a.Sr, x), zshl(a.Sm, 511 - x));
            const Z512 mid = (x & 1) ? zshl(a.Sod, (x >> 1) + 1) : zshl(a.Sev, x >> 1);
            a.D = z_or(a.D, nd);
            a.Dr = z_or(a.Dr, nr);
            a.Sm = zset(a.Sm, x);
            a.Sr = zset(a.Sr, 511 - x);
            if (x & 1) a.Sod = zset(a.Sod, x >> 1);
            else a.Sev = zset(a.Sev, x >> 1);
            b = z_or(zset(b, x), mid);
            if (a.s) {
                Z512 ndl[9], nrl[9];
                prep_l(nd, ndl, nw);
                prep_r(nr, nrl, nw);
                Z512 b1 = z0, b2 = z0;
                for (int j = 0; j < a.s; j++) {
                    const int y = p[a.e[j]], yw = y >> 6, yb = y & 63;
                    b1 = z_or(b1, _mm512_shldv_epi64(ndl[yw], ndl[yw + 1], _mm512_set1_epi64(yb)));
                    b2 = z_or(b2, _mm512_shrdv_epi64(nrl[7 - yw], nrl[8 - yw], _mm512_set1_epi64(63 - yb)));
                }
                b = z_or(b, z_or(b1, b2));
            }
            a.e[a.s++] = (uint16_t)bi;
            b = z_or(b, z_or(zshl(a.D, x), zshr(a.Dr, 511 - x)));
        }
    };

    float cur = 0.0f;
    auto emit_now = [&]() {
        emit_cb([&]() {
            B res;
            for (int i = 0; i < curS->s; i++) res.s(p[curS->e[i]]);
            return res;
        }, cur);
    };
    memcpy(curW, v, sizeof(float) * st);
    fill_set(*curS, curW, cur, (float)g_T0);
    emit_now();
    for (int it = 0; it < steps; it++) {
        const float T = (float)(g_T0 * (2.0 - 1.7 * (double)it / max(1, steps)));
        *tryS = *curS;
        float cv = cur;
        memcpy(tryW, curW, sizeof(float) * st);
        const int ndrop = 1 + g.in(g_MAXD);
        for (int i = 0; i < ndrop && tryS->s; i++) {
            const int x = del_pt(*tryS, g.in(tryS->s));
            add_row(tryW, x);
            cv -= tryW[x];
        }
        fill_set(*tryS, tryW, cv, T);
        if (cv >= cur || (T > 0.0f && g.f() < exp((double)(cv - cur) / (double)T))) {
            swap(curS, tryS);
            swap(curW, tryW);
            cur = cv;
            emit_now();
        }
    }
}

static B best_chain(const B& R, int q, int steps, Rng& g, const B* ban) {
    float bv = -1e30f, bv_any = -1e30f;
    B bm, bm_any;
    bool have = false, have_any = false;
    chain_search(R, q, steps, g, [&](auto get, float v) {
        if (!have_any || v > bv_any || !have || v > bv) {
            B cand = get();
            if (!have_any || v > bv_any) { bv_any = v; bm_any = cand; have_any = true; }
            if (!ban || !(cand == *ban)) {
                if (!have || v > bv) { bv = v; bm = cand; have = true; }
            }
        }
    });
    return have ? bm : bm_any;
}

// ---------------- Fixed ruler loading & prefix-capped generator ----------------
struct FixedChoice {
    double fcost = 0.0;
    double r0_sc = -1e9;
    B R0;
    array<u, MW> occ = {0, 0, 0, 0, 0};
    vector<B> cl;
};

struct WalkSt {
    B R;
    double sc = -1e9;
    vector<B> cl;
};

struct WorkItem {
    double fcost = 0.0;
    double r0_sc = -1e9;
    double probe_best = -1e9;
    B R0;
    array<u, MW> occ = {0, 0, 0, 0, 0};
    vector<B> fixed_cl;
    vector<WalkSt> saved_pop;
    bool probed = false;
    bool counted = false;
};

static vector<pair<int, int>> parse_fix_spec(const string& dir, int max_f) {
    vector<pair<int, int>> spec;
    const char* env = getenv("FIX");
    if (env) {
        string s(env);
        if (s.empty() || s == "none" || s == "0") return spec;
        map<int, int> cnt;
        if (s.find(':') != string::npos) {
            stringstream ss(s);
            string tok;
            while (getline(ss, tok, ',')) {
                int K = 0, m = 0;
                if (sscanf(tok.c_str(), "%d:%d", &K, &m) == 2 && K > 0 && m > 0) cnt[K] += m;
            }
        } else {
            for (char& ch : s) if (ch == '+' || ch == ',') ch = ' ';
            stringstream ss(s);
            int K = 0;
            while (ss >> K) if (K > 0) cnt[K]++;
        }
        for (auto it = cnt.rbegin(); it != cnt.rend(); ++it) spec.push_back(*it);
        return spec;
    }

    // Automatic defaults for target boards
    auto count_fitting = [&](int K) -> int {
        ifstream in(dir + "/alg" + to_string(K));
        if (!in) return 0;
        string line;
        int ok = 0;
        while (getline(in, line)) {
            stringstream ss(line);
            vector<int> r;
            int x;
            while (ss >> x) r.push_back(x);
            if ((int)r.size() == K && r[0] == 0 && r.back() < n) ok++;
        }
        return ok;
    };

    if (n >= 275 && k == 17 && max_f >= 8 && count_fitting(19) >= 10 && count_fitting(18) >= 80) {
        return {{19, 3}, {18, 5}};
    }
    if (n >= 240 && n < 275 && k == 16 && max_f >= 7 && count_fitting(18) >= 20 && count_fitting(17) >= 100) {
        return {{18, 2}, {17, 5}};
    }
    if (n >= 218 && n < 240 && k == 15 && max_f >= 6 && count_fitting(17) >= 50 && count_fitting(16) >= 200) {
        return {{17, 2}, {16, 4}};
    }

    int target_f = min(max_f, max(0, k - 9));
    if (target_f == 0) return spec;
    vector<int> avail;
    for (int K : {19, 18, 17, 16}) {
        if (count_fitting(K) >= 12) avail.push_back(K);
    }
    if (avail.empty()) return spec;
    if (avail.size() == 1 || target_f <= 2) {
        spec.push_back({avail[0], target_f});
    } else {
        int m0 = min(3, max(1, target_f / 3));
        spec.push_back({avail[0], m0});
        spec.push_back({avail[1], target_f - m0});
    }
    return spec;
}

static bool load_fixed_pools(
    const string& dir,
    const vector<pair<int, int>>& fix_spec,
    const vector<double>& fkmax,
    const vector<double>& ftop,
    Ls5& FA,
    vector<B>& f_sets,
    vector<uint8_t>& f_grp,
    vector<float>& f_cost,
    vector<uint8_t>& f_ismir,
    vector<double>& grp_p25_cost)
{
    FA.clear();
    f_sets.clear();
    f_grp.clear();
    f_cost.clear();
    f_ismir.clear();
    grp_p25_cost.clear();

    for (size_t gi = 0; gi < fix_spec.size(); gi++) {
        const int K = fix_spec[gi].first;
        const string path = dir + "/alg" + to_string(K);
        ifstream in(path);
        if (!in) {
            fprintf(stderr, "Cannot open %s\n", path.c_str());
            return false;
        }
        vector<vector<int>> rulers;
        string line;
        while (getline(in, line)) {
            stringstream ss(line);
            vector<int> r;
            int x;
            while (ss >> x) r.push_back(x);
            if ((int)r.size() != K) continue;
            if (!is_valid_ruler(r, n)) continue;
            rulers.push_back(r);
            vector<int> rev(K);
            for (int j = 0; j < K; j++) rev[j] = r[K - 1] - r[K - 1 - j];
            if (rev != r) rulers.push_back(rev);
        }
        sort(rulers.begin(), rulers.end());
        rulers.erase(unique(rulers.begin(), rulers.end()), rulers.end());

        struct PE {
            float cost;
            B canon;
            uint8_t is_mir;
            B s;
            array<u, MW> m5;
        };
        vector<PE> pool;
        const double ccap = (gi < fkmax.size()) ? fkmax[gi] : 1e9;
        for (const auto& r : rulers) {
            const int max_t = n - r[K - 1];
            for (int t = 1; t <= max_t; t++) {
                B s;
                double c = 0.0;
                for (int j = 0; j < K; j++) {
                    int x = r[j] + t;
                    s.s(x);
                    c += g_wm[x];
                }
                if (c > ccap) continue;
                B q = mir(s);
                bool is_m = b_less(q, s);
                B can = is_m ? q : s;
                pool.push_back({(float)c, can, (uint8_t)(is_m ? 1 : 0), s, to_mask5(s)});
            }
        }
        // Sort by (cost, canonical pair, is_mir) so mirror pairs stay adjacent.
        sort(pool.begin(), pool.end(), [](const PE& a, const PE& b) {
            if (a.cost != b.cost) return a.cost < b.cost;
            if (!(a.canon == b.canon)) return b_less(a.canon, b.canon);
            return a.is_mir < b.is_mir;
        });
        // Deduplicate exact bitsets (redundant safety).
        pool.erase(unique(pool.begin(), pool.end(), [](const PE& a, const PE& b) {
            return a.s == b.s;
        }), pool.end());

        if ((int)pool.size() < fix_spec[gi].second) {
            fprintf(stderr, "Fixed pool K=%d has only %zu placements (need %d)\n",
                    K, pool.size(), fix_spec[gi].second);
            return false;
        }

        size_t cap_n = (gi < ftop.size()) ? (size_t)ftop[gi] : ((gi == 0 && fix_spec.size() > 1) ? 600ULL : 3500ULL);
        if (cap_n > 0 && pool.size() > cap_n) {
            // Do not split an adjacent mirror pair at the cutoff.
            if (cap_n < pool.size() && pool[cap_n - 1].canon == pool[cap_n].canon) cap_n++;
            pool.resize(cap_n);
        }

        grp_p25_cost.push_back((double)pool[min(pool.size() - 1, pool.size() / 4)].cost);
        for (const auto& e : pool) {
            int idx = (int)f_sets.size();
            f_sets.push_back(e.s);
            f_grp.push_back((uint8_t)gi);
            f_cost.push_back(e.cost);
            f_ismir.push_back(e.is_mir);
            FA.push(e.m5, idx);
        }
        fprintf(stderr, "Fixed pool K=%d (x%d): %zu placements, cost [%.1f .. %.1f]\n",
                K, fix_spec[gi].second, pool.size(), pool.front().cost, pool.back().cost);
    }
    return true;
}

static vector<FixedChoice> generate_fixed_choices(
    const vector<pair<int, int>>& fix_spec,
    const Ls5& FA,
    const vector<B>& f_sets,
    const vector<uint8_t>& f_grp,
    const vector<float>& f_cost,
    const vector<uint8_t>& f_ismir,
    const vector<double>& grp_p25_cost,
    double user_fcmax,
    bool has_user_fcmax)
{
    vector<FixedChoice> out;
    B full_board;
    for (int x = 1; x <= n; x++) full_board.s(x);

    int f = 0;
    vector<int> grp_at;
    for (size_t gi = 0; gi < fix_spec.size(); gi++) {
        for (int c = 0; c < fix_spec[gi].second; c++) {
            grp_at.push_back((int)gi);
            f++;
        }
    }
    if (f == 0) {
        FixedChoice fc;
        fc.fcost = 0.0;
        fc.R0 = full_board;
        fc.r0_sc = score(full_board, k);
        out.push_back(fc);
        return out;
    }

    const int ngrp = (int)fix_spec.size();
    vector<vector<int>> rem_grp(f, vector<int>(ngrp, 0));
    for (int d = 0; d < f; d++) {
        for (int j = d; j < f; j++) rem_grp[d][grp_at[j]]++;
    }

    double base_fcmax = user_fcmax;
    if (!has_user_fcmax) {
        base_fcmax = 120.0;
        for (size_t gi = 0; gi < fix_spec.size(); gi++) {
            base_fcmax += fix_spec[gi].second * grp_p25_cost[gi];
        }
    }

    struct PairHash {
        size_t operator()(const pair<u, u>& p) const noexcept {
            return (size_t)(p.first ^ (p.second * 0x9E3779B97F4A7C15ULL));
        }
    };
    unordered_set<pair<u, u>, PairHash> seen_r0;
    vector<Ls5> lvls(f + 1);
    vector<int> ch(f, 0);
    const double deadline = now() + g_GENSEC;

    auto run_pass = [&](double fcmax, const vector<int>& sub_cap, const vector<int>& node_cap) {
        function<void(const Ls5&, int, double, int&, int&)> dfs =
            [&](const Ls5& s, int d, double cur_c, int& emitted, int& visited) {
                if ((int)out.size() >= g_FPOOL || emitted >= sub_cap[d] || visited >= node_cap[d] || now() > deadline) return;
                visited++;
                int beg[8], end_i[8];
                const int g0 = grp_at[d];
                for (int g = g0; g < ngrp; g++) {
                    beg[g] = (int)lower_grp(s, f_grp, (uint8_t)g);
                    end_i[g] = (int)lower_grp(s, f_grp, (uint8_t)(g + 1));
                    if (end_i[g] - beg[g] < rem_grp[d][g]) return;
                }
                double other_lb = 0.0;
                for (int g = g0 + 1; g < ngrp; g++) {
                    int rm = rem_grp[d][g];
                    for (int t = 0; t < rm; t++) other_lb += f_cost[s.id[beg[g] + t]];
                }
                const int rem0 = rem_grp[d][g0];
                const int lim_i = end_i[g0] - rem0;
                for (int i = beg[g0]; i <= lim_i; i++) {
                    if ((int)out.size() >= g_FPOOL || emitted >= sub_cap[d] || visited >= node_cap[d] || now() > deadline) return;
                    const int id = s.id[i];
                    if (d == 0 && f_ismir[id]) continue; // Exact lossless global reflection break
                    double g0_lb = 0.0;
                    for (int t = 0; t < rem0; t++) g0_lb += f_cost[s.id[i + t]];
                    if (cur_c + other_lb + g0_lb > fcmax) break;

                    ch[d] = id;
                    const double nc = cur_c + f_cost[id];
                    if (d == f - 1) {
                        B R0 = full_board;
                        array<u, MW> occ = {0, 0, 0, 0, 0};
                        for (int j = 0; j < f; j++) {
                            b_sub_all(R0, f_sets[ch[j]]);
                            occ = mask5_union(occ, to_mask5(f_sets[ch[j]]));
                        }
                        pair<u, u> hkey = {b_hash(R0), b_hash2(R0)};
                        if (seen_r0.insert(hkey).second) {
                            FixedChoice fc;
                            fc.fcost = nc;
                            fc.R0 = R0;
                            fc.occ = occ;
                            fc.r0_sc = score(R0, k - f);
                            fc.cl.reserve(f);
                            for (int j = 0; j < f; j++) fc.cl.push_back(f_sets[ch[j]]);
                            out.push_back(move(fc));
                            emitted++;
                        }
                        continue;
                    }
                    const size_t next_from = (grp_at[d + 1] == g0) ? (size_t)(i + 1) : (size_t)beg[grp_at[d + 1]];
                    const array<u, MW> q = s.mask(i);
                    if (filt_disj(s, next_from, q, lvls[d + 1]) >= (size_t)(f - 1 - d)) {
                        int c_emit = 0, c_vis = 0;
                        dfs(lvls[d + 1], d + 1, nc, c_emit, c_vis);
                        emitted += c_emit;
                    }
                }
            };
        int e0 = 0, v0 = 0;
        dfs(FA, 0, 0.0, e0, v0);
    };

    // Progressive widening: strict anti-clumping first, then relax caps & cost bound.
    for (int pass = 0; pass < 6 && (int)out.size() < g_FPOOL && now() < deadline; pass++) {
        vector<int> sub_cap(f, g_FPOOL), node_cap(f, 100000000);
        const int mult = 1 << pass;
        for (int d = 1; d < f; d++) {
            int rem_d = f - d;
            int base = (rem_d <= 2) ? 1 : (rem_d == 3 ? 2 : (rem_d == 4 ? 4 : (rem_d == 5 ? 8 : 24)));
            sub_cap[d] = (pass >= 4) ? g_FPOOL : min(g_FPOOL, base * mult);
            node_cap[d] = (pass >= 3) ? 100000000 : (rem_d <= 3 ? 80 * mult : 400 * mult);
        }
        double fc = has_user_fcmax ? user_fcmax : (base_fcmax + pass * 160.0);
        if (pass == 5 && !has_user_fcmax) fc = 1e9;
        run_pass(fc, sub_cap, node_cap);
    }

    sort(out.begin(), out.end(), [](const FixedChoice& a, const FixedChoice& b) {
        if (a.r0_sc != b.r0_sc) return a.r0_sc > b.r0_sc;
        return a.fcost < b.fcost;
    });
    return out;
}

// ---------------- Memory-safe binary ruler list loader (two-pass histogram) ----------------
struct ListStore {
    Ls5 LA;
    vector<B> sets;
    vector<uint8_t> grp;
    vector<float> cost;
    int ngroups = 0;
};

static bool load_listed_files(
    int argc, char** argv, int first_arg, int th,
    const vector<double>& lkmax, int lmax_per_file, ListStore& LS)
{
    LS.LA.clear();
    LS.sets.clear();
    LS.grp.clear();
    LS.cost.clear();
    LS.ngroups = 0;

    for (int argi = first_arg; argi < argc; argi++) {
        int K = 0;
        char path[512];
        if (sscanf(argv[argi], "%d:%511s", &K, path) != 2 || K < 2 || K > 24) {
            fprintf(stderr, "Bad list argument: %s\n", argv[argi]);
            return false;
        }
        FILE* fp = fopen(path, "rb");
        if (!fp) {
            perror(path);
            return false;
        }
        vector<array<uint8_t, 24>> rulers;
        vector<uint8_t> buf((size_t)K * 4096);
        for (;;) {
            size_t got = fread(buf.data(), 1, buf.size(), fp);
            size_t nr = got / (size_t)K;
            for (size_t i = 0; i < nr; i++) {
                const uint8_t* ptr = buf.data() + i * (size_t)K;
                if (ptr[0] != 0 || (int)ptr[K - 1] >= n) continue;
                bool ok = true;
                for (int j = 1; j < K; j++) if (ptr[j] <= ptr[j - 1]) { ok = false; break; }
                if (!ok) continue;
                array<uint8_t, 24> a{}, rv{};
                for (int j = 0; j < K; j++) a[j] = ptr[j];
                for (int j = 0; j < K; j++) rv[j] = (uint8_t)(ptr[K - 1] - ptr[K - 1 - j]);
                rulers.push_back(a);
                if (rv != a) rulers.push_back(rv);
            }
            if (got < buf.size()) break;
        }
        fclose(fp);
        sort(rulers.begin(), rulers.end());
        rulers.erase(unique(rulers.begin(), rulers.end()), rulers.end());

        const int gi = argi - first_arg;
        const double ccap = (gi < (int)lkmax.size()) ? lkmax[gi] : 1e9;
        const int NBINS = 5200; // [-1000, +1600) at 0.5 resolution
        vector<long long> hist(NBINS, 0);

        #pragma omp parallel num_threads(th)
        {
            vector<long long> lhist(NBINS, 0);
            #pragma omp for schedule(static)
            for (size_t i = 0; i < rulers.size(); i++) {
                const auto& r = rulers[i];
                const int max_t = n - (int)r[K - 1];
                for (int t = 1; t <= max_t; t++) {
                    double c = 0.0;
                    for (int j = 0; j < K; j++) c += g_wm[(int)r[j] + t];
                    if (c > ccap) continue;
                    int b = (int)floor((c + 1000.0) * 2.0);
                    if (b < 0) b = 0;
                    if (b >= NBINS) b = NBINS - 1;
                    lhist[b]++;
                }
            }
            #pragma omp critical(hist_lock)
            {
                for (int b = 0; b < NBINS; b++) hist[b] += lhist[b];
            }
        }

        long long acc = 0;
        double c_cut = ccap;
        for (int b = 0; b < NBINS; b++) {
            acc += hist[b];
            if (acc >= lmax_per_file) {
                c_cut = min(ccap, (b + 1) * 0.5 - 1000.0);
                break;
            }
        }

        struct LE { float c; array<u, MW> m5; };
        vector<LE> picked;
        picked.reserve((size_t)min<long long>(acc, lmax_per_file));
        for (size_t i = 0; i < rulers.size(); i++) {
            const auto& r = rulers[i];
            const int max_t = n - (int)r[K - 1];
            for (int t = 1; t <= max_t; t++) {
                double c = 0.0;
                for (int j = 0; j < K; j++) c += g_wm[(int)r[j] + t];
                if (c > c_cut) continue;
                array<u, MW> m5 = {0, 0, 0, 0, 0};
                for (int j = 0; j < K; j++) {
                    int bit = (int)r[j] + t - 1;
                    m5[bit >> 6] |= 1ULL << (bit & 63);
                }
                picked.push_back({(float)c, m5});
                if ((int)picked.size() >= lmax_per_file) break;
            }
            if ((int)picked.size() >= lmax_per_file) break;
        }
        sort(picked.begin(), picked.end(), [](const LE& a, const LE& b) { return a.c < b.c; });
        for (const auto& e : picked) {
            int idx = (int)LS.sets.size();
            LS.sets.push_back(from_mask5(e.m5));
            LS.grp.push_back((uint8_t)gi);
            LS.cost.push_back(e.c);
            LS.LA.push(e.m5, idx);
        }
        LS.ngroups++;
        fprintf(stderr, "Listed file K=%d (%s): %zu unique oriented rulers -> %zu placements (cost <= %.1f)\n",
                K, path, rulers.size(), picked.size(), c_cut);
    }
    return true;
}

// ---------------- Pure listed completion or listed prefix expansion ----------------
static void run_pure_list_choice(const FixedChoice& fx, const ListStore& LS, const vector<int>& lmix, double tend) {
    g_choices.fetch_add(1, memory_order_relaxed);
    int J = 0;
    vector<int> lgrp;
    for (size_t gi = 0; gi < lmix.size(); gi++) {
        for (int c = 0; c < lmix[gi]; c++) { lgrp.push_back((int)gi); J++; }
    }
    const int ngrp = (int)lmix.size();
    vector<vector<int>> rem_grp(J, vector<int>(ngrp, 0));
    for (int d = 0; d < J; d++)
        for (int j = d; j < J; j++) rem_grp[d][lgrp[j]]++;

    static thread_local vector<Ls5> lvls;
    if ((int)lvls.size() < J + 1) lvls.resize(J + 1);
    filt_disj(LS.LA, 0, fx.occ, lvls[0]);

    struct Fam { double sc; vector<int> ch; };
    vector<Fam> fams;
    vector<int> ch(J, 0);
    const double stop_t = min(tend, now() + g_LSEC);
    long long nodes = 0;

    function<bool(const Ls5&, int, double)> dfs = [&](const Ls5& s, int d, double cur_c) -> bool {
        if ((++nodes & 4095) == 0) {
            maybe_report(false);
            if (done.load(memory_order_relaxed) || now() > stop_t) return false;
        }
        int beg[8], end_i[8];
        const int g0 = lgrp[d];
        for (int g = g0; g < ngrp; g++) {
            beg[g] = (int)lower_grp(s, LS.grp, (uint8_t)g);
            end_i[g] = (int)lower_grp(s, LS.grp, (uint8_t)(g + 1));
            if (end_i[g] - beg[g] < rem_grp[d][g]) return true;
        }
        double other_lb = 0.0;
        for (int g = g0 + 1; g < ngrp; g++)
            for (int t = 0; t < rem_grp[d][g]; t++) other_lb += LS.cost[s.id[beg[g] + t]];
        const int rem0 = rem_grp[d][g0];
        const int lim_i = end_i[g0] - rem0;
        for (int i = beg[g0]; i <= lim_i; i++) {
            const int id = s.id[i];
            double g0_lb = 0.0;
            for (int t = 0; t < rem0; t++) g0_lb += LS.cost[s.id[i + t]];
            if (cur_c + other_lb + g0_lb > g_TOT) return true;
            ch[d] = id;
            const double nc = cur_c + LS.cost[id];
            if (d == J - 1) {
                B R = fx.R0;
                for (int j = 0; j < J; j++) b_sub_all(R, LS.sets[ch[j]]);
                const double sc = score(R, 3);
                record_warm(R, sc);
                if (sc >= g_CUT) fams.push_back({sc, ch});
                continue;
            }
            const size_t next_from = (lgrp[d + 1] == g0) ? (size_t)(i + 1) : (size_t)beg[lgrp[d + 1]];
            const array<u, MW> q = s.mask(i);
            if (filt_disj(s, next_from, q, lvls[d + 1]) >= (size_t)(J - 1 - d)) {
                if (!dfs(lvls[d + 1], d + 1, nc)) return false;
            }
            if (done.load(memory_order_relaxed) || now() > stop_t) return false;
        }
        return true;
    };

    if (J > 0) dfs(lvls[0], 0, fx.fcost);
    sort(fams.begin(), fams.end(), [](const Fam& a, const Fam& b) { return a.sc > b.sc; });
    if ((int)fams.size() > g_MAXS) fams.resize(g_MAXS);

    Leaf L;
    for (const auto& fm : fams) {
        if (done.load(memory_order_relaxed) || now() > tend) break;
        B R = fx.R0;
        for (int id : fm.ch) b_sub_all(R, LS.sets[id]);
        const u h = b_hash(R);
        bool fresh = false;
        #pragma omp critical(seen_s_lock)
        {
            if (g_seen_solved.size() < 2000000ULL) fresh = g_seen_solved.insert(h).second;
            else fresh = (g_seen_solved.find(h) == g_seen_solved.end());
        }
        if (!fresh) continue;
        g_leaves_solved.fetch_add(1, memory_order_relaxed);
        if (L.split(R, 3, (long)g_LEAFLIM)) {
            vector<B> full = fx.cl;
            for (int id : fm.ch) full.push_back(LS.sets[id]);
            full.insert(full.end(), L.res.begin(), L.res.end());
            try_publish(full);
        }
        maybe_report(false);
    }
}

static void expand_fixed_with_listed(
    const FixedChoice& fx, const ListStore& LS, const vector<int>& lmix,
    int m_anneal, vector<WorkItem>& dest)
{
    int J = 0;
    vector<int> lgrp;
    for (size_t gi = 0; gi < lmix.size(); gi++) {
        for (int c = 0; c < lmix[gi]; c++) { lgrp.push_back((int)gi); J++; }
    }
    const int ngrp = (int)lmix.size();
    vector<vector<int>> rem_grp(J, vector<int>(ngrp, 0));
    for (int d = 0; d < J; d++)
        for (int j = d; j < J; j++) rem_grp[d][lgrp[j]]++;

    vector<Ls5> lvls(J + 1);
    filt_disj(LS.LA, 0, fx.occ, lvls[0]);
    vector<int> ch(J, 0);
    vector<WorkItem> local;
    int nodes = 0;
    const int cap_local = max(1, g_LBRANCH * 4);

    function<void(const Ls5&, int, double)> dfs = [&](const Ls5& s, int d, double cur_c) {
        if ((int)local.size() >= cap_local || ++nodes > 50000) return;
        int beg[8], end_i[8];
        const int g0 = lgrp[d];
        for (int g = g0; g < ngrp; g++) {
            beg[g] = (int)lower_grp(s, LS.grp, (uint8_t)g);
            end_i[g] = (int)lower_grp(s, LS.grp, (uint8_t)(g + 1));
            if (end_i[g] - beg[g] < rem_grp[d][g]) return;
        }
        double other_lb = 0.0;
        for (int g = g0 + 1; g < ngrp; g++)
            for (int t = 0; t < rem_grp[d][g]; t++) other_lb += LS.cost[s.id[beg[g] + t]];
        const int rem0 = rem_grp[d][g0];
        const int lim_i = end_i[g0] - rem0;
        for (int i = beg[g0]; i <= lim_i; i++) {
            if ((int)local.size() >= cap_local || nodes > 50000) return;
            const int id = s.id[i];
            double g0_lb = 0.0;
            for (int t = 0; t < rem0; t++) g0_lb += LS.cost[s.id[i + t]];
            if (cur_c + other_lb + g0_lb > g_TOT) return;
            ch[d] = id;
            const double nc = cur_c + LS.cost[id];
            if (d == J - 1) {
                WorkItem wi;
                wi.fcost = nc;
                wi.R0 = fx.R0;
                wi.occ = fx.occ;
                wi.fixed_cl = fx.cl;
                for (int j = 0; j < J; j++) {
                    b_sub_all(wi.R0, LS.sets[ch[j]]);
                    wi.occ = mask5_union(wi.occ, to_mask5(LS.sets[ch[j]]));
                    wi.fixed_cl.push_back(LS.sets[ch[j]]);
                }
                wi.r0_sc = score(wi.R0, m_anneal + 3);
                local.push_back(move(wi));
                continue;
            }
            const size_t next_from = (lgrp[d + 1] == g0) ? (size_t)(i + 1) : (size_t)beg[lgrp[d + 1]];
            const array<u, MW> q = s.mask(i);
            if (filt_disj(s, next_from, q, lvls[d + 1]) >= (size_t)(J - 1 - d)) {
                dfs(lvls[d + 1], d + 1, nc);
            }
        }
    };
    dfs(lvls[0], 0, fx.fcost);
    sort(local.begin(), local.end(), [](const WorkItem& a, const WorkItem& b) { return a.r0_sc > b.r0_sc; });
    if ((int)local.size() > g_LBRANCH) local.resize(g_LBRANCH);
    for (auto& wi : local) dest.push_back(move(wi));
}

// ---------------- Population annealing on m middle classes + exact 3-class leaf ----------------
static void try_solve_leaf(const B& candR, double sc, const vector<B>& fixed_cl,
                           const vector<B>& ann_cl, int rep_z, const B* rep_m,
                           Leaf& L, double& leaf_time, double& local_smin,
                           bool adapt, double cold_start, int par_threads)
{
    const u h = b_hash(candR);
    bool fresh = false;
    #pragma omp critical(seen_s_lock)
    {
        if (g_seen_solved.size() < 2000000ULL) fresh = g_seen_solved.insert(h).second;
        else fresh = (g_seen_solved.find(h) == g_seen_solved.end());
    }
    if (!fresh) return;
    g_leaves_solved.fetch_add(1, memory_order_relaxed);
    const double t1 = now();
    const bool found = L.split(candR, 3, (long)g_LEAFLIM);
    const double dt = now() - t1;
    leaf_time += dt;
    if (adapt && leaf_time > g_SHARE * par_threads * max(1e-3, now() - cold_start)) {
        local_smin = min(g_SMIN + 2.5, local_smin + 0.12);
    }
    if (found) {
        vector<B> full = fixed_cl;
        for (int j = 0; j < (int)ann_cl.size(); j++) {
            full.push_back((j == rep_z && rep_m) ? *rep_m : ann_cl[j]);
        }
        full.insert(full.end(), L.res.begin(), L.res.end());
        try_publish(full);
    }
    (void)sc;
}

static void anneal_item(
    WorkItem& item, const ListStore& LS, bool use_seed_lists,
    int pop_sz, int epochs, int rep_moves, int rsteps,
    bool is_deep, bool inner_parallel, int n_threads, u base_seed, double tend)
{
    if (!item.counted) {
        item.counted = true;
        g_choices.fetch_add(1, memory_order_relaxed);
    }
    const int m = k - 3 - (int)item.fixed_cl.size();
    if (m <= 0) return;

    // Optional surviving listed sets inside R0 for seeding half of fresh initial walks
    Ls5 surv;
    if (use_seed_lists && LS.LA.sz > 0) filt_disj(LS.LA, 0, item.occ, surv);

    vector<Rng> rgs(pop_sz + 1);
    for (int i = 0; i <= pop_sz; i++) {
        rgs[i].s = (base_seed * 100003ULL + (u)i + 1ULL) * 0x9E3779B97F4A7C15ULL;
        for (int z = 0; z < 9; z++) rgs[i].next();
    }

    vector<WalkSt> pop(pop_sz);
    const int keep_saved = is_deep ? min((int)item.saved_pop.size(), pop_sz / 2) : 0;

    auto init_walk = [&](int wi) {
        if (wi < keep_saved) {
            pop[wi] = item.saved_pop[wi];
            return;
        }
        Rng& g = rgs[wi];
        WalkSt st;
        st.R = item.R0;
        st.cl.reserve(m);
        if (surv.sz > 0 && (wi & 1)) {
            int max_seed = min(2, m);
            array<u, MW> used_m = {0, 0, 0, 0, 0};
            const size_t pool_lim = min<size_t>(surv.sz, 64);
            for (int scnt = 0; scnt < max_seed; scnt++) {
                int picked = -1;
                for (int tries = 0; tries < 12; tries++) {
                    size_t idx = (size_t)g.in((int)pool_lim);
                    array<u, MW> cm = surv.mask(idx);
                    if (mask5_disj(used_m, cm)) {
                        picked = surv.id[idx];
                        used_m = mask5_union(used_m, cm);
                        break;
                    }
                }
                if (picked < 0) break;
                b_sub_all(st.R, LS.sets[picked]);
                st.cl.push_back(LS.sets[picked]);
            }
        }
        for (int q = m + 3 - (int)st.cl.size(); q > 3; q--) {
            B A = best_chain(st.R, q, 600, g, nullptr);
            b_sub_all(st.R, A);
            st.cl.push_back(A);
        }
        st.sc = score(st.R, 3);
        record_warm(st.R, st.sc);
        if (st.sc >= g_SMIN) {
            Leaf L;
            double dummy_t = 0.0, dummy_s = g_SMIN;
            try_solve_leaf(st.R, st.sc, item.fixed_cl, st.cl, -1, nullptr, L, dummy_t, dummy_s, false, now(), 1);
        }
        pop[wi] = move(st);
    };

    if (inner_parallel && n_threads > 1) {
        #pragma omp parallel for num_threads(n_threads) schedule(dynamic)
        for (int wi = 0; wi < pop_sz; wi++) init_walk(wi);
    } else {
        for (int wi = 0; wi < pop_sz; wi++) init_walk(wi);
    }

    WalkSt global_best = pop[0];
    for (int wi = 1; wi < pop_sz; wi++) if (pop[wi].sc > global_best.sc) global_best = pop[wi];

    const int H = max(2, epochs / 2);
    const int per_ep = max(1, rep_moves / max(1, epochs));
    double local_smin = g_SMIN;
    double item_best = global_best.sc;
    double win_leaf = 0.0, win_tot = 0.0, last_t = now();
    const int par_th = inner_parallel ? n_threads : 1;
    auto sync_win = [&](double dt_leaf) {
        const double tn = now();
        const double dw = max(0.0, tn - last_t);
        last_t = tn;
        win_tot += dw * (double)par_th;
        win_leaf += dt_leaf;
        if (win_tot > 4.0 * (double)par_th) {
            win_tot *= 0.5;
            win_leaf *= 0.5;
        }
    };

    for (int ep = 0; ep < epochs && !done.load(memory_order_relaxed) && now() < tend; ep++) {
        const bool cold = is_deep && (ep >= H);
        if (ep == H) { win_leaf = 0.0; win_tot = 0.0; last_t = now(); }
        auto temp_at = [&](int e) {
            return g_RT * pow(g_RE / g_RT, min(1.0, (double)e / (double)(H - 1)));
        };
        const double T = temp_at(ep), Tn = temp_at(ep + 1);

        auto run_walk = [&](int wi) {
            WalkSt& st = pop[wi];
            Rng& g = rgs[wi];
            Leaf L;
            double cur_thresh = g_SMIN, cur_best = -1e9;
            auto poll_ctrl = [&]() {
                sync_win(0.0);
                const double eff_floor = max(cold ? g_FLOOR : g_SMIN, item_best - 1.5);
                if (local_smin < eff_floor) local_smin = eff_floor;
                if (win_tot >= 0.2 * (double)par_th && win_leaf < 0.75 * g_SHARE * win_tot && local_smin > eff_floor) {
                    local_smin = max(eff_floor, local_smin - 0.004);
                }
                cur_thresh = local_smin;
                cur_best = item_best;
            };
            if (inner_parallel) {
                #pragma omp critical(adapt_lock)
                poll_ctrl();
            } else {
                poll_ctrl();
            }
            for (int it = 0; it < per_ep && !done.load(memory_order_relaxed); it++) {
                if ((it & 63) == 0) {
                    maybe_report(false);
                    if (now() >= tend) break;
                }
                const int z = g.in(m);
                B candR = st.R;
                b_add_all(candR, st.cl[z]);
                const B nm = best_chain(candR, 4, rsteps, g, &st.cl[z]);
                b_sub_all(candR, nm);
                if (candR == st.R) continue;
                const double sc = score(candR, 3);
                record_warm(candR, sc);

                if ((it & 15) == 0) {
                    if (inner_parallel) {
                        #pragma omp critical(adapt_lock)
                        poll_ctrl();
                    } else {
                        poll_ctrl();
                    }
                }
                bool is_new_best = false;
                if (sc > cur_best) {
                    if (inner_parallel) {
                        #pragma omp critical(adapt_lock)
                        {
                            if (sc > item_best) { item_best = sc; is_new_best = true; }
                            cur_best = item_best;
                        }
                    } else {
                        if (sc > item_best) { item_best = sc; is_new_best = true; }
                        cur_best = item_best;
                    }
                }
                if (sc >= cur_thresh || (is_new_best && sc >= g_FLOOR)) {
                    double lt_delta = 0.0;
                    double ls_tmp = cur_thresh;
                    try_solve_leaf(candR, sc, item.fixed_cl, st.cl, z, &nm, L, lt_delta, ls_tmp, false, 0.0, par_th);
                    if (lt_delta > 0.0) {
                        auto bump_ctrl = [&]() {
                            sync_win(lt_delta);
                            const double hi_cap = max(g_SMIN + 4.0, item_best);
                            if (win_leaf > g_SHARE * win_tot) {
                                local_smin = min(hi_cap, local_smin + 0.08);
                            }
                            cur_thresh = local_smin;
                        };
                        if (inner_parallel) {
                            #pragma omp critical(adapt_lock)
                            bump_ctrl();
                        } else {
                            bump_ctrl();
                        }
                    }
                }
                if (sc >= st.sc || g.f() < exp((sc - st.sc) / T)) {
                    st.R = candR;
                    st.cl[z] = nm;
                    st.sc = sc;
                }
            }
        };

        if (inner_parallel && n_threads > 1) {
            #pragma omp parallel for num_threads(n_threads) schedule(dynamic)
            for (int wi = 0; wi < pop_sz; wi++) run_walk(wi);
        } else {
            for (int wi = 0; wi < pop_sz; wi++) run_walk(wi);
        }

        double mx = -1e9;
        for (const auto& st : pop) {
            if (st.sc > mx) mx = st.sc;
            if (st.sc > global_best.sc) global_best = st;
        }
        if (done.load(memory_order_relaxed) || now() >= tend) break;
        auto kick_walk = [&](WalkSt& st, Rng& g) {
            const int rdrop = min(m, (m >= 4) ? (2 + g.in(2)) : max(1, m));
            vector<int> idx(m);
            iota(idx.begin(), idx.end(), 0);
            for (int i = 0; i < rdrop; i++) {
                int j = i + g.in(m - i);
                swap(idx[i], idx[j]);
                b_add_all(st.R, st.cl[idx[i]]);
            }
            for (int i = 0; i < rdrop; i++) {
                const int q = 3 + rdrop - i;
                B A = best_chain(st.R, q, max(120, rsteps * 2), g, nullptr);
                b_sub_all(st.R, A);
                st.cl[idx[i]] = A;
            }
            st.sc = score(st.R, 3);
            record_warm(st.R, st.sc);
        };
        if (ep + 1 < epochs && Tn < T) {
            vector<int> ord_p(pop_sz);
            iota(ord_p.begin(), ord_p.end(), 0);
            sort(ord_p.begin(), ord_p.end(), [&](int a, int b) { return pop[a].sc > pop[b].sc; });
            vector<int> uniq;
            unordered_set<u> seen_p;
            for (int wi : ord_p) {
                if (seen_p.insert(b_hash(pop[wi].R)).second) uniq.push_back(wi);
            }
            const int nu = (int)uniq.size();
            vector<double> wts(nu);
            double wsum = 0.0;
            for (int ui = 0; ui < nu; ui++) wsum += (wts[ui] = exp((1.0 / Tn - 1.0 / T) * (pop[uniq[ui]].sc - mx)));
            const int max_rep = max(2, pop_sz / 8);
            vector<int> copies(nu, 0);
            vector<WalkSt> npop;
            npop.reserve(pop_sz);
            double acc = 0.0, u0 = rgs[pop_sz].f();
            for (int ui = 0; ui < nu; ui++) {
                acc += (wts[ui] / wsum) * pop_sz;
                while (u0 < acc && (int)npop.size() < pop_sz) {
                    if (copies[ui] < max_rep) {
                        npop.push_back(pop[uniq[ui]]);
                        copies[ui]++;
                    }
                    u0 += 1.0;
                }
            }
            for (int ui = 0; ui < nu && (int)npop.size() < pop_sz; ui++) {
                if (copies[ui] == 0) {
                    npop.push_back(pop[uniq[ui]]);
                    copies[ui]++;
                }
            }
            while ((int)npop.size() < pop_sz) {
                WalkSt kw = pop[uniq[rgs[pop_sz].in(nu)]];
                kick_walk(kw, rgs[pop_sz]);
                npop.push_back(move(kw));
            }
            if (ep >= H / 2) {
                const u gh = b_hash(global_best.R);
                bool has_gb = false;
                for (const auto& st : npop) if (b_hash(st.R) == gh) { has_gb = true; break; }
                if (!has_gb) npop.back() = global_best;
            }
            pop = move(npop);
        } else if (ep + 1 < epochs) {
            if (!is_deep) {
                if (ep >= H + 1) break;
            } else {
                vector<int> ord_p(pop_sz);
                iota(ord_p.begin(), ord_p.end(), 0);
                sort(ord_p.begin(), ord_p.end(), [&](int a, int b) { return pop[a].sc > pop[b].sc; });
                unordered_set<u> seen_p;
                vector<int> dup_idx;
                vector<int> uniq;
                for (int wi : ord_p) {
                    if (seen_p.insert(b_hash(pop[wi].R)).second) uniq.push_back(wi);
                    else dup_idx.push_back(wi);
                }
                for (int wi : dup_idx) kick_walk(pop[wi], rgs[wi]);
                if (ep >= H && (ep - H) % 3 == 2) {
                    const int keep_top = min((int)uniq.size(), max(2, pop_sz / 3));
                    for (int ui = keep_top; ui < (int)uniq.size(); ui++) {
                        int wi = uniq[ui];
                        if ((ui & 1) && keep_top > 0) pop[wi] = pop[uniq[rgs[wi].in(keep_top)]];
                        kick_walk(pop[wi], rgs[wi]);
                    }
                }
            }
        }
    }

    item.probed = true;
    if (global_best.sc > item.probe_best) item.probe_best = global_best.sc;
    sort(pop.begin(), pop.end(), [](const WalkSt& a, const WalkSt& b) { return a.sc > b.sc; });
    const int save_n = min(pop_sz, max(2, g_DPOP / 6));
    item.saved_pop.clear();
    unordered_set<u> seen_save;
    item.saved_pop.push_back(global_best);
    seen_save.insert(b_hash(global_best.R));
    for (int i = 0; i < pop_sz && (int)item.saved_pop.size() < save_n; i++) {
        if (seen_save.insert(b_hash(pop[i].R)).second) item.saved_pop.push_back(pop[i]);
    }
}

int main(int argc, char** argv) {
    if (argc < 7) {
        fprintf(stderr, "Usage: %s n k seconds seed threads FIXEDDIR [K:rulers.bin ..]\n", argv[0]);
        return 2;
    }
    n = atoi(argv[1]);
    k = atoi(argv[2]);
    const double sec = atof(argv[3]);
    const u seed = (u)atoll(argv[4]);
    const int th = max(1, atoi(argv[5]));
    const string fixed_dir(argv[6]);

    SYM = 0;
    LQ = 3;
    G = ev_num("G", 1.25);
    g_T0 = ev_num("T0", g_T0);
    g_SB = ev_num("SB", g_SB);
    g_MAXD = (int)ev_num("MAXD", g_MAXD);
    g_RT = ev_num("RT", g_RT);
    g_RE = ev_num("RE", g_RE);
    g_SMIN = ev_num("SMIN", g_SMIN);
    g_FLOOR = ev_num("FLOOR", g_FLOOR);
    g_SHARE = ev_num("SHARE", g_SHARE);
    g_LEAFLIM = ev_num("LEAFLIM", g_LEAFLIM);
    g_TOT = ev_num("TOT", g_TOT);
    g_CUT = ev_num("CUT", g_CUT);
    g_LSEC = ev_num("LSEC", g_LSEC);
    g_GENSEC = ev_num("GENSEC", g_GENSEC);
    g_PROBE_FRAC = ev_num("PROBE_FRAC", g_PROBE_FRAC);
    g_FPOOL = max(1, (int)ev_num("FPOOL", g_FPOOL));
    g_LMAX = max(1000, (int)ev_num("LMAX", g_LMAX));
    g_LBRANCH = max(1, (int)ev_num("LBRANCH", g_LBRANCH));
    g_MAXS = max(1, (int)ev_num("MAXS", g_MAXS));
    g_PPOP = max(1, (int)ev_num("PPOP", g_PPOP));
    g_PREP = max(50, (int)ev_num("PREP", g_PREP));
    g_PEPOCHS = max(2, (int)ev_num("PEPOCHS", g_PEPOCHS));
    g_PRSTEPS = max(10, (int)ev_num("PRSTEPS", g_PRSTEPS));
    g_DPOP = max(1, (int)ev_num("DPOP", g_DPOP));
    g_DREP = max(200, (int)ev_num("DREP", g_DREP));
    g_DEPOCHS = max(2, (int)ev_num("DEPOCHS", g_DEPOCHS));
    g_DRSTEPS = max(10, (int)ev_num("DRSTEPS", g_DRSTEPS));
    g_TOP_DEEP = max(1, (int)ev_num("TOP_DEEP", g_TOP_DEEP));

    if (n < 10 || n >= 64 * W || k < 4 || k > 31 || sec <= 0.0) {
        fprintf(stderr, "Bad arguments (need 10 <= n, 4 <= k <= 31, n < %d)\n", 64 * W);
        return 2;
    }

    omp_set_num_threads(th);
    t0 = now();
    tlim = sec;
    const double tend = t0 + sec;

    // Point weight table U42 (identical scaling to mirror.cpp, safe for odd & even n)
    g_wm.assign(n + 1, 0.0);
    double wmean = 0.0;
    const double half_span = max(1.0, (double)((n - 1) / 2));
    for (int x = 1; x <= n; x++) {
        int idx = (int)floor((double)min(x - 1, n - x) * 40.0 / half_span + 0.5);
        idx = max(0, min(41, idx));
        g_wm[x] = (double)U42[idx];
        wmean += g_wm[x] / (double)n;
    }
    for (int x = 1; x <= n; x++) g_wm[x] -= wmean;

    // Parse optional listed-class counts LMIX
    vector<int> lmix;
    int lmix_sum = 0;
    for (double x : ev_colon_nums("LMIX")) {
        int iv = max(0, (int)llround(x));
        lmix.push_back(iv);
        lmix_sum += iv;
    }
    const int n_list_files = argc - 7;
    if ((int)lmix.size() > n_list_files) {
        fprintf(stderr, "LMIX has more entries than K:rulers.bin arguments\n");
        return 2;
    }
    while ((int)lmix.size() < n_list_files) lmix.push_back(0);
    if (lmix_sum > k - 3) {
        fprintf(stderr, "sum(LMIX) = %d exceeds k - 3 = %d\n", lmix_sum, k - 3);
        return 2;
    }

    // Parse & load fixed algebraic rulers
    const bool fix_explicit = (getenv("FIX") != nullptr);
    vector<pair<int, int>> fix_spec = parse_fix_spec(fixed_dir, k - 3 - lmix_sum);
    int f_total = 0;
    for (const auto& kv : fix_spec) f_total += kv.second;
    if (f_total + lmix_sum > k - 3) {
        fprintf(stderr, "FIX (%d) + LMIX (%d) exceeds k - 3 (%d)\n", f_total, lmix_sum, k - 3);
        return 2;
    }

    const vector<double> fkmax = ev_colon_nums("FKMAX");
    const vector<double> ftop = ev_colon_nums("FTOP");
    const bool has_fcmax = (getenv("FCMAX") != nullptr && *getenv("FCMAX"));
    const double user_fcmax = has_fcmax ? atof(getenv("FCMAX")) : 1e9;

    vector<FixedChoice> fchoices;
    for (;;) {
        Ls5 FA;
        vector<B> f_sets;
        vector<uint8_t> f_grp, f_ismir;
        vector<float> f_cost;
        vector<double> grp_p25;
        bool ok = load_fixed_pools(fixed_dir, fix_spec, fkmax, ftop, FA, f_sets, f_grp, f_cost, f_ismir, grp_p25);
        if (ok) {
            fchoices = generate_fixed_choices(fix_spec, FA, f_sets, f_grp, f_cost, f_ismir, grp_p25, user_fcmax, has_fcmax);
        }
        if (!fchoices.empty() || fix_explicit || fix_spec.empty()) break;
        // Auto-selected FIX was too tight: drop one fixed class and retry.
        fix_spec.front().second--;
        if (fix_spec.front().second <= 0) fix_spec.erase(fix_spec.begin());
        f_total = 0;
        for (const auto& kv : fix_spec) f_total += kv.second;
        fprintf(stderr, "Auto-relaxing FIX to %d fixed classes\n", f_total);
    }
    if (const char* cf = getenv("CHOICES")) { // fixed choices from a file of pack.cpp instead of the generated ones
        fchoices.clear(); ifstream in(cf); string line;
        while (getline(in, line)) {
            FixedChoice fc; B R0; for (int x = 1; x <= n; x++) R0.s(x); stringstream s1(line); string part; bool good = true;
            while (getline(s1, part, '/')) { stringstream s2(part); int x; B b; while (s2 >> x) { if (x < 1 || x > n || !R0.t(x)) { good = false; break; } b.s(x); R0.c(x); fc.fcost += g_wm[x]; } fc.cl.push_back(b); fc.occ = mask5_union(fc.occ, to_mask5(b)); }
            if (!good) { fprintf(stderr, "bad line in CHOICES\n"); return 2; }
            fc.R0 = R0; fc.r0_sc = score(R0, k - (int)fc.cl.size()); fchoices.push_back(move(fc));
        }
        sort(fchoices.begin(), fchoices.end(), [](const FixedChoice& p, const FixedChoice& q) { return p.r0_sc > q.r0_sc; });
    }
    if (fchoices.empty()) {
        fprintf(stderr, "No disjoint fixed-ruler choices found.\n");
        return 1;
    }

    f_total = (int)fchoices[0].cl.size();
    const int m_anneal = k - 3 - f_total - lmix_sum;
    fprintf(stderr, "n=%d k=%d fixed=%d listed=%d annealed=%d exact=3; generated %zu fixed choices in %.2fs (top R0 score %.2f, cost %.1f)\n",
            n, k, f_total, lmix_sum, m_anneal, fchoices.size(), now() - t0, fchoices[0].r0_sc, fchoices[0].fcost);

    // Load optional binary ruler lists (memory capped at LMAX per file)
    ListStore LS;
    if (n_list_files > 0) {
        const vector<double> lkmax = ev_colon_nums("LKMAX");
        const int eff_lmax = (lmix_sum > 0) ? g_LMAX : min(g_LMAX, 300000);
        if (!load_listed_files(argc, argv, 7, th, lkmax, eff_lmax, LS)) return 2;
    }

    // Mode 1: Pure fixed + listed + exact 3-class (m_anneal == 0)
    if (m_anneal == 0) {
        if (lmix_sum == 0) {
            // Directly solve fixed remainders with Leaf::split
            #pragma omp parallel for num_threads(th) schedule(dynamic, 1)
            for (size_t i = 0; i < fchoices.size(); i++) {
                if (done.load(memory_order_relaxed) || now() >= tend) continue;
                g_choices.fetch_add(1, memory_order_relaxed);
                double sc = score(fchoices[i].R0, 3);
                record_warm(fchoices[i].R0, sc);
                Leaf L;
                g_leaves_solved.fetch_add(1, memory_order_relaxed);
                if (L.split(fchoices[i].R0, 3, (long)g_LEAFLIM)) {
                    vector<B> full = fchoices[i].cl;
                    full.insert(full.end(), L.res.begin(), L.res.end());
                    try_publish(full);
                }
                maybe_report(false);
            }
        } else {
            #pragma omp parallel for num_threads(th) schedule(dynamic, 1)
            for (size_t i = 0; i < fchoices.size(); i++) {
                if (done.load(memory_order_relaxed) || now() >= tend) continue;
                run_pure_list_choice(fchoices[i], LS, lmix, tend);
            }
        }
        if (!done.load()) { maybe_report(true); return 1; }
        return 0;
    }

    // Mode 2: Hybrid fixed (+ optional frozen listed) + multi-fidelity population annealing + exact 3-class
    vector<WorkItem> items;
    if (lmix_sum > 0) {
        for (const auto& fc : fchoices) {
            expand_fixed_with_listed(fc, LS, lmix, m_anneal, items);
            if ((int)items.size() >= g_FPOOL || now() >= tend) break;
        }
        sort(items.begin(), items.end(), [](const WorkItem& a, const WorkItem& b) { return a.r0_sc > b.r0_sc; });
    } else {
        items.reserve(fchoices.size());
        for (auto& fc : fchoices) {
            WorkItem wi;
            wi.fcost = fc.fcost;
            wi.r0_sc = fc.r0_sc;
            wi.R0 = fc.R0;
            wi.occ = fc.occ;
            wi.fixed_cl = move(fc.cl);
            items.push_back(move(wi));
        }
    }
    if (items.empty()) {
        fprintf(stderr, "No valid fixed+listed combinations survived.\n");
        return 1;
    }

    const bool use_seed_lists = (lmix_sum == 0 && LS.LA.sz > 0);
    size_t next_unprobed = 0;
    int deep_round = 0;

    // Special case: very few items (e.g., FIX=none with 1 item) -> parallelize walks inside anneal_item.
    if ((int)items.size() < th) {
        for (int round = 0; !done.load() && now() < tend; round++) {
            for (size_t i = 0; i < items.size() && !done.load() && now() < tend; i++) {
                int r_rep = g_DREP;
                anneal_item(items[i], LS, use_seed_lists, g_DPOP, g_DEPOCHS, r_rep, g_DRSTEPS,
                            true, true, th, seed + (u)(round * 997 + (int)i), tend);
                maybe_report(false);
            }
        }
    } else {
        // Seed-diversify probe order while preserving r0_sc priority.
        if (items.size() > 1) {
            Rng og{(seed * 0x9E3779B97F4A7C15ULL) ^ 0xBF58476D1CE4E5B9ULL};
            if (!og.s) og.s = 1ULL;
            for (int z = 0; z < 9; z++) og.next();
            vector<pair<double, size_t>> perm(items.size());
            const double span = min<double>((double)items.size(), 64.0);
            for (size_t i = 0; i < items.size(); i++) {
                perm[i] = {(double)i * (0.85 + 0.30 * og.f()) + span * og.f(), i};
            }
            sort(perm.begin(), perm.end());
            vector<WorkItem> reord;
            reord.reserve(items.size());
            for (const auto& pr : perm) reord.push_back(move(items[pr.second]));
            items = move(reord);
        }

        vector<int> deep_cnt(items.size(), 0);
        auto shared_fixed = [&](size_t a, size_t b) -> int {
            int sh = 0;
            for (const B& xa : items[a].fixed_cl)
                for (const B& xb : items[b].fixed_cl)
                    if (xa == xb) { sh++; break; }
            return sh;
        };

        // Multi-fidelity loop: interleave bounded probes of fresh fixed choices with diverse, capped deep batches.
        while (!done.load() && now() < tend) {
            const double rem_t = tend - now();
            if (next_unprobed < items.size()) {
                const double p_dur = (deep_round == 0)
                    ? min(45.0, max(5.0, rem_t * g_PROBE_FRAC))
                    : min(25.0, max(5.0, rem_t * 0.25));
                const double probe_end = min(tend, now() + p_dur);
                atomic<size_t> cursor(next_unprobed);
                #pragma omp parallel num_threads(th)
                {
                    while (!done.load(memory_order_relaxed) && now() < probe_end) {
                        size_t idx = cursor.fetch_add(1, memory_order_relaxed);
                        if (idx >= items.size()) break;
                        anneal_item(items[idx], LS, use_seed_lists, g_PPOP, g_PEPOCHS, g_PREP, g_PRSTEPS,
                                    false, false, 1, seed * 131ULL + (u)idx + 1ULL, probe_end);
                        maybe_report(false);
                    }
                }
                next_unprobed = min(items.size(), cursor.load());
            }
            if (done.load() || now() >= tend) break;

            // Rank probed choices fairly (penalizing prior deep runs) and pick a diverse batch.
            vector<size_t> cands;
            for (size_t i = 0; i < items.size(); i++) if (items[i].probed) cands.push_back(i);
            if (cands.empty()) {
                for (size_t i = 0; i < min<size_t>(items.size(), (size_t)g_TOP_DEEP); i++) cands.push_back(i);
            } else {
                sort(cands.begin(), cands.end(), [&](size_t a, size_t b) {
                    return (items[a].probe_best - 1.5 * (double)deep_cnt[a]) >
                           (items[b].probe_best - 1.5 * (double)deep_cnt[b]);
                });
                const size_t cand_lim = min(cands.size(), (size_t)max(64, g_TOP_DEEP * 6));
                cands.resize(cand_lim);
            }

            const size_t n_deep = min<size_t>(cands.size(), min<size_t>((size_t)g_TOP_DEEP, (size_t)max(4, th * 2)));
            vector<size_t> picked;
            picked.reserve(n_deep);
            vector<uint8_t> used(cands.size(), 0);
            for (size_t p = 0; p < n_deep; p++) {
                size_t best_j = 0;
                double best_v = -1e18;
                for (size_t j = 0; j < cands.size(); j++) {
                    if (used[j]) continue;
                    const size_t idx = cands[j];
                    double v = items[idx].probe_best - 1.5 * (double)deep_cnt[idx];
                    int max_sh = 0;
                    for (size_t q : picked) max_sh = max(max_sh, shared_fixed(idx, q));
                    const int nf = max(1, (int)items[idx].fixed_cl.size());
                    if (max_sh > nf / 2) v -= 2.5 * (double)(max_sh - nf / 2) / (double)nf;
                    if (v > best_v) { best_v = v; best_j = j; }
                }
                used[best_j] = 1;
                picked.push_back(cands[best_j]);
            }

            const int base_drep = max(200, (g_DREP + 2) / 3);
            deep_round++;

            atomic<size_t> dcur(0);
            #pragma omp parallel num_threads(th)
            {
                while (!done.load(memory_order_relaxed) && now() < tend) {
                    size_t pos = dcur.fetch_add(1, memory_order_relaxed);
                    if (pos >= picked.size()) break;
                    size_t idx = picked[pos];
                    const int rep_now = (deep_cnt[idx] == 0) ? base_drep : min(g_DREP, base_drep + base_drep / 2);
                    anneal_item(items[idx], LS, use_seed_lists, g_DPOP, g_DEPOCHS, rep_now, g_DRSTEPS,
                                true, false, 1, seed * 1009ULL + (u)(deep_round * 10007 + (int)idx), tend);
                    deep_cnt[idx]++;
                    maybe_report(false);
                }
            }
        }
    }

    if (!done.load()) {
        maybe_report(true);
        return 1;
    }
    return 0;
}
