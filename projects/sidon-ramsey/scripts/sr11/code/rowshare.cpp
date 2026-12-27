// rowshare.cpp -- a third program for the leaves of the top shape 3x14 + 8x13 of [146]: one search for all leaves of a row at once. It shares no code with
// the solver of the run (it reads the list of 13-sets and the rulers with 14 marks, and makes the tasks, rows and leaves itself).
// A row is (A, B), two disjoint Sidon 14-sets; its leaves are the later 14-sets C disjoint from both. The production rule searches every leaf on its
// own (classes of 13 in the order of cost, the next one costs at most weight left / classes left). Here the search runs once per row over the 13-sets
// inside the 118 points that A and B leave, and every node carries the set of leaves C for which it is a node of that leaf search: C is disjoint
// from every chosen class, and C is cheap enough for every cap. N[k] = classes chosen at level k summed over the leaves (must equal the production
// program: "classes chosen by level"), D[k] = nodes of the shared search. When seven classes are chosen, the 13 points left are tested themselves: a Sidon
// set there is a split ("SPLIT FOUND"). A leaf whose cap passes the list limit K is counted as handed over (the solver gives it to its general solver).
// It was written to save time by sharing (2.5 to 3.4 times fewer nodes, but five times slower than the packed kernel), and is kept as a check.
// usage: rowshare rulers.txt list.bin K LIMIT TASK MOD REM [MAXROWS [FIRSTROW]]      cold rows (cheapest leaf dearer than LIMIT) r of the task with r % MOD == REM
//        LIMIT < 0: hot rows (cheapest leaf at most -LIMIT)
//        rowshare rulers.txt list.bin K leaves FILE                                   the leaves of a file, for planted splits (see leafFile)
#include <bits/stdc++.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std; typedef uint64_t u;
static const int n = 146, U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
struct M3 { u a, b, c; }; struct E { int span; M3 m; int cost; };
static inline bool meets(const M3& x, const M3& y) { return (x.a & y.a) | (x.b & y.b) | (x.c & y.c); }
static inline void put(M3& m, int p) { (p < 64 ? m.a : p < 128 ? m.b : m.c) |= 1ull << (p & 63); }
static inline bool has(const M3& m, int p) { return (p < 64 ? m.a >> p : p < 128 ? m.b >> (p - 64) : m.c >> (p - 128)) & 1; }
static const u HM = (1ull << 54) - 1;          // 118 points: 64 + 54; the cost sits above bit 54 of the high word
static int K; static long long N[10], D[10], handed, handedNodes, tests, found, lists, listin, listout;
struct Block { int m; int W[512]; __m512i col[128]; int cnt[1200]; int wbase; } ;          // up to 512 leaves, dearest weight left first
static __m512i PM[513];
struct List { vector<u> lo, hi; vector<__m512i> d; size_t n = 0, from = 0; int upto = 0; } ;
static List L[9]; static Block B; static u sLo[9], sHi[9]; static __m512i Al[9]; static size_t pos_[9];
static vector<u> Rlo, Rhi; static size_t Rn;          // the row's list, sorted by cost
static inline size_t upper(const u* hi, size_t a, size_t z, int c) { while (a < z) { size_t m = (a + z) / 2; if ((int)(hi[m] >> 54) <= c) a = m + 1; else z = m; } return a; }
static u bl[512], bh[512]; static int back_[128]; static long long lastSidon;          // the leaves of the block as bits of the row; point of [146] behind each bit
// seven classes are chosen: are the 13 points that are left of leaf b a Sidon set? Tested on the points themselves, not by the list
static bool restSidon(int b) {
    u lo = ~0ull & ~bl[b], hi = HM & ~bh[b]; for (int k = 1; k <= 7; k++) { lo &= ~sLo[k]; hi &= ~sHi[k]; }
    int p[128], m = 0; for (u f = lo; f; f &= f - 1) p[m++] = back_[__builtin_ctzll(f)]; for (u f = hi; f; f &= f - 1) p[m++] = back_[64 + __builtin_ctzll(f)];
    if (m != 13) { printf("ERROR: %d points left instead of 13\n", m); exit(5); }
    bitset<256> d; for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { const int e = abs(p[j] - p[i]); if (d[e]) return false; d[e] = 1; } return true;
}
static inline void need(List& l, size_t k) { if (l.lo.size() < k + 64) { size_t s = max(k + 64, l.lo.size() * 2); l.lo.resize(s); l.hi.resize(s); l.d.resize(s); } }
static inline int prefix(int T) { int q = T - B.wbase; return q <= 0 ? B.m : q >= 1200 ? 0 : B.cnt[q]; }          // leaves of the block with weight left >= T
// list k (k classes chosen) is filled from list k-1 up to cost c
static void fill(int k, int c) {
    List& l = L[k]; if (l.upto >= c) return; lists++;
    const __m512i vl = _mm512_set1_epi64((long long)sLo[k]), vh = _mm512_set1_epi64((long long)sHi[k]);
    if (k == 1) {
        size_t e = upper(Rhi.data(), l.from, Rn, c); listin += e - l.from;
        for (size_t j = l.from; j < e; j += 8) {
            const __m512i a = _mm512_loadu_si512(&Rlo[j]), b = _mm512_loadu_si512(&Rhi[j]); __mmask8 g = _mm512_testn_epi64_mask(_mm512_or_si512(_mm512_and_si512(a, vl), _mm512_and_si512(b, vh)), _mm512_set1_epi64(-1));
            if (e - j < 8) g &= (1u << (e - j)) - 1;
            while (g) { int q = __builtin_ctz(g); g &= g - 1; u x = Rlo[j + q], y = Rhi[j + q]; __m512i o = _mm512_setzero_si512(); for (u f = x; f; f &= f - 1) o = _mm512_or_si512(o, B.col[__builtin_ctzll(f)]); for (u f = y & HM; f; f &= f - 1) o = _mm512_or_si512(o, B.col[64 + __builtin_ctzll(f)]);
                const __m512i d = _mm512_andnot_si512(o, Al[1]); if (_mm512_test_epi64_mask(d, d)) { need(l, l.n); l.lo[l.n] = x; l.hi[l.n] = y; l.d[l.n] = d; l.n++; listout++; } }
        }
        l.from = e;
    } else {
        fill(k - 1, c); List& p = L[k - 1]; size_t e = upper(p.hi.data(), l.from, p.n, c); listin += e - l.from; need(l, l.n + (e - l.from)); const __m512i al = Al[k];
        for (size_t j = l.from; j < e; j += 8) {
            const __m512i a = _mm512_loadu_si512(&p.lo[j]), b = _mm512_loadu_si512(&p.hi[j]); __mmask8 g = _mm512_testn_epi64_mask(_mm512_or_si512(_mm512_and_si512(a, vl), _mm512_and_si512(b, vh)), _mm512_set1_epi64(-1));
            if (e - j < 8) g &= (1u << (e - j)) - 1;
            while (g) { int q = __builtin_ctz(g); g &= g - 1; const __m512i d = _mm512_and_si512(p.d[j + q], al); if (_mm512_test_epi64_mask(d, d)) { l.lo[l.n] = p.lo[j + q]; l.hi[l.n] = p.hi[j + q]; l.d[l.n] = d; l.n++; listout++; } }
        }
        l.from = e;
    }
    l.upto = c;
}
static inline int popc(__m512i x) { return (int)_mm512_reduce_add_epi64(_mm512_popcnt_epi64(x)); }
static inline int first(__m512i x) { __mmask8 g = _mm512_test_epi64_mask(x, x); int q = __builtin_ctz(g); alignas(64) u w[8]; _mm512_store_si512(w, x); return q * 64 + __builtin_ctzll(w[q]); }
static void go(int k, __m512i al, int sum) {          // k classes chosen (k >= 1), leaves al alive, their cost sum
    const int r = 8 - k; __m512i h = _mm512_and_si512(al, PM[prefix(sum + r * (K + 1))]);          // leaves whose cap passes the list: given to the general solver
    if (_mm512_test_epi64_mask(h, h)) { handed += popc(h); handedNodes++; al = _mm512_andnot_si512(h, al); if (!_mm512_test_epi64_mask(al, al)) return; }
    if (r == 1) { tests += popc(al); alignas(64) u z[8]; _mm512_store_si512(z, al);
        for (int j = 0; j < 8; j++) for (u f = z[j]; f; f &= f - 1) if (restSidon(64 * j + __builtin_ctzll(f))) { lastSidon++; printf("SPLIT FOUND: leaf %d of a block, the 13 points left are a Sidon set\n", 64 * j + __builtin_ctzll(f)); fflush(stdout); } return; }
    Al[k] = al; const int cap = (B.W[first(al)] - sum) / r; List& l = L[k]; l.n = 0; l.upto = 0; l.from = k == 1 ? pos_[1] : pos_[k]; fill(k, cap);
    for (size_t i = 0; i < l.n; i++) {
        const int c = (int)(l.hi[i] >> 54); if (c > cap) break;
        const __m512i a2 = _mm512_and_si512(l.d[i], PM[prefix(sum + r * c)]); if (!_mm512_test_epi64_mask(a2, a2)) continue;
        N[k + 1] += popc(a2); D[k + 1]++; sLo[k + 1] = l.lo[i]; sHi[k + 1] = l.hi[i] & HM; pos_[k + 1] = i + 1; go(k + 1, a2, sum + c); Al[k] = al;
    }
}
static long long blocks;
// one row: the leaves cl, ch (their own set as bits of the row) with weight left cw, dearest first; the row's list is in Rlo, Rhi
static void searchRow(const vector<u>& cl, const vector<u>& ch, const vector<int>& cw, int Wmax) {
    for (size_t i = 0; i < Rn; i++) {
        const int c = (int)(Rhi[i] >> 54); if (8 * c > Wmax) break; const u slo = Rlo[i], shi = Rhi[i] & HM; sLo[1] = slo; sHi[1] = shi; pos_[1] = i + 1;
        size_t j = 0; while (j < cw.size() && cw[j] >= 8 * c) {          // blocks of up to 512 leaves that avoid the first class
            B.m = 0; for (auto& x : B.col) x = _mm512_setzero_si512(); alignas(64) u colw[128][8]; memset(colw, 0, sizeof colw);
            for (; j < cw.size() && cw[j] >= 8 * c && B.m < 512; j++) if (!((cl[j] & slo) | (ch[j] & shi))) { const int b = B.m++; B.W[b] = cw[j]; bl[b] = cl[j]; bh[b] = ch[j]; for (u f = cl[j]; f; f &= f - 1) colw[__builtin_ctzll(f)][b >> 6] |= 1ull << (b & 63); for (u f = ch[j]; f; f &= f - 1) colw[64 + __builtin_ctzll(f)][b >> 6] |= 1ull << (b & 63); }
            if (!B.m) break; blocks++; for (int p = 0; p < 128; p++) B.col[p] = _mm512_load_si512(colw[p]);
            B.wbase = B.W[B.m - 1]; { int b = B.m; for (int T = 0; T < 1200; T++) { while (b > 0 && B.W[b - 1] < B.wbase + T) b--; B.cnt[T] = b; } }
            N[1] += B.m; D[1]++; go(1, PM[B.m], c);
        }
    }
}
// leaf file mode: rowshare rulers.txt list.bin K leaves FILE: every line "id 8 13 .. | points" is a leaf of 104 points; the row is the leaf with every third of the
// other 42 points, which stand for the leaf's own set. For planted splits: a leaf that has one must give a line SPLIT FOUND
static int leafFile(const char* bf, const char* file, const int* w) {
    int fd = open(bf, O_RDONLY); size_t len = lseek(fd, 0, SEEK_END); const unsigned char* img = (const unsigned char*)mmap(0, len, PROT_READ, MAP_SHARED, fd, 0); const size_t nrec = (len - 16) / 16;
    ifstream f(file); string l; int leaves = 0, withSplit = 0;
    while (getline(f, l)) {
        size_t bar = l.find('|'); if (l.empty() || l[0] == '#' || bar == string::npos) continue;
        const int id = atoi(l.c_str()); istringstream is(l.substr(bar + 1)); bool in[256] = {0}; int x, m = 0, W = 0; while (is >> x) { in[x] = true; m++; W += w[x]; }
        if (m != 104) { printf("leaf %d has %d points\n", id, m); return 3; }
        bool own[256] = {0}; int q = 0; for (int p = 1; p <= n; p++) if (!in[p]) { if (q % 3 == 2) own[p] = true; q++; }
        int idx[256]; memset(idx, -1, sizeof idx); q = 0; for (int p = 1; p <= n; p++) if (in[p] || own[p]) { back_[q] = p; idx[p] = q++; }
        if (q != 118) { printf("leaf %d: row of %d points\n", id, q); return 3; }
        vector<pair<u, u>> raw;
        for (size_t r = 0; r < nrec; r++) {
            const unsigned char* z = img + 16 + r * 16; const int c = z[0] | z[1] << 8; if (c > K) continue; u lo = 0, hi = 0; bool ok = true;
            for (int j = 0; j < 13; j++) { int y = idx[z[2 + j]]; if (y < 0) { ok = false; break; } if (y < 64) lo |= 1ull << y; else hi |= 1ull << (y - 64); }
            if (ok) raw.push_back({hi | (u)c << 54, lo});
        }
        sort(raw.begin(), raw.end()); Rn = raw.size(); Rlo.assign(Rn + 16, 0); Rhi.assign(Rn + 16, 0); for (size_t j = 0; j < Rn; j++) { Rhi[j] = raw[j].first; Rlo[j] = raw[j].second; }
        vector<u> cl(1, 0), ch(1, 0); vector<int> cw(1, W); for (int p = 1; p <= n; p++) if (own[p]) { int y = idx[p]; if (y < 64) cl[0] |= 1ull << y; else ch[0] |= 1ull << (y - 64); }
        memset(N, 0, sizeof N); memset(D, 0, sizeof D); handed = tests = lastSidon = blocks = 0; clock_t c0 = clock(); searchRow(cl, ch, cw, W); leaves++; withSplit += lastSidon > 0;
        printf("leaf %d cap %d: chosen", id, W / 8); long long sn = 0; for (int k = 1; k < 9; k++) { printf(" %lld", N[k]); sn += N[k]; }
        printf("  sum %lld, handed over %lld, last tests %lld, splits %lld, %.0f s\n", sn, handed, tests, lastSidon, double(clock() - c0) / CLOCKS_PER_SEC); fflush(stdout);
    }
    printf("%d leaves, %d with a split\n", leaves, withSplit); return 0;
}
int main(int ac, char** av) {
    const char* rf = av[1]; const char* bf = av[2]; K = atoi(av[3]); const bool leafMode = ac > 5 && !strcmp(av[4], "leaves"); if (!leafMode && ac < 8) return 2;
    const int LIM = leafMode ? 0 : atoi(av[4]), t = leafMode ? 0 : atoi(av[5]), MOD = leafMode ? 1 : atoi(av[6]), REM = leafMode ? 0 : atoi(av[7]), maxr = ac > 8 ? atoi(av[8]) : 1 << 30, r0 = ac > 9 ? atoi(av[9]) : 0;
    int w[n + 1], WT = 0; w[0] = 0; const int half = (n - 1) / 2; for (int x = 1; x <= n; x++) { w[x] = U42[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)]; WT += w[x]; }
    for (int q = 0; q <= 512; q++) { alignas(64) u z[8]; for (int j = 0; j < 8; j++) { int b = min(64, max(0, q - 64 * j)); z[j] = b == 64 ? ~0ull : (1ull << b) - 1; } PM[q] = _mm512_load_si512(z); }
    if (leafMode) return leafFile(bf, av[5], w);
    vector<E> S; { FILE* fp = fopen(rf, "r"); char line[4096]; while (fgets(line, sizeof line, fp)) { vector<int> v; char *p = line, *q; for (;;) { long x = strtol(p, &q, 10); if (q == p) break; v.push_back((int)x); p = q; } if (v.size() != 14) continue; int lo = v[0]; for (int& x : v) x -= lo; if (v.back() > n - 1) continue;
        for (int off = 1; off <= n - v.back(); off++) { E e; e.span = v.back(); e.m = {0, 0, 0}; e.cost = 0; for (int x : v) { put(e.m, x + off); e.cost += w[x + off]; } S.push_back(e); } } fclose(fp); }
    sort(S.begin(), S.end(), [](const E& x, const E& y) { return x.span != y.span ? x.span < y.span : x.m.c != y.m.c ? x.m.c < y.m.c : x.m.b != y.m.b ? x.m.b < y.m.b : x.m.a < y.m.a; });
    vector<int> task; for (int i = 0; i < (int)S.size(); i++) { if (S[i].span * 3 > 3 * (n - 1) - 6) break; M3 r = {0, 0, 0}, m = S[i].m; for (int p = 1; p <= n; p++) if (has(m, p)) put(r, n + 1 - p); if (r.c != m.c ? r.c < m.c : r.b != m.b ? r.b < m.b : r.a < m.a) continue; task.push_back(i); }
    const int ia = task[t]; const E A = S[ia]; vector<int> P; for (int x = ia + 1; x < (int)S.size(); x++) if (!meets(S[x].m, A.m)) P.push_back(x);
    // the solver numbers only the rows whose set is disjoint from at least one other later set of the task (found 26 December, 16:16Z, by a difference in task 33119)
    { vector<int> Q; for (size_t i = 0; i < P.size(); i++) { bool ok = false; for (size_t j = 0; j < P.size() && !ok; j++) ok = j != i && !meets(S[P[i]].m, S[P[j]].m); if (ok) Q.push_back(P[i]); } P.swap(Q); }
    int fd = open(bf, O_RDONLY); size_t len = lseek(fd, 0, SEEK_END); const unsigned char* img = (const unsigned char*)mmap(0, len, PROT_READ, MAP_SHARED, fd, 0); const size_t nrec = (len - 16) / 16;
    // the sets of the list that avoid A
    vector<array<unsigned char, 16>> LA; { bool ina[256] = {0}; for (int p = 1; p <= n; p++) ina[p] = has(A.m, p); for (size_t q = 0; q < nrec; q++) { const unsigned char* r = img + 16 + q * 16; if ((r[0] | r[1] << 8) > K) continue; bool ok = true; for (int j = 0; j < 13; j++) ok &= !ina[r[2 + j]]; if (ok) { array<unsigned char, 16> z; memcpy(z.data(), r, 16); LA.push_back(z); } } }
    fprintf(stderr, "task %d: cost %d, %zu later sets avoid it, %zu listed 13-sets avoid it\n", t, A.cost, P.size(), LA.size());
    int done = 0; long long leaves = 0; double tl = 0, ts = 0;
    for (size_t r = r0; r < P.size() && done < maxr; r++) {
        if ((int)(r % MOD) != REM) continue; const E& Bs = S[P[r]]; vector<pair<int, int>> C; for (size_t k = r + 1; k < P.size(); k++) if (!meets(S[P[k]].m, Bs.m)) C.push_back({S[P[k]].cost, P[k]});
        if (C.empty()) continue; sort(C.begin(), C.end()); const int base = A.cost + Bs.cost, best = base + C[0].first; if (LIM >= 0 ? best <= LIM : best > -LIM) continue; done++; leaves += C.size();
        clock_t c0 = clock(); int idx[256]; memset(idx, -1, sizeof idx); int q = 0; for (int p = 1; p <= n; p++) if (!has(A.m, p) && !has(Bs.m, p)) { back_[q] = p; idx[p] = q++; }
        const int Wmax = WT - best; vector<pair<u, u>> raw; for (auto& z : LA) { const int c = z[0] | z[1] << 8; u lo = 0, hi = 0; bool ok = true; for (int j = 0; j < 13; j++) { int y = idx[z[2 + j]]; if (y < 0) { ok = false; break; } if (y < 64) lo |= 1ull << y; else hi |= 1ull << (y - 64); } if (ok) raw.push_back({hi | (u)c << 54, lo}); }
        sort(raw.begin(), raw.end()); Rn = raw.size(); Rlo.assign(Rn + 16, 0); Rhi.assign(Rn + 16, 0); for (size_t j = 0; j < Rn; j++) { Rhi[j] = raw[j].first; Rlo[j] = raw[j].second; }
        vector<u> cl(C.size()), ch(C.size()); vector<int> cw(C.size()); for (size_t j = 0; j < C.size(); j++) { u lo = 0, hi = 0; for (int p = 1; p <= n; p++) if (has(S[C[j].second].m, p)) { int y = idx[p]; if (y < 64) lo |= 1ull << y; else hi |= 1ull << (y - 64); } cl[j] = lo; ch[j] = hi; cw[j] = WT - base - C[j].first; }
        clock_t c1 = clock(); tl += double(c1 - c0) / CLOCKS_PER_SEC;
        searchRow(cl, ch, cw, Wmax);
        ts += double(clock() - c1) / CLOCKS_PER_SEC;
        if (done <= 3) fprintf(stderr, " row %zu: %zu leaves, best cap %d, list %zu sets; so far lists %.1f s, search %.1f s\n", r, C.size(), Wmax / 8, Rn, tl, ts);
    }
    long long sn = 0, sd = 0; for (int k = 1; k < 9; k++) { sn += N[k]; sd += D[k]; }
    printf("task %d rows %d leaves %lld blocks %lld | lists %.1f s search %.1f s\n N by level:", t, done, leaves, blocks, tl, ts); for (int k = 1; k < 9; k++) printf(" %lld", N[k]); printf("  sum %lld, handed %lld\n D by level:", sn, handed); for (int k = 1; k < 9; k++) printf(" %lld", D[k]);
    printf("  sum %lld, handed nodes %lld\n N/D:", sd, handedNodes); for (int k = 1; k < 9; k++) printf(" %.2f", D[k] ? double(N[k]) / D[k] : 0.0); printf("  all %.2f\n lists made %lld, entries read %lld, kept %lld; last tests %lld, of them with a Sidon set left %lld; search ns per node of the leaves %.2f, per shared node %.1f\n", double(sn) / sd, lists, listin, listout, tests, lastSidon, 1e9 * ts / sn, 1e9 * ts / sd);
}
