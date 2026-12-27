// samp21.cpp RULERS OUT SEED: leaves of the top shape (3x14 + 8x13) of [146] for the second opinion of plan section 6.4.
//   caps 502 and more: every leaf; caps 490 to 501: PER leaves of each cap, uniform among all leaves of that cap (all of them lie in hot rows);
//   lower caps: uniform among the leaves of a random sample of rows (every row of the shape has the same chance).
// sets: all Sidon 14-sets in [146] in the order (span, mask); tasks: sets not larger than their mirror image, span*3 <= 3*(n-1)-6;
// rows of a task: the later sets disjoint from it, numbered 0, 1, ..; leaves of a row: the later sets disjoint from both.
// hot row: cost(task) + cost(row) + cost of the cheapest partner <= LIMIT. Output per hot row: task, row number, leaves, leaves per cap band.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <algorithm>
#include <map>
#include <omp.h>
#include <random>
#include <mutex>
typedef unsigned __int128 u128;
struct S3 { uint64_t a, b, c; };
static const int n = 146;
static const int U[42] = {100, 97, 92, 89, 84, 80, 75, 72, 68, 64, 60, 57, 54, 52, 48, 45, 42, 39, 37, 34, 31, 29, 27, 25, 24, 22, 19, 17, 16, 14, 12, 10, 8, 7, 5, 4, 3, 3, 2, 1, 0, 0};
int main(int argc, char** argv) {
    const char* f = argv[1]; const char* outf = argv[2]; unsigned long seed = atol(argv[3]); const int LIMIT = 1644;
    int w[n + 1], WT = 0; w[0] = 0; int half = (n - 1) / 2;
    for (int x = 1; x <= n; x++) { w[x] = U[(int)floor(std::min(x - 1, n - x) * 40.0 / half + 0.5)]; WT += w[x]; }
    struct E { int span; S3 m; int cost; };
    std::vector<E> S; FILE* fp = fopen(f, "r"); char line[4096];
    while (fgets(line, sizeof line, fp)) {
        std::vector<int> v; char* p = line; char* q; for (;;) { long x = strtol(p, &q, 10); if (q == p) break; v.push_back((int)x); p = q; }
        if (v.size() != 14) continue; int lo = v[0]; for (int& x : v) x -= lo; if (v.back() > n - 1) continue;
        for (int off = 1; off <= n - v.back(); off++) { E e; e.span = v.back(); e.m = {0, 0, 0}; e.cost = 0;
            for (int x : v) { int y = x + off; (y < 64 ? e.m.a : y < 128 ? e.m.b : e.m.c) |= 1ull << (y & 63); e.cost += w[y]; } S.push_back(e); } }
    fclose(fp);
    auto less = [](const E& x, const E& y) { if (x.span != y.span) return x.span < y.span; if (x.m.c != y.m.c) return x.m.c < y.m.c; if (x.m.b != y.m.b) return x.m.b < y.m.b; return x.m.a < y.m.a; };
    std::sort(S.begin(), S.end(), less); int N = S.size();
    auto refl = [&](const S3& m) { S3 r = {0, 0, 0}; for (int p = 1; p <= n; p++) { bool on = (p < 64 ? m.a >> p : p < 128 ? m.b >> (p - 64) : m.c >> (p - 128)) & 1; if (on) { int y = n + 1 - p; (y < 64 ? r.a : y < 128 ? r.b : r.c) |= 1ull << (y & 63); } } return r; };
    std::vector<int> task;
    for (int i = 0; i < N; i++) { if (S[i].span * 3 > 3 * (n - 1) - 6) break; S3 r = refl(S[i].m), m = S[i].m; bool lt = r.c != m.c ? r.c < m.c : r.b != m.b ? r.b < m.b : r.a < m.a; if (lt) continue; task.push_back(i); }
    int cmin = 1 << 30; for (auto& e : S) cmin = std::min(cmin, e.cost);
    fprintf(stderr, "sets %d tasks %zu least cost %d total weight %d\n", N, task.size(), cmin, WT);
    // one pass over a set of rows: fn(task index, row number) says whether the row is taken; every leaf goes to the reservoir of its cap
    struct Leaf { int t, r, a, b, c; };
    struct Res { long seen = 0; std::vector<Leaf> v; };
    const int CM = 700; std::vector<Res> hot(CM), cold(CM); std::mutex mu; std::mt19937_64 G(seed);
    auto per = [](int cap) { return cap >= 502 ? 1 << 20 : cap >= 470 ? 20 : cap >= 440 ? 8 : 3; };
    auto scan = [&](const std::vector<int>& ts, bool hotOnly, double p, std::vector<Res>& R, long& rows) {
        std::vector<unsigned long> seeds; for (size_t q = 0; q < ts.size(); q++) seeds.push_back(G());
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t q = 0; q < ts.size(); q++) {
            int t = ts[q], i = task[t]; S3 A = S[i].m; if (hotOnly && S[i].cost + 2 * cmin > LIMIT) continue; std::mt19937_64 g(seeds[q]); std::uniform_real_distribution<double> u01(0, 1);
            std::vector<int> P; for (int x = i + 1; x < N; x++) if (!((S[x].m.a & A.a) | (S[x].m.b & A.b) | (S[x].m.c & A.c))) P.push_back(x);
            size_t M = P.size(); std::vector<Res> L(CM); long nr = 0;
            for (size_t r = 0; r < M; r++) {
                if (!hotOnly && u01(g) >= p) continue;
                const E& B = S[P[r]]; int base = S[i].cost + B.cost; if (hotOnly && base + cmin > LIMIT) continue;
                int best = 1 << 30; std::vector<int> K; for (size_t k = r + 1; k < M; k++) { const E& C = S[P[k]]; if (!((C.m.a & B.m.a) | (C.m.b & B.m.b) | (C.m.c & B.m.c))) { K.push_back(P[k]); best = std::min(best, C.cost); } }
                bool isHot = base + (K.empty() ? 1 << 20 : best) <= LIMIT; if (hotOnly && !isHot) continue; nr++;
                for (int k : K) { int cap = (WT - base - S[k].cost) / 8; if (hotOnly ? cap < 490 : cap >= 490) continue; Res& Z = L[cap]; Z.seen++; int m = per(cap);
                    if ((int)Z.v.size() < m) Z.v.push_back({t, (int)r, i, P[r], k}); else { long j = g() % Z.seen; if (j < m) Z.v[j] = {t, (int)r, i, P[r], k}; } }
            }
            std::lock_guard<std::mutex> l(mu); rows += nr;
            for (int c = 0; c < CM; c++) if (L[c].seen) { Res& Z = R[c]; int m = per(c);          // merge of two reservoirs: draw from both in proportion to what they have seen
                std::vector<Leaf> a = Z.v, b = L[c].v, o; long na = Z.seen, nb = L[c].seen; std::shuffle(a.begin(), a.end(), g); std::shuffle(b.begin(), b.end(), g);
                while ((int)o.size() < m && (na > 0 || nb > 0)) { bool fromA = (long)(g() % (unsigned long)(na + nb)) < na; std::vector<Leaf>& W1 = fromA ? a : b; if (W1.empty()) { fromA ? na = 0 : nb = 0; continue; } o.push_back(W1.back()); W1.pop_back(); (fromA ? na : nb)--; }
                Z.v = o; Z.seen += L[c].seen; }
        }
    };
    std::vector<int> all(task.size()); for (size_t q = 0; q < all.size(); q++) all[q] = q;
    long hr = 0, cr = 0; scan(all, true, 1, hot, hr);
    std::vector<int> some = all; std::shuffle(some.begin(), some.end(), G); some.resize(20000); scan(some, false, 0.006, cold, cr);
    FILE* o = fopen(outf, "w"); long n1 = 0, tot = 0; std::vector<std::pair<int, Leaf>> O;
    for (int c = CM - 1; c >= 0; c--) { for (auto& l : hot[c].v) O.push_back({c, l}); for (auto& l : cold[c].v) O.push_back({c, l}); if (hot[c].seen + cold[c].seen) printf("cap %d: seen %ld, taken %zu\n", c, hot[c].seen + cold[c].seen, hot[c].v.size() + cold[c].v.size()); }
    for (auto& x : O) { const Leaf& l = x.second; S3 U = {S[l.a].m.a | S[l.b].m.a | S[l.c].m.a, S[l.a].m.b | S[l.b].m.b | S[l.c].m.b, S[l.a].m.c | S[l.b].m.c | S[l.c].m.c};
        fprintf(o, "c%d_t%d_r%d_%ld 8 13 13 13 13 13 13 13 13 |", x.first, l.t, l.r, ++n1); int np = 0; for (int p = 1; p <= n; p++) { bool on = (p < 64 ? U.a >> p : p < 128 ? U.b >> (p - 64) : U.c >> (p - 128)) & 1; if (!on) { fprintf(o, " %d", p); np++; } } fprintf(o, "\n"); if (np != 104) { printf("BAD LEAF\n"); return 1; } }
    fclose(o); printf("hot rows %ld, sampled rows %ld, leaves written %ld\n", hr, cr, n1); (void)tot;
}
