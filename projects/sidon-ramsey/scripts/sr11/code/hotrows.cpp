// hotrows.cpp: the hot rows of the top shape (3x14 + 8x13) of [146], counted on their own (nothing of the solver is used).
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
typedef unsigned __int128 u128;
struct S3 { uint64_t a, b, c; };
static const int n = 146;
static const int U[42] = {100, 97, 92, 89, 84, 80, 75, 72, 68, 64, 60, 57, 54, 52, 48, 45, 42, 39, 37, 34, 31, 29, 27, 25, 24, 22, 19, 17, 16, 14, 12, 10, 8, 7, 5, 4, 3, 3, 2, 1, 0, 0};
int main(int argc, char** argv) {
    const char* f = argv[1]; int LIMIT = atoi(argv[2]), t0 = atoi(argv[3]), t1 = atoi(argv[4]);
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
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = t0; t < std::min<int>(t1, task.size()); t++) {
        int i = task[t]; S3 A = S[i].m; if (S[i].cost + 2 * cmin > LIMIT) continue;
        std::vector<int> P; for (int x = i + 1; x < N; x++) if (!((S[x].m.a & A.a) | (S[x].m.b & A.b) | (S[x].m.c & A.c))) P.push_back(x);
        size_t M = P.size(); std::vector<uint64_t> pa(M), pb(M), pc(M); std::vector<int> co(M); for (size_t k = 0; k < M; k++) { pa[k] = S[P[k]].m.a; pb[k] = S[P[k]].m.b; pc[k] = S[P[k]].m.c; co[k] = S[P[k]].cost; }
        std::vector<int> suf(M + 1, 1 << 30); for (size_t k = M; k-- > 0;) suf[k] = std::min(suf[k + 1], co[k]);
        std::vector<uint32_t> hist(700);
        for (size_t r = 0; r < M; r++) {
            int base = S[i].cost + co[r]; if (base + suf[r + 1] > LIMIT) continue;
            uint64_t a = pa[r], b = pb[r], c = pc[r]; int best = 1 << 30; for (size_t k = r + 1; k < M; k++) { bool ok = !((pa[k] & a) | (pb[k] & b) | (pc[k] & c)); int v = ok ? co[k] : 1 << 30; best = v < best ? v : best; }
            if (base + best > LIMIT) continue;
            std::fill(hist.begin(), hist.end(), 0); long L = 0;
            for (size_t k = r + 1; k < M; k++) if (!((pa[k] & a) | (pb[k] & b) | (pc[k] & c))) { hist[(WT - base - co[k]) / 8]++; L++; }
            char buf[4096]; int o = snprintf(buf, sizeof buf, "%d %zu %ld", t, r, L); for (int q = 440; q < 700; q++) if (hist[q]) o += snprintf(buf + o, sizeof buf - o, " %d:%u", q, hist[q]);
            #pragma omp critical
            puts(buf);
        }
    }
}
