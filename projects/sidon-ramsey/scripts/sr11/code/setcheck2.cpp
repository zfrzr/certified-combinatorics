// setcheck2.cpp: all Sidon K-subsets of [n] of cost at most C, written only for this check; it shares no code with cat_sets_p.cpp or capsid3.cpp.
// setcheck.cpp with a second bound. Points are placed from left to right at absolute positions. `used` holds the differences that occur, `forb` the positions behind the
// last point that would repeat one (for every new point x the positions x + d, d a difference that occurs then; proof in rulcheck2.cpp). A node with r missing points
// is dropped if its cost plus one of these two numbers is above C: (1) the weights of the r cheapest free positions behind the last point; (2) M[r][x], x the last point:
// no Sidon set with r points, all behind x, costs less. M is found by the same search for r = 2, 3, .. first: M[r][x] is the least cost of such a set if it is at most
// the limit of that search, and the limit + 1 otherwise. The missing points are such a set, so nothing of cost at most C is lost.
// Output as in rulcheck3.cpp: "cost count hash hash" for every cost.    usage: setcheck2 K n C threads OUT [SECONDS: time for the search at each r, default 4]
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
typedef uint64_t W; struct Set { W v[3]; };
static int K, n, C, T, weight[300], M[16][300]; static std::vector<int> cheap;          // the positions by weight, cheapest first
static inline bool has(const Set& s, int p) { return s.v[p >> 6] >> (p & 63) & 1; }
static inline void put(Set& s, int p) { s.v[p >> 6] |= W(1) << (p & 63); }
static inline void orShift(Set& to, const Set& s, int k) {
  const int q = k >> 6, b = k & 63;
  for (int i = 2; i >= q; i--) { W x = s.v[i - q] << b; if (b && i - q > 0) x |= s.v[i - q - 1] >> (64 - b); to.v[i] |= x; }
}
static inline W mix(W x) { x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 27; x *= 0x94d049bb133111ebull; return x ^ x >> 31; }
struct Worker {
  int k0, limit, x[16]; long long nodes = 0; std::vector<long long> cnt = std::vector<long long>(1001, 0); std::vector<W> A = std::vector<W>(1001, 0), B = std::vector<W>(1001, 0); int best[300];
  Worker(int k, int l) : k0(k), limit(l) { std::fill(best, best + 300, 1 << 20); }
  void found(int c) {
    best[x[0]] = std::min(best[x[0]], c); W h = 0x9e3779b97f4a7c15ull * (W)(c + 1), g = 0x123456789abcdefull + (W)c;
    for (int i = 0; i < k0; i++) { h = mix(h + x[i] + 1); g = mix(g ^ (W)(x[i] + 77) * 0xd6e8feb86659fd93ull) + 0x632be59bd9b4e019ull; }
    cnt[c]++; A[c] += h; B[c] += g;
  }
  void search(int k, int cost, const Set& used, const Set& forb) {
    const int r = k0 - k, at = x[k - 1]; if (cost + M[r][at] > limit) return;
    nodes++; int left = r, least = 0; for (int p : cheap) if (p > at && !has(forb, p)) { least += weight[p]; if (--left == 0) break; }
    if (left || cost + least > limit) return;
    for (int q = (at + 1) >> 6; 64 * q <= n; q++) {
      W y = ~forb.v[q]; if (q == (at + 1) >> 6) y &= ~W(0) << ((at + 1) & 63);
      for (; y; y &= y - 1) {
        const int p = 64 * q + __builtin_ctzll(y); if (p > n) return;
        const int c = cost + weight[p]; if (c > limit) continue;
        x[k] = p; if (r == 1) { found(c); continue; }
        if (c + M[r - 1][p] > limit) continue;
        Set u = used; for (int i = 0; i < k; i++) put(u, p - x[i]);
        Set f = forb; orShift(f, u, p); search(k + 1, c, u, f);
      }
    }
  }
};
static void run(int k, int limit, Worker& all) {
  std::vector<std::pair<int, int>> task; for (int a = 1; a <= n; a++) for (int b = a + 1; b <= n; b++) if (weight[a] + weight[b] <= limit) task.push_back({a, b});
  std::atomic<size_t> next(0); std::mutex mu; std::vector<std::thread> th;
  for (int t = 0; t < T; t++) th.emplace_back([&] {
    Worker w(k, limit);
    for (;;) {
      const size_t q = next++; if (q >= task.size()) break;
      const int a = task[q].first, b = task[q].second; w.x[0] = a; w.x[1] = b; if (k == 2) { w.found(weight[a] + weight[b]); continue; }
      Set u = {{0, 0, 0}}, f = {{0, 0, 0}}; put(u, b - a); orShift(f, u, b); w.search(2, weight[a] + weight[b], u, f);
    }
    std::lock_guard<std::mutex> g(mu); all.nodes += w.nodes; for (int a = 1; a <= n; a++) all.best[a] = std::min(all.best[a], w.best[a]);
    for (int c = 0; c <= limit; c++) { all.cnt[c] += w.cnt[c]; all.A[c] += w.A[c]; all.B[c] += w.B[c]; }
  });
  for (auto& t : th) t.join();
}
int main(int ac, char** av) {
  if (ac < 6) { fprintf(stderr, "usage: setcheck2 K n C threads OUT [SECONDS]\n"); return 2; }
  K = atoi(av[1]); n = atoi(av[2]); C = atoi(av[3]); T = atoi(av[4]); const double sec = ac > 6 ? atof(av[6]) : 4; if (K < 3 || K > 15 || n > 190 || C > 1000) return 2;
  static const int U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
  const int half = (n - 1) / 2; for (int p = 1; p <= n; p++) { const int e = std::min(p - 1, n - p); weight[p] = U42[(e * 80 + half) / (2 * half)]; cheap.push_back(p); }
  std::stable_sort(cheap.begin(), cheap.end(), [](int a, int b) { return weight[a] < weight[b]; });
  for (int a = 0; a <= n; a++) { M[0][a] = 0; M[1][a] = 1 << 20; for (int p = a + 1; p <= n; p++) M[1][a] = std::min(M[1][a], weight[p]); }
  for (int r = 2; r < K; r++) {
    for (int a = 0; a <= n; a++) M[r][a] = 0;
    for (int limit = std::min(C, M[r - 1][0] + 20);; limit = std::min(C, limit + 20)) {
      const auto t0 = std::chrono::steady_clock::now(); Worker all(r, limit); run(r, limit, all); int m = limit + 1; M[r][n] = 1 << 20;
      for (int a = n - 1; a >= 0; a--) { m = std::min(m, all.best[a + 1]); M[r][a] = std::max(M[r][a], m); }          // both the old and the new number are proved
      const double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); if (limit < C && t < sec) continue;
      long long s = 0; for (long long c : all.cnt) s += c; printf("# r = %d: limit %d, %lld sets, %lld nodes, %.1f s; least cost %d%s\n", r, limit, s, all.nodes, t, M[r][0], M[r][0] > limit ? " or more" : ""); fflush(stdout); break;
    }
  }
  const auto t0 = std::chrono::steady_clock::now(); Worker all(K, C); run(K, C, all); FILE* f = fopen(av[5], "w"); if (!f) return 2; long long s = 0;
  for (int c = 0; c <= C; c++) if (all.cnt[c]) { s += all.cnt[c]; fprintf(f, "%d %lld %016llx %016llx\n", c, all.cnt[c], (unsigned long long)all.A[c], (unsigned long long)all.B[c]); }
  fclose(f); printf("# [%d], %d points, cost <= %d: %lld sets, %lld nodes, %.1f s\n", n, K, C, s, all.nodes, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count()); return 0;
}
