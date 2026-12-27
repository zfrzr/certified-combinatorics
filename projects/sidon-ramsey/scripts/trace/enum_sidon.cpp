// enum_sidon.cpp -- independent enumerator of all m-element Sidon subsets of [n] = {1..n}.
//
// Written from scratch for the proof-trace project (it shares no code with rulers.cpp / mktab.cpp /
// pack_*.cpp). Every m-element Sidon subset S of [n] is a translate a + T of a unique "ruler" T with
// min T = 0, |T| = m, max T = L <= n-1, a in 1..n-L. Rulers are enumerated by DFS, marks increasing:
//
//   * Sidon test: D = set of differences of the marks placed so far; a new mark x is legal iff no
//     x - a (a a placed mark) is already in D. Kept as the bitmask F = union over marks a of (D << a)
//     ("forbidden" positions); the differences x - a for different a are automatically distinct.
//   * gap bound: if r marks are still missing after the last mark `last`, the r consecutive gaps are
//     r distinct differences not in D, so last + (sum of the r smallest positive integers not in D) <= L.
//   * tail bound (optional, on by default): the last mark and the r missing ones form a Sidon
//     (r+1)-set, so L - last >= G(r+1), G(j) = least span of a Sidon j-set. G is NOT taken from the
//     literature: it is bootstrapped by this program, G(j) = least L for which the j-mark search
//     (itself using G(1..j-1)) finds a ruler. --nog switches the tail bound off.
//
// usage: enum_sidon m n [--list FILE] [--exists] [--nog] [--threads T] [--half]
//   prints per-length ruler counts (both reflections) and the number of m-subsets of [n] that are
//   Sidon. --list FILE: every such subset, one per line, elements ascending (unsorted line order).
//   --exists: stop at the first one. --half: only rulers with first gap < last gap (one of each
//   mirror pair; valid for m >= 3, for existence questions; counts are then halved).
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
typedef unsigned __int128 u128;
static inline u128 bit(int i) { return (u128)1 << i; }

static int G[20];            // G[j] = least span of a Sidon j-set (bootstrapped); 0 = unknown/unused
static bool useG = true;

struct Search {
  int m, L; bool exists, half;
  long long perLen[128] = {0}; long long found = 0;
  FILE* list = nullptr; int n = 0; std::mutex* mu = nullptr;
  std::atomic<bool>* stop = nullptr;
  int mk[20];
  void leaf() {
    int len = mk[m - 1];
    if (half && m >= 3 && !(mk[1] - mk[0] < mk[m - 1] - mk[m - 2])) return;
    perLen[len]++; found++;
    if (exists && stop) *stop = true;
    if (list) {
      std::lock_guard<std::mutex> g(*mu);
      for (int a = 1; a + len <= n; a++) {
        for (int j = 0; j < m; j++) fprintf(list, j ? " %d" : "%d", mk[j] + a);
        fputc('\n', list);
      }
    }
  }
  // i marks placed (mk[0..i-1]), D = their differences, F = forbidden positions
  void dfs(int i, u128 D, u128 F) {
    if (stop && *stop) return;
    if (i == m) { leaf(); return; }
    int last = mk[i - 1], r = m - i;              // r marks missing, the next one is x
    // x + (r-1 smallest unused differences) <= L ; x + G(r) <= L (x and r-1 later marks)
    int s = 0, c = 0;
    for (int d = 1; c < r - 1 && d < 127; d++) if (!(D & bit(d))) { s += d; c++; }
    int xmax = L - s;
    if (useG && G[r] > 0 && L - G[r] < xmax) xmax = L - G[r];
    for (int x = last + 1; x <= xmax; x++) {
      if (F & bit(x)) continue;
      u128 ND = 0;
      for (int j = 0; j < i; j++) ND |= bit(x - mk[j]);
      u128 D2 = D | ND;
      mk[i] = x;
      u128 F2 = 0;
      for (int j = 0; j <= i; j++) F2 |= D2 << mk[j];
      // the gap bound for the r-1 marks after x, using the updated difference set
      if (r > 1) {
        int s2 = 0, c2 = 0;
        for (int d = 1; c2 < r - 1 && d < 127; d++) if (!(D2 & bit(d))) { s2 += d; c2++; }
        if (x + s2 > L) continue;
      }
      dfs(i + 1, D2, F2);
    }
  }
};

// run the m-mark search with length <= L, the second mark split over T threads
static Search runAll(int m, int L, int n, bool exists, bool half, FILE* list, int T) {
  Search tot; tot.m = m; tot.L = L;
  if (m == 1) { tot.perLen[0] = 1; tot.found = 1; if (list) for (int a = 1; a <= n; a++) fprintf(list, "%d\n", a); return tot; }
  std::mutex mu; std::atomic<bool> stop(false); std::atomic<int> next(1);
  std::vector<Search> ws(T); std::vector<std::thread> th;
  for (int t = 0; t < T; t++) {
    th.emplace_back([&, t]() {
      Search& s = ws[t]; s.m = m; s.L = L; s.exists = exists; s.half = half; s.list = list; s.n = n; s.mu = &mu; s.stop = &stop;
      s.mk[0] = 0;
      for (int x; (x = next++) <= L && !stop;) {
        // place the second mark x directly (D = {x}); the same bounds as in dfs()
        int r = m - 1;
        if (useG && G[r] > 0 && x > L - G[r]) continue;
        u128 D = bit(x); int s2 = 0, c2 = 0;
        for (int d = 1; c2 < r - 1 && d < 127; d++) if (!(D & bit(d))) { s2 += d; c2++; }
        if (x + s2 > L) continue;
        s.mk[1] = x;
        s.dfs(2, D, D | (D << x));
      }
    });
  }
  for (auto& x : th) x.join();
  for (auto& s : ws) { tot.found += s.found; for (int l = 0; l < 128; l++) tot.perLen[l] += s.perLen[l]; }
  return tot;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: enum_sidon m n [--list FILE] [--exists] [--nog] [--threads T] [--half]\n"); return 2; }
  int m = atoi(argv[1]), n = atoi(argv[2]), T = 1; bool exists = false, half = false; std::string listfn;
  for (int i = 3; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--list") listfn = argv[++i];
    else if (a == "--exists") exists = true;
    else if (a == "--nog") useG = false;
    else if (a == "--half") half = true;
    else if (a == "--threads") T = atoi(argv[++i]);
    else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
  }
  if (m < 1 || m > 19 || n < 1 || n > 127) { fprintf(stderr, "need 1 <= m <= 19, 1 <= n <= 127\n"); return 2; }
  // bootstrap G(1..m-1): G(j) = least L such that a j-mark ruler of length L exists
  if (useG) {
    G[1] = 0;
    for (int j = 2; j < m; j++) {
      int L = G[j - 1] + 1;
      while (L <= n - 1 && runAll(j, L, 0, true, j >= 3, nullptr, T).found == 0) L++;
      if (L > n - 1) break;                       // not needed: no j-set fits into [n] at all
      G[j] = L;
      printf("G(%d) = %d\n", j, L);
    }
  }
  FILE* list = listfn.empty() ? nullptr : fopen(listfn.c_str(), "w");
  Search s = runAll(m, n - 1, n, exists, half, list, T);
  if (list) fclose(list);
  long long cum = 0, placements = 0;
  for (int L = 0; L < 128; L++) if (s.perLen[L]) {
    cum += s.perLen[L]; placements += s.perLen[L] * (n - L);
    printf("L=%d rulers=%lld cum=%lld\n", L, s.perLen[L], cum);
  }
  printf("m=%d n=%d rulers=%lld sidon_subsets=%lld%s%s%s\n", m, n, cum, placements, exists ? " (--exists: stopped at first)" : "",
         half ? " (--half: one per mirror pair)" : "", useG ? "" : " (--nog)");
  return 0;
}
