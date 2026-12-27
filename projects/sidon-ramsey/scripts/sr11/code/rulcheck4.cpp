// rulcheck.cpp: all Golomb rulers with K marks and length at most L, by a plain search written only for this check.
// It shares no code with rulers_fast.cpp and the programs made from it (cat_sets, hist_sets, rul_bin, long_sets), and it does not use mirror images.
//
// Method. Marks are absolute positions 0 = m[0] < m[1] < ... ; `used` holds the distances that occur, `forb` the positions p for which p - m[i] occurs for some i.
// A new mark may stand exactly at the positions that are not in `forb`: its distances to the old marks differ from each other anyway.
// `forb` is needed only behind the last mark, and there it is enough to add for every new mark x the positions x + d, d a distance that occurs then. Proof: let
// p lie behind all marks and p - m[i] = m[j] - m[l], j > l. If j <= i, the distance was there when m[i] came. If j > i, then p - m[j] = m[i] - m[l], which is positive, so
// l < i, and this distance was there when m[j] came. (The first version added all sums; both versions give the same rulers, and both agree with brute force.)
// Bounds: the new mark and the r - 1 marks after it form a Golomb ruler with r marks, so it stands at most at L - OPT[r] (OPT: lengths of the optimal
// rulers, from the literature; for r <= 9 the program finds them itself first and compares); and the r - 1 gaps after it are different distances that do not
// occur yet, so it stands at most at L minus the sum of the r - 1 smallest such numbers.
//
// usage: rulcheck K L threads count                         number of rulers by length
//        rulcheck K L threads list OUT                      the rulers themselves, one per line, sorted
//        rulcheck K L threads tab FILE                     compares with a ruler table tab<K>_L<L>.cbin of the solver, by length: numbers and two sums of hashes
//        rulcheck K L threads sets n COST OUT               every place of every ruler on [n]: for each cost the number of sets, and for costs up to COST two sums
//                                                           of hashes over the sets; listsums.cpp makes the same lines from a list file of the solver
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
typedef uint64_t W; struct Set { W v[3]; };
static const int OPT[15] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127};
static int K, L, n = 0, COST = 0; static int weight[300]; enum Mode { COUNT, LIST, SETS, TAB } mode;
static inline bool has(const Set& s, int p) { return s.v[p >> 6] >> (p & 63) & 1; }
static inline void put(Set& s, int p) { s.v[p >> 6] |= W(1) << (p & 63); }
static inline void orShift(Set& to, const Set& s, int k) {             // to |= s moved up by k places; what leaves the 192 places is dropped
  const int q = k >> 6, b = k & 63;
  for (int i = 2; i >= q; i--) { W x = s.v[i - q] << b; if (b && i - q > 0) x |= s.v[i - q - 1] >> (64 - b); to.v[i] |= x; }
}
static inline W mix(W x) { x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 27; x *= 0x94d049bb133111ebull; return x ^ x >> 31; }
struct Sums { long long cnt = 0; W a = 0, b = 0; void add(const unsigned char* p, int k, int cost) { W h = 0x9e3779b97f4a7c15ull * (W)(cost + 1), g = 0x123456789abcdefull + (W)cost;
    for (int i = 0; i < k; i++) { h = mix(h + p[i] + 1); g = mix(g ^ (W)(p[i] + 77) * 0xd6e8feb86659fd93ull) + 0x632be59bd9b4e019ull; } cnt++; a += h; b += g; } };
struct Worker {
  int m[16]; long long byLen[200] = {0}, nodes = 0; std::vector<long long> hist = std::vector<long long>(2001, 0); Sums sum[1001]; std::vector<std::string> out;
  void ruler() {
    const int len = m[K - 1]; byLen[len]++;
    if (mode == LIST) { std::string s; for (int i = 0; i < K; i++) { s += std::to_string(m[i]); s += i + 1 < K ? ' ' : '\n'; } out.push_back(s); }
    if (mode == TAB) { unsigned char p[16]; for (int i = 0; i < K; i++) p[i] = (unsigned char)m[i]; sum[len].add(p, K, len); }
    if (mode == SETS) for (int first = 1; first + len <= n; first++) { int c = 0; for (int i = 0; i < K; i++) c += weight[first + m[i]]; hist[c]++;
        if (c <= COST) { unsigned char p[16]; for (int i = 0; i < K; i++) p[i] = (unsigned char)(first + m[i]); sum[c].add(p, K, c); } }
  }
  void search(int k, const Set& used, const Set& forb, const Set& rev) {   // k marks stand; rev: the marks mirrored, bit 191 - m[i]
    nodes++; const int r = K - k; int last = L - OPT[r];
    if (r > 2) { int left = r - 1, sum = 0; for (int q = 0; q < 3 && left; q++) for (W x = ~used.v[q] & (q ? ~W(0) : ~W(1)); x && left; x &= x - 1, left--) sum += 64 * q + __builtin_ctzll(x); last = std::min(last, L - sum); }
    for (int q = (m[k - 1] + 1) >> 6; 64 * q <= last; q++) {
      W x = ~forb.v[q]; if (q == (m[k - 1] + 1) >> 6) x &= ~W(0) << ((m[k - 1] + 1) & 63);
      for (; x; x &= x - 1) {
        const int p = 64 * q + __builtin_ctzll(x); if (p > last) return;
        m[k] = p; if (r == 1) { ruler(); continue; }
        const int down = 191 - p, w = down >> 6, b = down & 63; Set u = used;      // new distances p - m[i]: the mirrored marks moved down by 191 - p
        for (int i = 0; i + w < 3; i++) { W y = rev.v[i + w] >> b; if (b && i + w + 1 < 3) y |= rev.v[i + w + 1] << (64 - b); u.v[i] |= y; }
        Set f = forb, z = rev; orShift(f, u, p); put(z, 191 - p); search(k + 1, u, f, z);
      }
    }
  }
};
static int ownOptimal(int marks) {                                     // least length of a ruler with that many marks, by the same plain search without any bound but the length
  for (int len = marks - 1;; len++) { struct S { int m[16], marks, len; bool go(int k, const Set& used, const Set& forb) { for (int p = m[k - 1] + 1; p <= len; p++) { if (has(forb, p)) continue; m[k] = p; if (k + 1 == marks) return true;
          Set d = {{0, 0, 0}}; for (int i = 0; i < k; i++) put(d, p - m[i]); Set u = {{used.v[0] | d.v[0], used.v[1] | d.v[1], used.v[2] | d.v[2]}}, f = forb; for (int i = 0; i < k; i++) orShift(f, d, m[i]); orShift(f, u, p);
          if (go(k + 1, u, f)) return true; } return false; } } s; s.m[0] = 0; s.marks = marks; s.len = len; const Set z = {{0, 0, 0}}; if (s.go(1, z, z)) return len; }
}
int main(int ac, char** av) {
  if (ac < 5) { fprintf(stderr, "usage: see the head of rulcheck.cpp\n"); return 2; }
  K = atoi(av[1]); L = atoi(av[2]); const int T = atoi(av[3]); const std::string what = av[4]; mode = what == "list" ? LIST : what == "sets" ? SETS : what == "tab" ? TAB : COUNT;
  if (K < 4 || K > 14 || L > 191 || L < OPT[K]) { fprintf(stderr, "4 <= K <= 14, OPT[K] <= L <= 191\n"); return 2; }
  for (int r = 2; r <= 9; r++) if (ownOptimal(r) != OPT[r]) { fprintf(stderr, "table of optimal lengths wrong at %d\n", r); return 3; }
  if (mode == SETS) { if (ac < 8) return 2; n = atoi(av[5]); COST = atoi(av[6]); if (COST > 1000) return 2; if (L != n - 1) { fprintf(stderr, "L must be n - 1\n"); return 2; }
    static const int U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};   // the weights of the solver, a table of numbers
    const int half = (n - 1) / 2; for (int x = 1; x <= n; x++) { const int e = std::min(x - 1, n - x); weight[x] = U42[(e * 80 + half) / (2 * half)]; } }
  // tasks: the places of the second and third mark
  std::vector<std::pair<int, int>> task; for (int a = 1; a <= L; a++) for (int b = a + 1; b <= L - OPT[K - 2]; b++) if (b != 2 * a) task.push_back({a, b});
  std::atomic<size_t> next(0); std::mutex mu; static Worker all; std::vector<std::thread> th;
  for (int t = 0; t < T; t++) th.emplace_back([&] { Worker* w = new Worker(); const Set z = {{0, 0, 0}};
    for (;;) { const size_t q = next++; if (q >= task.size()) break; int mk[3] = {0, task[q].first, task[q].second}; Set u = z, f = z; w->m[0] = 0;
      for (int k = 1; k < 3; k++) { for (int i = 0; i < k; i++) put(u, mk[k] - mk[i]); w->m[k] = mk[k]; } Set v = {{0, 0, 0}}; for (int k = 0; k < 3; k++) { orShift(f, u, mk[k]); put(v, 191 - mk[k]); } w->search(3, u, f, v); }
    std::lock_guard<std::mutex> g(mu); all.nodes += w->nodes; for (int l = 0; l < 200; l++) all.byLen[l] += w->byLen[l]; for (int c = 0; c <= 2000; c++) all.hist[c] += w->hist[c];
    for (int c = 0; c <= (mode == TAB ? L : COST); c++) { all.sum[c].cnt += w->sum[c].cnt; all.sum[c].a += w->sum[c].a; all.sum[c].b += w->sum[c].b; } for (auto& s : w->out) all.out.push_back(s); delete w; });
  for (auto& t : th) t.join();
  long long total = 0; for (int l = 0; l < 200; l++) total += all.byLen[l];
  printf("# %d marks, length <= %d: %lld rulers, %lld nodes\n", K, L, total, all.nodes); for (int l = 0; l < 200; l++) if (all.byLen[l]) printf("%d %lld\n", l, all.byLen[l]);
  if (mode == LIST) { std::sort(all.out.begin(), all.out.end()); FILE* f = fopen(av[5], "w"); if (!f) return 2; for (auto& s : all.out) fputs(s.c_str(), f); fclose(f); }
  if (mode == TAB) {                                                   // the ruler table of the solver: header (mark, K, longest length, number), 128^3 + 1 places, then per ruler its marks 2 .. K - 3 as bytes
    FILE* g = fopen(av[5], "rb"); W h[4]; if (!g || fread(h, 8, 4, g) != 4 || h[0] != 0x5349444f4e544243ull || h[1] != (W)K || h[2] != (W)L) { fprintf(stderr, "table: wrong header\n"); return 4; }
    std::vector<W> off(128 * 128 * 128 + 1), e(1 << 20); if (fread(off.data(), 8, off.size(), g) != off.size() || off[0] != 0 || off.back() != h[3]) { fprintf(stderr, "table: wrong places\n"); return 4; }
    static Sums tab[200]; long long bad = 0, i = 0; size_t got = 0, at = 0;
    for (size_t key = 0; key + 1 < off.size(); key++) for (; i < (long long)off[key + 1]; i++) {
        if (at == got) { got = fread(e.data(), 8, e.size(), g); at = 0; if (!got) { fprintf(stderr, "table: too short\n"); return 4; } }
        const W y = e[at++]; const int len = (int)(key >> 14); unsigned char p[16]; p[0] = 0; p[1] = (key >> 7) & 127; for (int j = 0; j < K - 4; j++) p[2 + j] = (unsigned char)(y >> (8 * j)); p[K - 2] = key & 127; p[K - 1] = (unsigned char)len;
        for (int j = 1; j < K; j++) bad += p[j] <= p[j - 1]; tab[len].add(p, K, len); }
    if (fread(e.data(), 1, 1, g) == 1) bad++; fclose(g); long long differ = 0; for (int l = 0; l < 200; l++) differ += tab[l].cnt != all.sum[l].cnt || tab[l].a != all.sum[l].a || tab[l].b != all.sum[l].b || all.sum[l].cnt != all.byLen[l];
    printf("# table: %lld rulers, %lld marks out of order, lengths that differ: %lld: %s\n", (long long)h[3], bad, differ, !bad && !differ ? "THE SAME RULERS" : "DIFFERENT"); return bad || differ ? 5 : 0; }
  if (mode == SETS) {
    long long sets = 0; FILE* f = fopen(av[7], "w"); if (!f) return 2;
    for (int c = 0; c <= 2000; c++) if (all.hist[c]) { sets += all.hist[c]; if (c <= COST) fprintf(f, "%d %lld %016llx %016llx\n", c, all.sum[c].cnt, (unsigned long long)all.sum[c].a, (unsigned long long)all.sum[c].b); else fprintf(f, "%d %lld\n", c, all.hist[c]); }
    fclose(f); printf("# places on [%d]: %lld sets with %d points\n", n, sets, K); }
  return 0;
}
