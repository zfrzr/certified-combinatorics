// listsums.cpp LIST: the lines "cost count hash hash" of rulcheck3.cpp (mode sets) from a list file of the solver: text, first line "n K span limit count",
// then one set per line, "cost p1 .. pK". Checks the count, the order of the points, that each cost is the sum of the weights, and that no cost is above the limit.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
typedef uint64_t W;
static inline W mix(W x) { x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 27; x *= 0x94d049bb133111ebull; return x ^ x >> 31; }
int main(int ac, char** av) {
  static const int U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
  FILE* f = ac > 1 ? fopen(av[1], "rb") : nullptr; int n, K, span, limit; long long want; if (!f || fscanf(f, "%d %d %d %d %lld", &n, &K, &span, &limit, &want) != 5 || n > 255 || K > 16 || limit > 1000) { fprintf(stderr, "no list file\n"); return 2; }
  int weight[300]; const int half = (n - 1) / 2; for (int x = 1; x <= n; x++) { const int e = std::min(x - 1, n - x); weight[x] = U42[(e * 80 + half) / (2 * half)]; }
  std::vector<long long> cnt(1001, 0); std::vector<W> A(1001, 0), B(1001, 0); std::vector<unsigned char> buf(1 << 24); size_t got; int v = -1, col = 0, num[20]; long long sets = 0, bad = 0;
  auto line = [&] { if (!col) return; if (col != K + 1) { bad++; col = 0; return; } int c = 0; bool ok = num[0] <= limit && num[1] >= 1 && num[K] <= n; for (int i = 1; i <= K && ok; i++) { c += weight[num[i]]; ok = i == 1 || num[i] > num[i - 1]; } col = 0;
    if (!ok || c != num[0]) { bad++; return; } W h = 0x9e3779b97f4a7c15ull * (W)(c + 1), g = 0x123456789abcdefull + (W)c;
    for (int i = 1; i <= K; i++) { h = mix(h + num[i] + 1); g = mix(g ^ (W)(num[i] + 77) * 0xd6e8feb86659fd93ull) + 0x632be59bd9b4e019ull; } sets++; cnt[c]++; A[c] += h; B[c] += g; };
  while ((got = fread(buf.data(), 1, buf.size(), f)) > 0) for (size_t i = 0; i < got; i++) { const unsigned char ch = buf[i];
      if (ch >= '0' && ch <= '9') v = (v < 0 ? 0 : v * 10) + (ch - '0'); else { if (v >= 0) { if (col < 20) num[col++] = v; v = -1; } if (ch == '\n') line(); } }
  if (v >= 0 && col < 20) num[col++] = v; line(); fclose(f);
  for (int c = 0; c <= 1000; c++) if (cnt[c]) printf("%d %lld %016llx %016llx\n", c, cnt[c], (unsigned long long)A[c], (unsigned long long)B[c]);
  fprintf(stderr, "[%d], %d points, limit %d: %lld sets, header says %lld, bad lines %lld: %s\n", n, K, limit, sets, want, bad, sets == want && !bad ? "file in order" : "FILE NOT IN ORDER"); return sets == want && !bad ? 0 : 1;
}
