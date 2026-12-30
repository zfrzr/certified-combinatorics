// listcheck.cpp -- all Sidon s-subsets of [n] of cost <= K, found by a search that is not the one that made the lists, compared cost by cost (number and a sum of hash values) with a list file of cat_sets.
// usage: listcheck s n K threads file
#include <bits/stdc++.h>
#include <sys/mman.h>
using namespace std; typedef uint64_t u; static int n, wt[320];
static const int GOL[16] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151};          // least length of a Golomb ruler with so many marks
static const int U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static inline u mix(u a, u b, u c, u d) { u x = a * 0x9e3779b97f4a7c15ull; x ^= x >> 29; x = (x + b) * 0xbf58476d1ce4e5b9ull; x ^= x >> 32; x = (x + c) * 0x94d049bb133111ebull; x ^= x >> 29; x = (x + d) * 0xff51afd7ed558ccdull; return x ^ x >> 32; }
struct B3 { u w[3]; };
static inline B3 shr(const B3& x, int g) { B3 y; int k = g >> 6; g &= 63; for (int i = 0; i < 3; i++) { const u a = i + k < 3 ? x.w[i + k] : 0, b = i + k + 1 < 3 ? x.w[i + k + 1] : 0; y.w[i] = g ? a >> g | b << (64 - g) : a; } return y; }
static inline B3 shl(const B3& x, int g) { B3 y; int k = g >> 6; g &= 63; for (int i = 2; i >= 0; i--) { const u a = i - k >= 0 ? x.w[i - k] : 0, b = i - k - 1 >= 0 ? x.w[i - k - 1] : 0; y.w[i] = g ? a << g | b >> (64 - g) : a; } return y; }
struct Gen {
  int X[192], w[192], m; int mn[193][16]; int wl[400]; int s, klo, khi, p, LB[16], S[16]; int at[320]; B3 XB; long long hist[1600] = {0}; u sum[1600] = {0}; long long tn = 0; int me = 0, NT = 1; int least = 1 << 28; bool minOnly = false;
  void prep(const int* x, int m_) { m = m_; XB = {{0, 0, 0}}; int up[16], nu = 0; for (int i = 0; i < m; i++) { X[i] = x[i]; w[i] = wt[X[i]]; at[X[i]] = i; XB.w[X[i] >> 6] |= 1ull << (X[i] & 63); } for (int k = 0; k < 16; k++) mn[m][k] = k ? 1 << 20 : 0;
    for (int i = m - 1; i >= 0; i--) { int q = min(nu, 15); for (; q > 0 && up[q - 1] > w[i]; q--) if (q < 15) up[q] = up[q - 1]; if (q < 15) up[q] = w[i]; nu = min(nu + 1, 15); mn[i][0] = 0; for (int k = 1; k < 16; k++) mn[i][k] = k <= nu ? mn[i][k - 1] + up[k - 1] : 1 << 20; }
    for (int y = 0; y < 400; y++) wl[y] = 1 << 20; for (int y = 319, i = m - 1; y >= 0; y--) { wl[y] = wl[y + 1]; while (i >= 0 && X[i] >= y) { wl[y] = min(wl[y], w[i]); i--; } } }          // mn[i][k]: least weight of k points from X[i] on; wl[y]: least weight at a point >= y
  void rec(int k, int i0, int cost, const B3& marks, const B3& dist, const B3& comp, const B3& av) {          // k marks placed, the last one X[i0]; bit g of av: a point of X at distance g to the right of it; bit g of comp: a mark there would repeat a difference
    const int cur = X[i0], r = s - k, T = p + GOL[s]; B3 c; int have = 0; for (int t = 0; t < 3; t++) { c.w[t] = av.w[t] & ~comp.w[t]; have += __builtin_popcountll(c.w[t]); }
    for (int t = 0; t < 3; t++) for (u f = c.w[t]; f; f &= f - 1) { if (have-- < r) return; if (k == 2 && tn++ % NT != me) continue; const int g = 64 * t + __builtin_ctzll(f), z = cur + g, q = at[z], c1 = cost + w[q]; if (r == 1) { if (z >= T && c1 > klo && c1 <= khi) { S[k] = z; least = min(least, c1); if (minOnly) khi = c1 - 1; else put(c1); } continue; }
      if (q + r > m) return; if (c1 + max(mn[q + 1][r - 2], LB[r - 2]) + wl[max(T, z + GOL[r])] > khi) continue; S[k] = z; B3 m2 = shl(marks, g); m2.w[g >> 6] |= 1ull << (g & 63); B3 d2, c2 = shr(comp, g); for (int y = 0; y < 3; y++) { d2.w[y] = dist.w[y] | m2.w[y]; c2.w[y] |= d2.w[y]; } c2.w[0] |= 1; rec(k + 1, q, c1, m2, d2, c2, shr(av, g)); } }
  void put(int c) { u h[3] = {0, 0, 0}; for (int t = 0; t < s; t++) h[(S[t] - 1) >> 6] |= 1ull << ((S[t] - 1) & 63); hist[c]++; sum[c] += mix(h[0], h[1], h[2], c); }
  void run(int s_, int klo_, int khi_) { s = s_; klo = klo_; khi = khi_; const B3 z = {{0, 0, 0}}; if (s < 3) { fprintf(stderr, "Gen: size\n"); exit(3); } for (int i = 0; i + s <= m; i++) { p = X[i]; S[0] = p; if (w[i] + max(mn[i + 1][s - 2], LB[s - 2]) + wl[p + GOL[s]] <= khi) { B3 av = shr(XB, p); av.w[0] &= ~1ull; rec(1, i, w[i], z, z, z, av); } } }
}; 

int main(int ac, char** v) {
  if (ac < 6) { fprintf(stderr, "usage: listcheck s n K threads file\n"); return 2; } const int s = atoi(v[1]); n = atoi(v[2]); const int K = atoi(v[3]), T = atoi(v[4]); const int half = max(1, (n - 1) / 2); for (int x = 1; x <= n; x++) wt[x] = U42[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)];
  vector<Gen*> G(T); vector<thread> th; for (int t = 0; t < T; t++) th.emplace_back([&, t] { Gen* g = G[t] = new Gen(); int all[192]; for (int x = 1; x <= n; x++) all[x - 1] = x; g->prep(all, n); for (int j = 0; j < 16; j++) g->LB[j] = 0; g->me = t; g->NT = T; g->run(s, -1, K); }); for (auto& x : th) x.join();
  vector<long long> h(1600, 0), h2(1600, 0); vector<u> c(1600, 0), c2(1600, 0); for (auto g : G) for (int i = 0; i < 1600; i++) { h[i] += g->hist[i]; c[i] += g->sum[i]; }
  FILE* f = fopen(v[5], "rb"); if (!f) { perror(v[5]); return 2; } unsigned char hd[16]; if (fread(hd, 1, 16, f) != 16 || memcmp(hd, "SIDC", 4) || hd[4] != s || hd[5] != n) { fprintf(stderr, "wrong file\n"); return 2; } vector<unsigned char> b(16 << 20); size_t m; long long rec = 0; while ((m = fread(b.data(), 16, 1 << 20, f)) > 0) for (size_t q = 0; q < m; q++) { const unsigned char* e = b.data() + 16 * q; const int k = e[0] | e[1] << 8; rec++; if (k > K) continue; u w[3] = {0, 0, 0}; for (int j = 0; j < s; j++) w[(e[2 + j] - 1) >> 6] |= 1ull << ((e[2 + j] - 1) & 63); h2[k]++; c2[k] += mix(w[0], w[1], w[2], k); }
  long long a = 0, d = 0; int bad = 0, least = -1; for (int i = 0; i < 1600; i++) { a += h[i]; d += h2[i]; if (h[i] && least < 0) least = i; if (h[i] != h2[i] || c[i] != c2[i]) bad++; } printf("%d-sets of [%d] of cost <= %d: own search %lld (least cost %d), file %lld of %lld records; costs with a difference: %d\n", s, n, K, a, least, d, rec, bad); return bad != 0; }
