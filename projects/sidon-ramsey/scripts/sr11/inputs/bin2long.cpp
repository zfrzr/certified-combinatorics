// bin2long.cpp -- the coordinator's list of 13-point Sidon sets (cat_sets format: 16-byte header "SIDC", size, n, Kmax (2 bytes), count (8 bytes);
// then 16-byte records: cost (2 bytes, low first), the points in increasing order, zero filled) -> long_sets text format for pack_v3w --costlong:
// header "n t Lmin Kmax count", then "cost x1 .. xt" per set. Only sets of cost <= K are written (K <= the file's Kmax). Lmin is written as G(t),
// the shortest possible span, because the file holds every span. usage: bin2long in.bin K out.txt
#include <bits/stdc++.h>
static const int G[] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151};
int main(int c, char** v) {
  if (c < 4) { fprintf(stderr, "usage: bin2long in.bin K out.txt\n"); return 2; }
  FILE* f = fopen(v[1], "rb"); if (!f) { perror(v[1]); return 2; } const int K = atoi(v[2]);
  unsigned char h[16]; if (fread(h, 1, 16, f) != 16 || memcmp(h, "SIDC", 4)) { fprintf(stderr, "bad header\n"); return 2; }
  const int t = h[4], n = h[5], kmax = h[6] | h[7] << 8; long long cnt; memcpy(&cnt, h + 8, 8);
  if (K > kmax) { fprintf(stderr, "the file stops at cost %d\n", kmax); return 2; }
  std::vector<unsigned char> buf(16 << 20); long long nrec = 0, nout = 0; std::vector<std::array<unsigned char, 16>> keep;
  for (;;) { size_t g = fread(buf.data(), 16, buf.size() / 16, f); if (!g) break;
    for (size_t i = 0; i < g; i++) { const unsigned char* r = &buf[16 * i]; const int q = r[0] | r[1] << 8; nrec++; if (q <= K) { std::array<unsigned char, 16> a; memcpy(a.data(), r, 16); keep.push_back(a); } } }
  fclose(f); if (nrec != cnt) { fprintf(stderr, "record count %lld, header says %lld\n", nrec, cnt); return 2; }
  FILE* o = fopen(v[3], "w"); if (!o) { perror(v[3]); return 2; } static char ob[1 << 22]; setvbuf(o, ob, _IOFBF, sizeof ob);
  fprintf(o, "%d %d %d %d %zu\n", n, t, G[t], K, keep.size());
  for (auto& a : keep) { fprintf(o, "%d", a[0] | a[1] << 8); for (int j = 0; j < t; j++) fprintf(o, " %d", a[2 + j]); fputc('\n', o); nout++; }
  fclose(o); fprintf(stderr, "%s: [%d], %d-point sets, %lld records read, %lld of cost <= %d written to %s\n", v[1], n, t, nrec, nout, K, v[3]); return 0; }
