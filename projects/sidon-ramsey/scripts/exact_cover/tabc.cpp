// tabc in.bin out.cbin : compact copy of a mktab table. Same header layout (magic "SIDONTBC") and offsets;
// each ruler becomes one u64 holding its K-4 interior marks m2..m_{K-3} (one byte each, increasing), since
// marks 0, m1, m_{K-2}, L are the bucket key. Within a bucket entries are sorted by (m2, m3, ...).
#include <bits/stdc++.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
using namespace std; typedef unsigned __int128 u128; typedef uint64_t u64;
int main(int argc, char** argv) {
  int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
  const u64* h = (const u64*)mmap(nullptr, st.st_size, PROT_READ, MAP_SHARED, fd, 0);
  if (h[0] != 0x5349444f4e544142ULL) { fprintf(stderr, "bad magic\n"); return 1; }
  int K = h[1]; u64 count = h[3]; const u64* off = h + 4; const unsigned char* masks = (const unsigned char*)(off + (size_t)128 * 128 * 128 + 1);
  if (K < 4 || K > 12) { fprintf(stderr, "K must be 4..12\n"); return 1; }
  vector<u64> ent(count);
  for (size_t key = 0; key < (size_t)128 * 128 * 128; key++) {
    u64 lo = off[key], hi = off[key + 1]; if (lo == hi) continue;
    int L = key >> 14, m1 = (key >> 7) & 127, mK2 = key & 127;
    for (u64 i = lo; i < hi; i++) {
      u128 m; memcpy(&m, masks + 16 * i, 16);
      u128 in = m & ~((u128)1 | ((u128)1 << m1) | ((u128)1 << mK2) | ((u128)1 << L));
      u64 e = 0; int j = 0; for (u128 y = in; y; y &= y - 1, j++) { u64 lo64 = (u64)y; int x = lo64 ? __builtin_ctzll(lo64) : 64 + __builtin_ctzll((u64)(y >> 64)); e |= (u64)x << (8 * j); }
      if (j != K - 4) { fprintf(stderr, "bad ruler at %llu\n", (unsigned long long)i); return 1; }
      ent[i] = e;
    }
    // sort by (m2, m3, ...): compare byte 0 first, i.e. byte-reversed order
    sort(ent.begin() + lo, ent.begin() + hi, [](u64 a, u64 b) { return __builtin_bswap64(a) < __builtin_bswap64(b); });
  }
  FILE* f = fopen(argv[2], "wb"); u64 hdr[4] = {0x5349444f4e544243ULL, (u64)K, h[2], count};
  fwrite(hdr, 8, 4, f); fwrite(off, 8, (size_t)128 * 128 * 128 + 1, f); fwrite(ent.data(), 8, count, f); fclose(f);
  printf("K=%d Lmax=%llu count=%llu\n", K, (unsigned long long)h[2], (unsigned long long)count);
}
