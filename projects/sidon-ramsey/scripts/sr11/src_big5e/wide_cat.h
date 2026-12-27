// wide_cat.h -- members of CostCat, wide builds only (included from leaf_costw.h inside the struct).
// setW: the point costs alone (no catalogue). buildFile: a catalogue read from a list file alone, for sizes without a ruler table
// (13 marks do not fit the compact table format, and no table holds lengths >= 128).
// File = the format of long_sets.cpp: header "n t Lmin Kmax count", then count lines "cost x1 .. xt". Used alone, the file must hold EVERY Sidon
// t-subset of [n] of cost <= Kmax; Lmin <= G(t) in the header says that no span is left out. K is lowered to Kmax. Every set is checked here:
// t points of [n], Sidon, cost as stated. Completeness is the word of the header and cannot be checked here.
void setW(int n_) { n = n_; memset(w, 0, sizeof w); int half = max(1, (n - 1) / 2); for (int x = 1; x <= n; x++) w[PIX(x)] = U[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)]; }
// ---- BIG5B: fast load of a list file. The arrays built are those of the old loader: the same (cost, set) pairs, sorted by (cost, set). ----
bool lastFast = false; int lastLoadT = 1;
static int loadThreads() { const char* e = getenv("LOADTHREADS"); int T = e ? atoi(e) : catLoadThreads; return T < 1 ? 1 : T > 64 ? 64 : T; }
template <class Fn> static void loadPar(int T, Fn fn) { std::vector<std::thread> th; for (int i = 1; i < T; i++) th.emplace_back(fn, i); fn(0); for (auto& x : th) x.join(); }
// the whole pages inside [a, b) of the mapped file are released from this process (they stay in the page cache): keeps the resident size small
static void dropPages(const char* a, const char* b) { const uintptr_t pg = (uintptr_t)sysconf(_SC_PAGESIZE), s = ((uintptr_t)a + pg - 1) / pg * pg, e = (uintptr_t)b / pg * pg; if (e > s) madvise((void*)s, e - s, MADV_DONTNEED); }
// The cnt set lines after the header of the open list file f are read in parallel pieces. Only the plain format is accepted: the header line ends
// right after its fifth number, then exactly cnt lines "cost x1 .. xt" (decimal digits, one blank between two numbers, '\n' after the last) and
// nothing behind them. Every set gets the checks of the old loop (x in 1..n, t points, Sidon, cost as stated). keep(q, S) is the caller's filter.
// On success the kept sets are appended to tmp in file order, kept = their number, kmin = their least cost, and true is returned.
// In every other case (another layout, fewer or more lines, a bad number or set, no mapping, SLOWLOAD set) tmp is left as it was and false is
// returned: the caller then runs the old loop from the same file position, which reads and reports exactly as before.
template <class Keep> bool fastRead(FILE* f, long long cnt, Keep keep, long long& kept, int& kmin) {
  kept = 0; kmin = INT_MAX; lastFast = false; if (getenv("SLOWLOAD") || cnt < 0) return false;
  const long pos = ftell(f); const int fd = fileno(f); struct stat st; if (pos < 0 || fd < 0 || fstat(fd, &st) != 0 || (long long)st.st_size <= pos) return false;
  const size_t size = (size_t)st.st_size; void* mp = mmap(nullptr, size, PROT_READ, MAP_PRIVATE, fd, 0); if (mp == MAP_FAILED) return false;
  const char* d = (const char*)mp; const size_t beg = (size_t)pos + 1; bool ok = d[pos] == '\n' && d[size - 1] == '\n';
  const int T = loadThreads(); std::vector<size_t> cut(T + 1, size); cut[0] = beg; std::vector<long long> ln(T, 0), off(T + 1, 0);
  if (ok) { for (int i = 1; i < T; i++) { size_t p = beg + (size - beg) / T * i; if (p < cut[i - 1]) p = cut[i - 1]; while (p < size && d[p - 1] != '\n') p++; cut[i] = p; }
    loadPar(T, [&](int i) { long long c = 0; const char* p = d + cut[i]; const char* e = d + cut[i + 1]; while (p < e) { const char* q = (const char*)memchr(p, '\n', e - p); if (!q) break; c++; p = q + 1; } ln[i] = c; });
    long long L = 0; for (int i = 0; i < T; i++) { off[i] = L; L += ln[i]; } if (L != cnt) ok = false;
    madvise(mp, size, MADV_DONTNEED); }   // the counting pass has mapped the whole file: release it before tmp grows
  const size_t base = tmp.size(); std::atomic<bool> bad(false); std::vector<long long> kc(T, 0); std::vector<int> km(T, INT_MAX);
  if (ok) { tmp.resize(base + (size_t)cnt);
    loadPar(T, [&](int i) { const char* p = d + cut[i]; const char* e = d + cut[i + 1]; const char* done = p; std::pair<int, u128>* o = tmp.data() + base + off[i]; long long k = 0; int m = INT_MAX;
      for (long long r = 0; r < ln[i] && !bad.load(std::memory_order_relaxed); r++, o++) {
        if (p - done >= (32 << 20)) { dropPages(done, p); done = p; }
        int q = 0; u128 S = 0; bool good = true;
        for (int j = 0; j <= t && good; j++) { int v = 0, dg = 0; while (p < e && *p >= '0' && *p <= '9' && dg < 10) { v = v * 10 + (*p - '0'); p++; dg++; }
          if (dg == 0 || dg > 9 || p >= e || *p != (j < t ? ' ' : '\n')) { good = false; break; } p++;
          if (j == 0) q = v; else if (v < 1 || v > n) good = false; else S |= B(PIX(v)); }
        if (!good || pc(S) != t || !isSidon(S) || costOf(S) != q) { bad.store(true); break; }
        if (keep(q, S)) { o->first = q; o->second = S; k++; if (q < m) m = q; } else { o->first = INT_MAX; o->second = S; } }
      kc[i] = k; km[i] = m; }); }
  munmap(mp, size);
  if (!ok || bad.load()) { if (tmp.size() > base) tmp.resize(base); return false; }
  long long k = 0; for (int i = 0; i < T; i++) { k += kc[i]; kmin = std::min(kmin, km[i]); }
  if (k != cnt) { size_t wr = base; for (size_t r = base; r < tmp.size(); r++) if (tmp[r].first != INT_MAX) { if (wr != r) tmp[wr] = tmp[r]; wr++; } tmp.resize(wr); }
  kept = k; lastFast = true; lastLoadT = T; return true; }
// tmp sorted by (cost, set), the order of std::sort on the pairs: the pairs are moved into their cost buckets in place, then every bucket is
// sorted with std::sort on its own (the buckets in parallel). SLOWLOAD=1: one std::sort over all, as before.
void sortTmp() {
  const size_t N = tmp.size(); const int T = loadThreads(); if (getenv("SLOWLOAD") || N < 4096) { std::sort(tmp.begin(), tmp.end()); return; }
  int lo = INT_MAX, hi = INT_MIN; for (size_t i = 0; i < N; i++) { lo = std::min(lo, tmp[i].first); hi = std::max(hi, tmp[i].first); }
  if ((long long)hi - lo >= (1 << 22)) { std::sort(tmp.begin(), tmp.end()); return; }
  const int nb = hi - lo + 1; std::vector<size_t> st(nb + 1, 0); for (size_t i = 0; i < N; i++) st[tmp[i].first - lo + 1]++; for (int b = 0; b < nb; b++) st[b + 1] += st[b];
  std::vector<size_t> head(st.begin(), st.begin() + nb);
  for (int b = 0; b < nb; b++) { const size_t end = st[b + 1]; while (head[b] < end) { std::pair<int, u128>& e = tmp[head[b]]; const int c = e.first - lo; if (c == b) head[b]++; else std::swap(e, tmp[head[c]++]); } }
  std::vector<int> ord(nb); for (int b = 0; b < nb; b++) ord[b] = b; std::sort(ord.begin(), ord.end(), [&](int a, int b) { const size_t x = st[a + 1] - st[a], y = st[b + 1] - st[b]; return x != y ? x > y : a < b; });
  std::atomic<int> next(0); loadPar(T, [&](int) { for (int i; (i = next.fetch_add(1)) < nb;) { const int b = ord[i]; std::sort(tmp.begin() + st[b], tmp.begin() + st[b + 1]); } }); }
// checksum of the catalogue in memory: every set with its cost in array order, then the cost index, size and limit
unsigned long long sum64() const { unsigned long long h = 0x9E3779B97F4A7C15ULL ^ (unsigned long long)cost.size(); auto mix = [&](unsigned long long x) { h = (h ^ x) * 0xFF51AFD7ED558CCDULL; h ^= h >> 32; };
  for (size_t i = 0; i < cost.size(); i++) { const u128 s = WV_GET((*this), i); mix((unsigned long long)(long long)cost[i]); for (int j = 0; j < NW; j++) mix(s.w[j]); }
  for (size_t c = 0; c < endOf.size(); c++) mix((unsigned long long)(long long)endOf[c]); mix((unsigned long long)(long long)t); mix((unsigned long long)(long long)K); return h; }
void sayLoad() const { char how[96]; if (!fileUsed) snprintf(how, sizeof how, "no list file"); else if (lastFast) snprintf(how, sizeof how, "list file read by the fast loader, %d threads", lastLoadT); else snprintf(how, sizeof how, "list file read by the old loader");
  printf("cost: checksum %016llx of the %zu sets of size %d, their costs and the cost index (%s)\n", sum64(), cost.size(), t, how); }
// tmp (cost, set) -> the sorted arrays; K must be set. False if a set occurs twice.
bool fill() {
  sortTmp();   // BIG5B (was std::sort(tmp.begin(), tmp.end()))
  for (size_t i = 1; i < tmp.size(); i++) if (tmp[i].second == tmp[i - 1].second) return false;
  const size_t N = tmp.size(); WV_RESIZE(N + 8, 0); cost.resize(N); endOf.assign(K + 1, 0);
  for (size_t i = 0; i < N; i++) { WV_PUT(i, tmp[i].second); cost[i] = tmp[i].first; endOf[cost[i]] = i + 1; }
  for (int c = 1; c <= K; c++) endOf[c] = max(endOf[c], endOf[c - 1]);
  return true; }
// big5e: does the list file hold every Sidon t-subset of [n] up to its cost limit, the short ones included (by its header)?
bool fileAlone() const { FILE* f = longFile.empty() ? nullptr : fopen(longFile.c_str(), "r"); int h[5]; if (!f) return false; const bool ok = fscanf(f, "%d %d %d %d %d", h, h + 1, h + 2, h + 3, h + 4) == 5 && h[0] == n && h[1] == t && h[2] <= GOL[t]; fclose(f); return ok; }
bool buildFile() {
  if (longFile.empty()) return false;
  FILE* f = fopen(longFile.c_str(), "r"); int h[5]; if (!f) return false;
  if (fscanf(f, "%d %d %d %d %d", h, h + 1, h + 2, h + 3, h + 4) != 5 || h[0] != n || h[1] != t) { fclose(f); return false; }
  if (h[2] > GOL[t]) { printf("cost: %s holds spans >= %d only and there is no table for t = %d\n", longFile.c_str(), h[2], t); exit(2); }
  if (K > h[3]) K = h[3]; fileUsed = true; tmp.clear(); long long nr = 0;
  long long fk = 0; int fm = 0; const bool fast = fastRead(f, h[4], [&](int q, const u128&) { return q <= K; }, fk, fm); if (fast) nr = h[4];   // BIG5B: the loop below only if the fast reader declined
  if (!fast)
  for (int i = 0; i < h[4]; i++) { int q, x; u128 S = 0; if (fscanf(f, "%d", &q) != 1) { printf("cost: short file\n"); exit(2); }
    for (int j = 0; j < t; j++) { if (fscanf(f, "%d", &x) != 1 || x < 1 || x > n) { printf("cost: bad file\n"); exit(2); } S |= B(PIX(x)); }
    if (pc(S) != t || !isSidon(S) || costOf(S) != q) { printf("cost: bad set in file\n"); exit(2); }
    nr++; if (q <= K) tmp.push_back({q, S}); }
  fclose(f); if (!fill()) { printf("cost: a set is listed twice in %s\n", longFile.c_str()); exit(2); } const size_t N = cost.size();
  printf("cost: %zu Sidon %d-sets of cost <= %d in [%d], least cost %d; no table, read from %s alone (%lld sets, complete up to cost %d by its header) (%.1f s)\n",
         N, t, K, n, N ? cost[0] : -1, longFile.c_str(), nr, h[3], secs()); tmp.clear(); tmp.shrink_to_fit();
  sayLoad();   // BIG5B
  return true; }
