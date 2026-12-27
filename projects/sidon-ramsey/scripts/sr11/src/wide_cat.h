// wide_cat.h -- members of CostCat, wide builds only (included from leaf_costw.h inside the struct).
// setW: the point costs alone (no catalogue). buildFile: a catalogue read from a list file alone, for sizes without a ruler table
// (13 marks do not fit the compact table format, and no table holds lengths >= 128).
// File = the format of long_sets.cpp: header "n t Lmin Kmax count", then count lines "cost x1 .. xt". Used alone, the file must hold EVERY Sidon
// t-subset of [n] of cost <= Kmax; Lmin <= G(t) in the header says that no span is left out. K is lowered to Kmax. Every set is checked here:
// t points of [n], Sidon, cost as stated. Completeness is the word of the header and cannot be checked here.
void setW(int n_) { n = n_; memset(w, 0, sizeof w); int half = max(1, (n - 1) / 2); for (int x = 1; x <= n; x++) w[PIX(x)] = U[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)]; }
// tmp (cost, set) -> the sorted arrays; K must be set. False if a set occurs twice.
bool fill() {
  std::sort(tmp.begin(), tmp.end());
  for (size_t i = 1; i < tmp.size(); i++) if (tmp[i].second == tmp[i - 1].second) return false;
  const size_t N = tmp.size(); WV_RESIZE(N + 8, 0); cost.resize(N); endOf.assign(K + 1, 0);
  for (size_t i = 0; i < N; i++) { WV_PUT(i, tmp[i].second); cost[i] = tmp[i].first; endOf[cost[i]] = i + 1; }
  for (int c = 1; c <= K; c++) endOf[c] = max(endOf[c], endOf[c - 1]);
  return true; }
bool buildFile() {
  if (longFile.empty()) return false;
  FILE* f = fopen(longFile.c_str(), "r"); int h[5]; if (!f) return false;
  if (fscanf(f, "%d %d %d %d %d", h, h + 1, h + 2, h + 3, h + 4) != 5 || h[0] != n || h[1] != t) { fclose(f); return false; }
  if (h[2] > GOL[t]) { printf("cost: %s holds spans >= %d only and there is no table for t = %d\n", longFile.c_str(), h[2], t); exit(2); }
  if (K > h[3]) K = h[3]; fileUsed = true; tmp.clear(); long long nr = 0;
  for (int i = 0; i < h[4]; i++) { int q, x; u128 S = 0; if (fscanf(f, "%d", &q) != 1) { printf("cost: short file\n"); exit(2); }
    for (int j = 0; j < t; j++) { if (fscanf(f, "%d", &x) != 1 || x < 1 || x > n) { printf("cost: bad file\n"); exit(2); } S |= B(PIX(x)); }
    if (pc(S) != t || !isSidon(S) || costOf(S) != q) { printf("cost: bad set in file\n"); exit(2); }
    nr++; if (q <= K) tmp.push_back({q, S}); }
  fclose(f); if (!fill()) { printf("cost: a set is listed twice in %s\n", longFile.c_str()); exit(2); } const size_t N = cost.size();
  printf("cost: %zu Sidon %d-sets of cost <= %d in [%d], least cost %d; no table, read from %s alone (%lld sets, complete up to cost %d by its header) (%.1f s)\n",
         N, t, K, n, N ? cost[0] : -1, longFile.c_str(), nr, h[3], secs()); tmp.clear(); tmp.shrink_to_fit();
  return true; }
