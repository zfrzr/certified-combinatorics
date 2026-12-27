// rcov.cpp -- complete search of one leaf whose classes all have one size: in how many ways is the free set F (b*s points
// of [n]) a union of b disjoint Sidon s-sets? A test bed for pruning ideas, and a second program for the leaves of the top
// shape of an exclusion run. Shares no code with pack_v3. Three searches that must give the same count:
//   base   the cost rule as the production program uses it (Stevens 2026, SR(8) = 83, Sec. 3): take the classes in the order
//          (cost, points); with r classes left on weight W the cheapest costs at most floor(W / r); candidates come from the
//          list of ALL Sidon s-sets of [n] of cost <= K; the last class is whatever is left. A node whose cap exceeds K is
//          searched by colouring the points (complete, no list).
//   A      all b classes cost at most K: exact cover over the listed sets, branching on the point that the fewest listed
//          sets contain (every point must lie in a listed set, so a point without one ends the branch).
//   B      at least one class costs more than K: the cost rule with K + 1 taken off the budget for that class.
//   A + B = base for every K (tested on boards that have splits).
// usage: CAT=list.bin [MODES=base,A,B] [TLIM=sec] rcov n s K ROWFILE      rows "id b s s .. | x1 x2 .." (b*s free points)
//        CAT=list.bin [MODES=..] rcov n s K - x1 x2 ...                    one leaf on the command line
// output per leaf: one line per search with the count, the nodes by depth, the list entries scanned and the CPU time.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <unistd.h>
#include <sys/wait.h>
using namespace std; typedef uint64_t u;
static const int U42[42] = {100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0};
static const u HM = (1ull << 48) - 1;
static int n, s, b, K, wt[256], idxOf[256]; static vector<int> R; static u fullLo, fullHi;
static double tlim = 1e18; static clock_t tstart; static bool aborted; static long long tick;
struct Stat { long long nodes[20], filt, tests, beyond, room, colnodes; void clear() { memset(this, 0, sizeof *this); } };
static Stat st;
static vector<u> bufLo[20], bufHi[20];
static inline int pc2(u a, u c) { return __builtin_popcountll(a) + __builtin_popcountll(c); }
static inline bool timeUp() { if ((++tick & 1023) == 0 && (double)(clock() - tstart) / CLOCKS_PER_SEC > tlim) aborted = true; return aborted; }
static inline size_t filter(const u* lo, const u* hi, size_t from, size_t to, u mlo, u mhi, u* olo, u* ohi, u& clo, u& chi) {
  size_t m = 0, j = from; const __m512i vl = _mm512_set1_epi64((long long)mlo), vh = _mm512_set1_epi64((long long)mhi); __m512i ol = _mm512_setzero_si512(), oh = _mm512_setzero_si512();
  for (; j + 8 <= to; j += 8) {
    const __m512i a = _mm512_loadu_si512((const void*)(lo + j)), c = _mm512_loadu_si512((const void*)(hi + j));
    const __m512i t = _mm512_or_si512(_mm512_and_si512(a, vl), _mm512_and_si512(c, vh)); const __mmask8 k = _mm512_testn_epi64_mask(t, t);
    const __m512i ca = _mm512_maskz_compress_epi64(k, a), cb = _mm512_maskz_compress_epi64(k, c);
    _mm512_storeu_si512((void*)(olo + m), ca); _mm512_storeu_si512((void*)(ohi + m), cb); ol = _mm512_or_si512(ol, ca); oh = _mm512_or_si512(oh, cb);
    m += (size_t)__builtin_popcount((unsigned)k);
  }
  u sl = _mm512_reduce_or_epi64(ol), sh = _mm512_reduce_or_epi64(oh);
  for (; j < to; j++) if (!((lo[j] & mlo) | (hi[j] & mhi))) { olo[m] = lo[j]; ohi[m] = hi[j]; sl |= lo[j]; sh |= hi[j]; m++; }
  clo = sl; chi = sh & HM; return m;
}
static inline size_t upperIdx(const u* hi, size_t from, size_t to, long long maxc) {     // first index in [from, to) whose cost exceeds maxc
  if (maxc < 0) return from;
  size_t a = from, z = to; while (a < z) { const size_t m = (a + z) / 2; if ((long long)(hi[m] >> 48) <= maxc) a = m + 1; else z = m; } return a;
}
static bool sidon(u lo, u hi) {
  int p[130], m = 0; while (lo) { p[m++] = R[__builtin_ctzll(lo)]; lo &= lo - 1; } while (hi) { p[m++] = R[64 + __builtin_ctzll(hi)]; hi &= hi - 1; }
  u D[4] = {0, 0, 0, 0}; for (int i = 1; i < m; i++) for (int j = 0; j < i; j++) { const int d = p[i] - p[j]; if (D[d >> 6] >> (d & 63) & 1) return false; D[d >> 6] |= 1ull << (d & 63); } return true;
}
// ---------- colouring: the points of a mask into r Sidon classes of s points each, without a list ----------
struct Col {
  int pts[130], pos[130], m, r, minCost; u plo, phi; int cls[10][20], sz[10], cc[10]; u D[10][4], cl[10], ch[10]; long long found;
  void go(int i, int opened) {
    st.colnodes++; if (timeUp()) return;
    if (i == m) {
      for (int j = 0; j < r; j++) {
        if (cc[j] <= minCost) return;
        const u h = ch[j] | (u)cc[j] << 48; if (h < phi || (h == phi && cl[j] <= plo)) return;              // every class after the previous one in the order
      }
      found++; return;
    }
    const int x = pts[i], q = pos[i];
    for (int j = 0; j <= opened && j < r; j++) {
      if (j == opened) { sz[j] = 0; cc[j] = 0; cl[j] = ch[j] = 0; D[j][0] = D[j][1] = D[j][2] = D[j][3] = 0; }
      else if (sz[j] == s) continue;
      u E[4] = {D[j][0], D[j][1], D[j][2], D[j][3]}; bool ok = true;
      for (int t = 0; t < sz[j]; t++) { const int d = x - cls[j][t]; if (E[d >> 6] >> (d & 63) & 1) { ok = false; break; } E[d >> 6] |= 1ull << (d & 63); }
      if (!ok) continue;
      u S[4] = {D[j][0], D[j][1], D[j][2], D[j][3]}; memcpy(D[j], E, sizeof E); cls[j][sz[j]++] = x; cc[j] += wt[x]; if (q < 64) cl[j] |= 1ull << q; else ch[j] |= 1ull << (q - 64);
      go(i + 1, j == opened ? opened + 1 : opened);
      sz[j]--; cc[j] -= wt[x]; if (q < 64) cl[j] &= ~(1ull << q); else ch[j] &= ~(1ull << (q - 64)); memcpy(D[j], S, sizeof S);
    }
  }
  long long run(u lo, u hi, int r_, u plo_, u phi_, int minCost_) {
    m = 0; r = r_; plo = plo_; phi = phi_; minCost = minCost_; found = 0;
    for (u f = lo; f; f &= f - 1) { pos[m] = __builtin_ctzll(f); pts[m] = R[pos[m]]; m++; } for (u f = hi; f; f &= f - 1) { pos[m] = 64 + __builtin_ctzll(f); pts[m] = R[pos[m]]; m++; }
    go(0, 0); return found;
  }
};
static Col col;
// ---------- base: the cost rule ----------
static long long base(int d, const u* lo, const u* hi, size_t nc, u ulo, u uhi, int Wr, u plo, u phi) {
  const int r = b - d; st.nodes[d]++; if (timeUp()) return 0;
  const int cap = Wr / r;
  if (cap > K || r == 1) { st.beyond++; return col.run(fullLo & ~ulo, fullHi & ~uhi, r, plo, phi, -1); }
  long long cnt = 0; u* olo = bufLo[d + 1].data(); u* ohi = bufHi[d + 1].data();
  for (size_t i = 0; i < nc && !aborted; i++) {
    const int c = (int)(hi[i] >> 48); if (c > cap) break;
    const int Wn = Wr - c, rn = r - 1; const u slo = lo[i], shi = hi[i] & HM;
    if (rn == 1) {
      const u llo = fullLo & ~(ulo | slo), lhi = fullHi & ~(uhi | shi);
      if (Wn == c && !(lhi > shi || (lhi == shi && llo > slo))) continue;                                   // the last class comes after this one in the order
      st.tests++; if (sidon(llo, lhi)) cnt++;
      continue;
    }
    const long long mcl = (long long)c + (Wn - (long long)rn * c) / 2;                                      // largest cost of a later class that is taken from the list
    const size_t end = upperIdx(hi, i + 1, nc, min<long long>(K, mcl));
    u clo, chi; const size_t m = filter(lo, hi, i + 1, end, slo, shi, olo, ohi, clo, chi); st.filt += (long long)(end - i - 1);
    const u nlo = ulo | slo, nhi = uhi | shi;
    if (mcl <= K) {                                                                                           // below this node every class but the last is in the list
      if (m + 1 < (size_t)rn) continue;
      if (pc2(fullLo & ~(nlo | clo), fullHi & ~(nhi | chi)) > s) { st.room++; continue; }
    }
    cnt += base(d + 1, olo, ohi, m, nlo, nhi, Wn, slo, hi[i]);
  }
  return cnt;
}
// ---------- B: at least one class costs more than K ----------
static long long caseB(int d, const u* lo, const u* hi, size_t nc, u ulo, u uhi, int Wr, u plo, u phi) {
  const int r = b - d; st.nodes[d]++; if (timeUp()) return 0;
  long long cnt = 0;
  if ((long long)Wr >= (long long)r * (K + 1)) { st.beyond++; cnt += col.run(fullLo & ~ulo, fullHi & ~uhi, r, plo, phi, K); }   // all classes left cost more than K
  if (r == 1) return cnt;
  const long long capB = min<long long>(K, ((long long)Wr - (K + 1)) / (r - 1)); if (Wr < K + 1) return cnt;
  u* olo = bufLo[d + 1].data(); u* ohi = bufHi[d + 1].data();
  for (size_t i = 0; i < nc && !aborted; i++) {
    const int c = (int)(hi[i] >> 48); if (c > capB) break;
    const int Wn = Wr - c, rn = r - 1; const u slo = lo[i], shi = hi[i] & HM;
    if (rn == 1) { st.tests++; if (sidon(fullLo & ~(ulo | slo), fullHi & ~(uhi | shi))) cnt++; continue; }  // the last class costs Wn >= K + 1
    const long long mcl = (long long)Wn - (long long)(rn - 2) * c - (K + 1);                                // largest cost of a later class taken from the list
    const size_t end = upperIdx(hi, i + 1, nc, min<long long>(K, mcl));
    u clo, chi; const size_t m = filter(lo, hi, i + 1, end, slo, shi, olo, ohi, clo, chi); st.filt += (long long)(end - i - 1);
    const u nlo = ulo | slo, nhi = uhi | shi;
    const long long q = ((long long)Wn - (long long)rn * c) / (K + 1 - c);                                   // at most q of the classes left cost more than K
    if ((long long)m + q < rn) continue;
    if (pc2(fullLo & ~(nlo | clo), fullHi & ~(nhi | chi)) > q * s) { st.room++; continue; }
    cnt += caseB(d + 1, olo, ohi, m, nlo, nhi, Wn, slo, hi[i]);
  }
  return cnt;
}
// ---------- A: every class is in the list; branch on the point that the fewest listed sets contain ----------
static long long caseA(int r, u rlo, u rhi, const u* lo, const u* hi, size_t nc, int Wr, int depth) {
  st.nodes[depth]++; if (timeUp()) return 0;
  if (r == 1) return nc >= 1 ? 1 : 0;                                                                         // a listed set inside the s points left is those points
  if (nc < (size_t)r) return 0;
  const long long cmin = (long long)(hi[0] >> 48), cmax = (long long)(hi[nc - 1] >> 48);
  if (Wr < r * cmin || Wr > r * cmax) return 0;
  u cl[26], ch[26]; int top = -1;
  for (size_t j = 0; j < nc; j++) {
    u a = lo[j], c = hi[j] & HM;
    for (int k = 0; a | c; k++) { if (k > top) { top = k; cl[k] = ch[k] = 0; } const u ta = cl[k] & a, tc = ch[k] & c; cl[k] ^= a; ch[k] ^= c; a = ta; c = tc; }
  }
  st.filt += (long long)nc;
  u orl = 0, orh = 0; for (int k = 0; k <= top; k++) { orl |= cl[k]; orh |= ch[k]; }
  if ((rlo & ~orl) | (rhi & ~orh)) { st.room++; return 0; }                                                 // a point that no listed set contains
  u ml = rlo, mh = rhi; for (int k = top; k >= 0; k--) { const u zl = ml & ~cl[k], zh = mh & ~ch[k]; if (zl | zh) { ml = zl; mh = zh; } }
  const u bl = ml ? ml & (~ml + 1) : 0, bh = ml ? 0 : mh & (~mh + 1);
  u* olo = bufLo[depth + 1].data(); u* ohi = bufHi[depth + 1].data(); long long cnt = 0;
  for (size_t i = 0; i < nc && !aborted; i++) if ((lo[i] & bl) | (hi[i] & bh)) {
    const long long Wn = Wr - (long long)(hi[i] >> 48); if (Wn < (r - 1) * cmin || Wn > (r - 1) * cmax) continue;
    const u slo = lo[i], shi = hi[i] & HM; u clo, chi; const size_t m = filter(lo, hi, 0, nc, slo, shi, olo, ohi, clo, chi); st.filt += (long long)nc;
    cnt += caseA(r - 1, rlo & ~slo, rhi & ~shi, olo, ohi, m, (int)Wn, depth + 1);
  }
  return cnt;
}
static void show(const char* name, long long cnt, double sec) {
  printf("  %-5s count %lld%s; nodes", name, cnt, aborted ? " (STOPPED at the time limit: not complete)" : ""); for (int d = 0; d < b + 1; d++) printf(" %lld", st.nodes[d]);
  printf("; list entries scanned %lld; last-class tests %lld; cut for room %lld; nodes coloured without the list %lld (colour nodes %lld); cpu %.3f s\n", st.filt, st.tests, st.room, st.beyond, st.colnodes, sec);
}
int main(int ac, char** v) {
  if (ac < 5) { fprintf(stderr, "usage: CAT=list.bin [MODES=base,A,B] [TLIM=sec] rcov n s K ROWFILE|- [x1 x2 ..]\n"); return 2; }
  n = atoi(v[1]); s = atoi(v[2]); K = atoi(v[3]); const char* cat = getenv("CAT"); if (!cat) { fprintf(stderr, "CAT=file is needed\n"); return 2; }
  const string modes = getenv("MODES") ? getenv("MODES") : "base,A,B"; if (getenv("TLIM")) tlim = atof(getenv("TLIM"));
  if (n > 254 || s > 16) { fprintf(stderr, "n <= 254, s <= 16\n"); return 2; }
  const int half = max(1, (n - 1) / 2); for (int x = 1; x <= n; x++) wt[x] = U42[(int)floor(min(x - 1, n - x) * 40.0 / half + 0.5)];
  // the list file, kept in memory as it is (16 bytes a set)
  vector<unsigned char> img; long long nrec = 0; int fileK = 0;
  { FILE* f = fopen(cat, "rb"); if (!f) { perror(cat); return 2; } unsigned char hd[16];
    if (fread(hd, 1, 16, f) != 16 || memcmp(hd, "SIDC", 4) || hd[4] != s || hd[5] != n) { fprintf(stderr, "%s: not a list of %d-sets of [%d]\n", cat, s, n); return 2; }
    fileK = hd[6] | hd[7] << 8; memcpy(&nrec, hd + 8, 8); if (K > fileK) { fprintf(stderr, "the list file reaches cost %d only\n", fileK); return 2; }
    img.resize((size_t)nrec * 16); if (fread(img.data(), 16, (size_t)nrec, f) != (size_t)nrec) { fprintf(stderr, "%s: short file\n", cat); return 2; } fclose(f); }
  printf("# rcov [%d], classes of %d, list %s: %lld sets, complete to cost %d; K = %d\n", n, s, cat, nrec, fileK, K);
  vector<pair<string, vector<int>>> rows;
  if (strcmp(v[4], "-")) { ifstream in(v[4]); string l; while (getline(in, l)) { if (l.empty() || l[0] == '#') continue; const size_t bar = l.find('|'); if (bar == string::npos) continue;
      istringstream a(l.substr(0, bar)), c(l.substr(bar + 1)); string id; a >> id; vector<int> p; int x; while (c >> x) p.push_back(x); rows.push_back({id, p}); } }
  else { vector<int> p; for (int i = 5; i < ac; i++) p.push_back(atoi(v[i])); rows.push_back({"cmd", p}); }
  // PROCS=k OUT=prefix: k processes share the list in memory; process j takes the rows j, j + k, .. and writes prefix.j (the search is untouched)
  if (getenv("PROCS") && getenv("OUT")) { const int k = atoi(getenv("PROCS")); int me = -1; fflush(stdout);
    for (int j = 0; j < k && me < 0; j++) if (fork() == 0) me = j;
    if (me < 0) { int st2, bad = 0; while (wait(&st2) > 0) bad |= st2; printf("# all %d processes ended, status %d\n", k, bad); return bad ? 1 : 0; }
    if (!freopen((string(getenv("OUT")) + "." + to_string(me)).c_str(), "w", stdout)) return 2;
    vector<pair<string, vector<int>>> mine; for (size_t q = me; q < rows.size(); q += k) mine.push_back(rows[q]); rows.swap(mine); }
  for (auto& row : rows) {
    R = row.second; sort(R.begin(), R.end());
    if (R.empty() || R.size() > 112 || R.size() % s || R.back() > n || R[0] < 1 || adjacent_find(R.begin(), R.end()) != R.end()) { printf("LEAF %s: bad points (%zu)\n", row.first.c_str(), R.size()); continue; }
    b = (int)R.size() / s; if (b < 2 || b > 9) { printf("LEAF %s: 2 to 9 classes\n", row.first.c_str()); continue; }
    memset(idxOf, -1, sizeof idxOf); int W = 0; for (size_t q = 0; q < R.size(); q++) { idxOf[R[q]] = (int)q; W += wt[R[q]]; }
    fullLo = R.size() >= 64 ? ~0ull : (1ull << R.size()) - 1; fullHi = R.size() <= 64 ? 0 : (1ull << (R.size() - 64)) - 1;
    const clock_t c0 = clock(); vector<pair<u, u>> raw;                                                       // (hi with the cost on top, lo): sorts by cost, then points
    for (long long q = 0; q < nrec; q++) { const unsigned char* r = &img[(size_t)q * 16]; const int c = r[0] | r[1] << 8; if (c > K) continue;
      u lo = 0, hi = 0; bool ok = true; for (int j = 0; j < s; j++) { const int z = idxOf[r[2 + j]]; if (z < 0) { ok = false; break; } if (z < 64) lo |= 1ull << z; else hi |= 1ull << (z - 64); }
      if (ok) raw.push_back({hi | (u)c << 48, lo}); }
    sort(raw.begin(), raw.end()); const size_t N = raw.size(); vector<u> Llo(N + 16, 0), Lhi(N + 16, 0); for (size_t q = 0; q < N; q++) { Lhi[q] = raw[q].first; Llo[q] = raw[q].second; }
    for (int d = 0; d < 20; d++) { bufLo[d].assign(N + 16, 0); bufHi[d].assign(N + 16, 0); }
    printf("LEAF %s: %zu points, %d classes of %d, weight %d, cap %d; %zu listed sets inside (cost %d to %d), list made in %.2f s\n", row.first.c_str(), R.size(), b, s, W, W / b, N,
           N ? (int)(Lhi[0] >> 48) : 0, N ? (int)(Lhi[N - 1] >> 48) : 0, (double)(clock() - c0) / CLOCKS_PER_SEC);
    long long cb = -1, ca = -1, cbb = -1; bool okAll = true;
    if (modes.find("base") != string::npos) { st.clear(); aborted = false; tstart = clock(); cb = base(0, Llo.data(), Lhi.data(), N, 0, 0, W, 0, 0); show("base", cb, (double)(clock() - tstart) / CLOCKS_PER_SEC); okAll &= !aborted; }
    if (modes.find("A") != string::npos) { st.clear(); aborted = false; tstart = clock(); ca = caseA(b, fullLo, fullHi, Llo.data(), Lhi.data(), N, W, 0); show("A", ca, (double)(clock() - tstart) / CLOCKS_PER_SEC); okAll &= !aborted; }
    if (modes.find("B") != string::npos) { st.clear(); aborted = false; tstart = clock(); cbb = caseB(0, Llo.data(), Lhi.data(), N, 0, 0, W, 0, 0); show("B", cbb, (double)(clock() - tstart) / CLOCKS_PER_SEC); okAll &= !aborted; }
    if (cb >= 0 && ca >= 0 && cbb >= 0 && okAll) printf("  %s base %lld, A + B %lld\n", cb == ca + cbb ? "AGREE" : "DIFFER", cb, ca + cbb);
    fflush(stdout);
  }
}
