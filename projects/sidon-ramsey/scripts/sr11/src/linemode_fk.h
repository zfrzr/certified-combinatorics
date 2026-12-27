// linemode_fk.h -- members of FamKernel, wide builds with -DFINDRUN only (included from pair_famw.h inside the struct). Line mode: see wide_main.h.
// recL is recG (the rule for any mix of class sizes) without the span positions, with its own size table (lT, lC, lCat: one row's sizes), and with:
//  * exact counting. A split has one canonical path: at a node the branch is the least size index i whose cheapest remaining class costs <= y[i],
//    and the class taken is the first remaining class of that size in list order (cost, mask). recG tests the last class directly, so a split can
//    also be met on a path that leaves behind a class which should have been taken earlier. lnAfter() rejects exactly those paths: a class still
//    to come of size i must cost >= lb[i] (lb carries "not cheaper than the class taken before it" and the y[j] + 1 of the branches passed) and,
//    at equal cost, come after the last class taken of that size. The same test is applied to every class of each split found below a node that
//    is handed to the SF engine (which lists every split of that node once, linemode_sf.h). So each split of the row is counted exactly once.
//  * a list that reaches cost 100 t holds every t-set (a point costs at most 100), so it covers any bound: without this a row's own complete
//    list (LINELOCAL, K = 100 t) was taken to stop short whenever the bound, which also carries the cost of the classes of sizes that have no
//    list, passed 100 t, and the node went to the SF engine with a class of that size still to place (exact, but slow). Fixed 2026-12-25 20:30Z;
//    the binaries in bin/ are older than this fix, those in bin/line2/ have it.
//  * limited mode (lnLimit): of a size with a list only classes of cost <= K_i exist. Then every remaining class of such a size is in its list, so a
//    node whose caps exceed the lists is not handed over: the branches with y[i] = K_i cover it. Sizes without a list are not limited: when only
//    such sizes remain the node goes to the SF engine, as in a complete run. The count is exactly the number of splits whose classes of the
//    limited sizes all lie within the limits.
int lQ = 0, lT[8], lC[8], lMin[8]; const CostCat* lCat[8] = {nullptr};
bool lnCount = false, lnLimit = false; long long lnSols = 0, lnTests = 0, lnHand = 0; u128 lnPrev[8], lnPath[16], lnWit[16]; int lnPrevC[8], lnWitN = 0; bool lnHas[8];
bool lnAfter(int i, int cst, const u128& X, const int* lb) const { if (cst < lb[i] || (lnLimit && lCat[i]->K >= 0 && cst > lCat[i]->K)) return false; return !lnHas[i] || cst > lnPrevC[i] || lnPrev[i] < X; }
bool lnStock(int k, const u128& U, const int* c, const int* lb) {
  for (int i = 0; i < 16; i++) stock->cnt[i] = 0;
  stock->nleft = 0; for (int i = 0; i < lQ; i++) { stock->cnt[lT[i]] += c[i]; stock->nleft += c[i]; }
  if (!lnCount) { if (!stock->runCnt(U)) return false; lnSols++; lnWitN = 0; for (int j = 0; j < k; j++) lnWit[lnWitN++] = lnPath[j]; for (int j = 0; j < stock->nout; j++) lnWit[lnWitN++] = stock->out[j]; return true; }
  std::function<bool(const u128*, int)> cb = [&](const u128* cl, int m) { for (int j = 0; j < m; j++) { const int sz = pc(cl[j]); int i = 0; while (lT[i] != sz) i++; if (!lnAfter(i, lCat[0]->costOf(cl[j]), cl[j], lb)) return false; } return true; };
  lnSols += stock->countCnt(U, &cb); return false; }
bool recL(int k, const u128& U, int W, const int* c, const int* lb, int left) {
  nRec++;
  if (left == 1) { int i = 0; while (!c[i]) i++; lnTests++; if (pc(U) != lT[i] || !isSidon(U) || !lnAfter(i, W, U, lb)) return false;
    lnSols++; if (lnCount) return false; lnWitN = 0; for (int j = 0; j < k; j++) lnWit[lnWitN++] = lnPath[j]; lnWit[lnWitN++] = U; return true; }
  int S = 0; for (int i = 0; i < lQ; i++) S += c[i] * lb[i]; if (S > W) return false;
  int y[8], last = -1; bool done = false; for (int i = 0; i < lQ; i++) y[i] = lb[i] - 1;
  for (int i = 0; i < lQ && !done; i++) { const int K = lCat[i]->K; if (!c[i] || K < lb[i]) continue; const int rest = S - c[i] * lb[i], q = (W - rest) / c[i]; last = i; if (q <= K || K >= 100 * lT[i]) { y[i] = min(q, K); done = true; } else { y[i] = K; S = rest + c[i] * (K + 1); } }   // K >= 100 t: no t-set costs more, the list holds them all
  if (!done) { bool listed = false; if (lnLimit) for (int i = 0; i < lQ; i++) if (c[i] && lCat[i]->K >= 0) { if (lCat[i]->K < lb[i]) return false; listed = true; }
    if (!listed) { handed++; lnHand++; return lnStock(k, U, c, lb); } }
  int c2[8], l2[8]; for (int i = 0; i < lQ; i++) { c2[i] = c[i]; l2[i] = lb[i]; }
  for (int i = 0; i <= last; i++) {
    if (!c[i] || y[i] < lb[i]) continue;
    LazyList& Q = gl[k][i]; Q.need(y[i]); const int e = Q.upto(y[i]); scan2 += e; c2[i] = c[i] - 1;
    int R = 0; for (int j = 0; j < lQ; j++) if (j != i) R += c[j] * l2[j];
    const u128 sP = lnPrev[i]; const int sC = lnPrevC[i]; const bool sH = lnHas[i]; lnHas[i] = true;
    for (int q = 0; q < e; q++) { const u128 z = Q.at(q); const int v = Q.L.tag[q]; if (R + c[i] * v > W) break; hits++; const u128 V = U & ~z; l2[i] = v; lnPrev[i] = z; lnPrevC[i] = v; lnPath[k] = z;
      if (left > 2) for (int j = 0; j < lQ; j++) if (c2[j] && lCat[j]->K >= 0) { if (j == i) gl[k + 1][j].reset(&Q, q + 1, v - 1, ~V); else gl[k + 1][j].reset(&gl[k][j], j < i ? gl[k][j].upto(y[j]) : 0, j < i ? y[j] : -1, ~V); }
      if (recL(k + 1, V, W - v, c2, l2, left - 1)) { lnPrev[i] = sP; lnPrevC[i] = sC; lnHas[i] = sH; return true; } }
    lnPrev[i] = sP; lnPrevC[i] = sC; lnHas[i] = sH;
    c2[i] = c[i]; l2[i] = max(lb[i], y[i] + 1); }
  return false;
}
