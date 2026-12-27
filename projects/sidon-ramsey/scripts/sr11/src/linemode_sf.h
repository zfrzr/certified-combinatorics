// linemode_sf.h -- members of LeafSolver, wide builds only (included from pack_v3w.cpp inside the struct).
// SF count mode. countCnt(R, cb) = the number of splits of R into Sidon sets with the class counts cnt[] (nleft >= 2), each split once.
// The SF search takes the classes in increasing key order (length, size, place in the list of that length and size) and tests the last one
// directly. In count mode the last class must also be later in key order than the class taken before it (a held class, --sflast, is exempt:
// it is always the last one). Then a split is met on exactly one path, the one that takes its classes in key order, and no bound cuts that path
// (that is the completeness argument of the SF engine). Two disjoint sets of the same length and size are listed in the order of their minima,
// so the tie is settled by the minimum. cb, if given, sees the classes of each split and says whether it counts.
// The node cap (--sfcap) must be off, because the fallback engines do not count.
bool sfCount = false; long long sfSols = 0, sfLastTests = 0; int sfPrevMin = -1; std::function<bool(const u128*, int)>* sfCb = nullptr;
bool sfLater(const u128& U, int tt, int lmin, int tmin) const {
  if (tt == sfHold) return true;
  const int len = top128(U) - ctz128(U);
  if (len != lmin) return len > lmin;
  if (tt != tmin) return tt > tmin;
  return ctz128(U) > sfPrevMin; }
bool sfLast1(const u128& R, int lmin, int tmin) {
  int tt = 1; while (!cnt[tt]) tt++; sfLastTests++;
  if (pc(R) != tt || !isSidon(R) || !sfLater(R, tt, lmin, tmin)) return false;
  out[nout] = R; if (!sfCb || (*sfCb)(out, nout + 1)) sfSols++;
  return false; }
#if defined(__BMI2__)
bool cLast1(u64 R, int lev, int lmin, int tmin) {
  int tt = 1; while (!cnt[tt]) tt++; sfLastTests++;
  if (__builtin_popcountll(R) != tt) return false;
  const u128 U = decomp(R); if (!isSidon(U) || !sfLater(U, tt, lmin, tmin)) return false;
  for (int i = 0; i < lev; i++) out[i] = decomp(cOut[i]);
  out[lev] = U; if (!sfCb || (*sfCb)(out, lev + 1)) sfSols++;
  return false; }
#endif
long long countCnt(const u128& R, std::function<bool(const u128*, int)>* cb) {
  if (!(sfMin > 0 && nleft >= sfMin) || sfCap != LLONG_MAX) { fprintf(stderr, "count mode needs the SF engine (--sf >= 1, at least that many classes) without a node cap\n"); exit(2); }
  sfCount = true; sfSols = 0; sfCb = cb; sfPrevMin = -1; runCnt(R); sfCount = false; sfCb = nullptr; return sfSols; }
