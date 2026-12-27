// wide_main.h -- wide builds only (included from pack_v3w.cpp before main): MOVR / FIXED, and the line mode.
static int wideBoard() {     // called once M = maxSidon(n) is known; nonzero = bad setup
  if (getenv("MOVR")) { movr = atoi(getenv("MOVR")); if (movr < 1 || movr > GOLMAX) { fprintf(stderr, "bad MOVR\n"); return 2; } M = movr; }
  if (M > 15 || k > 16) { fprintf(stderr, "class size %d, %d classes: the arrays by class size and class number have 16 entries (sizes <= 15: n <= 177 or MOVR; k <= 16)\n", M, k); return 2; }
  if (getenv("FIXED")) { stringstream ss(getenv("FIXED")); int x; while (ss >> x) { if (x < 1 || x > n || (FX & PB(x))) { fprintf(stderr, "bad FIXED point %d\n", x); return 2; } FX |= PB(x); }
    ALL &= ~FX; if (useRefl && reflect(ALL) != ALL) { fprintf(stderr, "FIXED: the rest of the board is not mirror symmetric, use --norefl\n"); return 2; }
    printf("FIXED: %d points taken off the board\n", pc(FX)); }
  return 0; }
#ifdef FINDRUN
// ---- line mode:  LINEFILE=file pack n k [--threads T] [--tabdir DIR] [--notab] [--sflast 1]   (k is not used; LINEFILE=- reads standard input) ----
// One row per line of the file, in the LEAFBENCH format "id d T1 .. Td | x1 x2 ..": does the point set {x} of [n] split into d Sidon sets of sizes T1 .. Td?
// The search is the cost rule for any mix of class sizes (recL, linemode_fk.h) over one list per class size, in (cost, set) order.
//   LINELOCAL=1 | t1,t2,..   the lists of all sizes (1) or of the sizes named (e.g. LINELOCAL=13) are made per row from the row's own points: every
//                 Sidon t-subset of the row (the leaf engine's enumeration: ruler table where one is open, two-ended DFS beyond it), so no list file and
//                 no table is needed and the list is complete. With K<t> only sets of cost <= K<t> are listed. LINEMAXSETS=N (default 400000000) ends a
//                 row whose list would hold more sets ("SKIPPED"). Each thread holds its own lists.
//   RUL<t>=file   (with LINELOCAL for size t) make the row's list by one pass over a binary file of ALL t-mark Golomb rulers of length <= n - 1, both mirror
//                 images of each, t bytes per ruler (made from the text lists of rulers_fast), instead of the enumeration: the time
//                 per row no longer grows with the row. The list is complete only if the file is; the file's number of rulers and its lengths are printed,
//                 every ruler is checked to be increasing from 0, every set taken from it is checked to be Sidon, and a row that spans more than the
//                 longest ruler of the file is "SKIPPED". The file is mapped once and shared by the threads.
//   K<t>=limit [LONG<t>=file]   (e.g. K13=560 LONG13=l13.txt) for a size that is not local: its list is the catalogue of all Sidon t-subsets of [n] of
//                 cost <= limit, from the ruler table tab<t> (+ long sets, leaf_costw.h) or from a list file alone (wide_cat.h); the limit is lowered to
//                 what the inputs prove complete; one catalogue serves all rows and threads. A size with neither has no list (and cost floor 0).
//   LINECOUNT=1   count every split of the row, each once, instead of stopping at the first.
//   LINELIMIT=1   limited run: of every size with a K<t>, only classes of cost <= K<t> count; sizes without K<t> are not limited (a complete local list,
//                 or no list: the SF engine). Without LINELIMIT the run is complete: a node whose cost caps lie beyond the lists goes to the SF engine,
//                 which needs no list. Every LINE says which it was: "COMPLETE" or "LIMITED K13=.. K12=..".
//   LINELISTONLY=1  build the row's local lists, print their size and time, and do not search (the row is printed as "LISTED").
//   WITNESS=1     print the classes of the split found: "SET row : points" (checked here: disjoint Sidon sets of the stated sizes covering the row).
// The global and the local lists hold the same sets of the row in the same order, so the two ways give the same counts and the same node numbers.
// Output per row, in the order the rows finish:
//   LINE row id .. pts p sizes .. : YES|NO|COUNT c|SKIPPED|LISTED | nodes N tests T handed H sfnodes S sftests U lists L sec C listsec D | COMPLETE   or   LIMITED K13=.. K12=..
//   nodes = nodes of the list search, tests = its last-class tests, handed = nodes given to the SF engine, sfnodes / sftests = that engine's nodes and
//   last-class tests (count mode), lists = sets in the row's local lists, sec = CPU seconds of the thread on this row, of which listsec for the local lists.
static int lineMode(int nthreads) {
  const char* fn = getenv("LINEFILE"); FILE* f = strcmp(fn, "-") ? fopen(fn, "r") : stdin; if (!f) { fprintf(stderr, "LINEFILE: cannot open %s\n", fn); return 2; }
  struct Row { long long id = 0; vector<int> T; u128 R = 0; }; vector<Row> rows; char* line = nullptr; size_t cap = 0; bool needT[16] = {false};
  while (getline(&line, &cap, f) > 0) {
    char* p = line; while (*p == ' ') p++; if (*p == '#' || *p == '\n' || !*p) continue;
    Row r; char* e; r.id = strtoll(p, &e, 10); p = e; const int dd = (int)strtol(p, &e, 10); p = e; bool bad = dd < 1 || dd > 11;
    for (int j = 0; j < dd && !bad; j++) { const int t = (int)strtol(p, &e, 10); if (e == p || t < 1 || t > 15) bad = true; p = e; r.T.push_back(t); }
    char* bar = bad ? nullptr : strchr(p, '|'); if (!bar) { fprintf(stderr, "LINEFILE: bad row %zu (id d T1..Td | points; at most 11 classes of at most 15 points)\n", rows.size()); return 2; }
    for (p = bar + 1;;) { const long x = strtol(p, &e, 10); if (e == p) break; p = e; if (x < 1 || x > n || (r.R & PB((int)x))) { fprintf(stderr, "LINEFILE: bad point %ld in row %zu\n", x, rows.size()); return 2; } r.R |= PB((int)x); }
    sort(r.T.begin(), r.T.end(), greater<int>()); for (int t : r.T) needT[t] = true; rows.push_back(r); }
  if (f != stdin) fclose(f);
  const bool count = getenv("LINECOUNT") != nullptr, limit = getenv("LINELIMIT") != nullptr, wit = getenv("WITNESS") != nullptr, listOnly = getenv("LINELISTONLY") != nullptr; bool locT[16] = {false}, local = false;
  if (const char* v = getenv("LINELOCAL")) { if (!strcmp(v, "1")) for (int t = 1; t < 16; t++) locT[t] = true; else { stringstream ss(v); string tok; while (getline(ss, tok, ',')) { const int t = atoi(tok.c_str()); if (t < 1 || t > 15) { fprintf(stderr, "bad LINELOCAL\n"); return 2; } locT[t] = true; } } }
  for (int t = 1; t < 16; t++) local |= locT[t] && needT[t];
  const size_t maxSets = getenv("LINEMAXSETS") ? (size_t)atoll(getenv("LINEMAXSETS")) : 400000000;
  if (count) sfCap = LLONG_MAX;
  static const unsigned char* rulP[16]; static size_t rulN[16]; static int rulMax[16];
  static CostCat cat[16]; static int capT[16]; string lim;
  for (int t = 15; t >= 1; t--) if (needT[t]) {
    const string e = "K" + to_string(t), l = "LONG" + to_string(t); const int K = getenv(e.c_str()) ? atoi(getenv(e.c_str())) : -1; capT[t] = K;
    if (useTab && t >= 4 && tabs[t].K == 0) openTab(t);
    if (tabs[t].K) printf("table t=%d: %llu rulers, length <= %d\n", t, (unsigned long long)tabs[t].count, tabs[t].Lmax);
    if (K >= 0 && !locT[t]) { if (useTab && t > 10 && tabs[t - 2].K == 0) openTab(t - 2); if (getenv(l.c_str())) cat[t].longFile = getenv(l.c_str()); cat[t].build(n, t, K); cat[t].t = t; }
    else { cat[t].setW(n); cat[t].t = t; cat[t].K = locT[t] ? (K >= 0 ? K : 100 * t) : -1; }
    if (const char* rf = locT[t] ? getenv(("RUL" + to_string(t)).c_str()) : nullptr) {
      const int fd = open(rf, O_RDONLY); struct stat st; if (fd < 0 || fstat(fd, &st) || st.st_size % t || !st.st_size) { fprintf(stderr, "RUL%d: cannot use %s (%d bytes per ruler)\n", t, rf, t); return 2; }
      rulP[t] = (const unsigned char*)mmap(nullptr, st.st_size, PROT_READ, MAP_SHARED, fd, 0); if (rulP[t] == MAP_FAILED) { fprintf(stderr, "RUL%d: mmap failed\n", t); return 2; }
      rulN[t] = st.st_size / t; int mn = 256; for (size_t a = 0; a < rulN[t]; a++) { const unsigned char* q = rulP[t] + a * t; bool ok = q[0] == 0; for (int j = 1; j < t; j++) ok &= q[j] > q[j - 1]; if (!ok) { fprintf(stderr, "RUL%d: bad ruler %zu\n", t, a); return 2; } rulMax[t] = max(rulMax[t], (int)q[t - 1]); mn = min(mn, (int)q[t - 1]); }
      printf("LINES size %d: ruler file %s, %zu rulers, lengths %d..%d\n", t, rf, rulN[t], mn, rulMax[t]); }
    if (capT[t] >= 0) lim += " K" + to_string(t) + "=" + to_string(cat[t].K);
    printf("LINES size %d: %s\n", t, locT[t] ? (capT[t] >= 0 ? "list per row, sets of cost <= " + to_string(cat[t].K) : string("list per row, every set")).c_str()
           : cat[t].K >= 0 ? ("list of " + to_string(cat[t].cost.size()) + " sets, complete up to cost " + to_string(cat[t].K)).c_str() : "no list"); }
  if (limit && lim.empty()) { fprintf(stderr, "LINELIMIT: no limit given (K<t>)\n"); return 2; }
  const string mode = limit ? "LIMITED" + lim : "COMPLETE";
  printf("LINES: %zu rows, [%d], mode %s, %s (limits:%s)\n", rows.size(), n, count ? "count" : "first split", mode.c_str(), lim.empty() ? " none" : lim.c_str());
  atomic<size_t> next{0}; mutex mu; long long nYes = 0, nBad = 0, nSkip = 0, total = 0; double cpu = 0; vector<thread> tv;
  for (int q = 0; q < max(1, nthreads); q++) tv.emplace_back([&] {
    FamKernel* fk = new FamKernel; LeafSolver* ls = new LeafSolver; fk->stock = ls; CostCat* loc = local ? new CostCat[8] : nullptr; u128* Rs = local ? new u128[256] : nullptr;
    for (size_t i; (i = next++) < rows.size();) {
      const Row& r = rows[i]; const int dd = (int)r.T.size(); int sum = 0; for (int t : r.T) sum += t;
      const double t0 = cpuT(); const long long r0 = fk->nRec, s0 = ls->sfNodes, u0 = ls->sfLastTests; double lsec = 0; size_t nl = 0; bool skip = false; const char* why = "";
      fk->lnCount = count; fk->lnLimit = limit; fk->lnSols = fk->lnTests = fk->lnHand = 0; fk->lQ = 0;
      for (int t : r.T) { int& Q = fk->lQ; if (Q && fk->lT[Q - 1] == t) { fk->lC[Q - 1]++; continue; } if (Q == 8) { skip = true; why = "more than 8 class sizes"; break; } fk->lT[Q] = t; fk->lC[Q] = 1; fk->lCat[Q] = &cat[t]; Q++; }
      bool res = false; const bool fit = sum == pc(r.R) && !skip;
      if (fit && local) {      // the row's own lists: every Sidon t-subset of the row (of cost <= K<t>), in (cost, set) order
        const int top = top128(r.R); bool shifted = false;
        for (int j = 0; j < fk->lQ && !skip; j++) { CostCat& c = loc[j]; const int t = fk->lT[j]; if (!locT[t]) continue; c.setW(n); c.t = t; c.K = cat[t].K; c.tmp.clear();
          if (rulP[t]) {       // one pass over the ruler file: the offsets at which every mark of the ruler lies in the row
            if (rulMax[t] < top - ctz128(r.R)) { skip = true; why = "the ruler file is shorter than the row"; break; }
            if (!shifted) { for (int e = 0; e < 256; e++) Rs[e] = e < WB ? r.R >> e : (u128)0; shifted = true; }
            const unsigned char* p = rulP[t];
            for (size_t a = 0; a < rulN[t] && !skip; a++, p += t) {
              u128 V = Rs[p[t - 1]] & r.R; if (!V) continue;
              for (int e = 1; e < t - 1; e++) { V &= Rs[p[e]]; if (!V) break; }
              for (; V; V &= V - 1) { const int o = ctz128(V); u128 S = 0; for (int e = 0; e < t; e++) S |= B(o + p[e]);
                if (!isSidon(S)) { fprintf(stderr, "RUL%d: ruler %zu is not a Golomb ruler\n", t, a); exit(3); }
                const int v = c.costOf(S); if (v <= c.K) { c.tmp.push_back({v, S}); if (c.tmp.size() > maxSets) { skip = true; why = "a list of more than LINEMAXSETS sets"; break; } } } }
          } else
          for (u128 y = r.R; y && !skip; y &= y - 1) { const int q0 = ctz128(y); if (top - q0 < GOL[t]) break;
            auto cb = [&](u128 A) -> bool { const u128 S = A << q0; const int v = c.costOf(S); if (v <= c.K) { c.tmp.push_back({v, S}); if (c.tmp.size() > maxSets) { skip = true; why = "a list of more than LINEMAXSETS sets"; } } return skip; };
            ls->enumSets(r.R >> q0, t, cb); }
          if (!skip && !c.fill()) { fprintf(stderr, "LINES: a set was listed twice\n"); exit(3); }
          nl += c.tmp.size(); c.tmp.clear(); fk->lCat[j] = &c; }
        lsec = cpuT() - t0; }
      if (fit && !skip && !listOnly) {
        for (int j = 0; j < fk->lQ; j++) { const CostCat* c = fk->lCat[j]; fk->lMin[j] = c->K >= 0 ? (c->cost.empty() ? c->K + 1 : c->cost[0]) : 0; fk->lnHas[j] = false; if (c->K >= 0) fk->gl[0][j].root(c, ~r.R); }
        res = fk->recL(0, r.R, cat[r.T[0]].costOf(r.R), fk->lC, fk->lMin, dd); }
      const double sec = cpuT() - t0; bool okw = true; string sizes; for (int j = 0; j < fk->lQ; j++) sizes += (j ? "+" : "") + to_string(fk->lC[j]) + "x" + to_string(fk->lT[j]);
      if (res) { u128 U = 0; vector<int> sz; for (int j = 0; j < fk->lnWitN; j++) { okw &= isSidon(fk->lnWit[j]) && !(U & fk->lnWit[j]); U |= fk->lnWit[j]; sz.push_back(pc(fk->lnWit[j])); } sort(sz.begin(), sz.end(), greater<int>()); okw &= U == r.R && sz == r.T; }
      lock_guard<mutex> g(mu);
      printf("LINE %zu id %lld pts %d sizes %s : ", i, r.id, pc(r.R), sizes.c_str());
      if (skip) printf("SKIPPED (%s)", why); else if (!fit) printf("NO (the sizes do not add up to the points)"); else if (listOnly) printf("LISTED"); else if (count) printf("COUNT %lld", fk->lnSols); else printf(res ? "YES" : "NO");
      printf(" | nodes %lld tests %lld handed %lld sfnodes %lld sftests %lld lists %zu sec %.3f listsec %.3f | %s\n", fk->nRec - r0, fk->lnTests, fk->lnHand, ls->sfNodes - s0, ls->sfLastTests - u0, nl, sec, lsec, mode.c_str());
      if (res && !okw) { printf("BAD WITNESS row %zu\n", i); nBad++; }
      if (res && wit) for (int j = 0; j < fk->lnWitN; j++) { printf("SET %zu :", i); for (u128 y = fk->lnWit[j]; y; y &= y - 1) printf(" %d", OUTP(ctz128(y))); printf("\n"); }
      nSkip += skip; nYes += count ? fk->lnSols > 0 : res; total += fk->lnSols; cpu += sec; fflush(stdout); }
    delete fk; delete ls; delete[] loc; delete[] Rs; });
  for (auto& t : tv) t.join();
  printf("LINES done: %zu rows, %lld with a split, %s %lld, skipped %lld, CPU %.1f s, wall %.1f s, %s%s\n", rows.size(), nYes, count ? "splits counted" : "splits found", total, nSkip, cpu, secs(), mode.c_str(), nBad ? " ** BAD WITNESS **" : "");
  return nBad ? 3 : 0; }
#endif
