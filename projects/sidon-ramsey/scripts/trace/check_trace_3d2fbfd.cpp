// check_trace.cpp -- independent checker for packing-tree traces ("[n] has no partition into k Sidon sets").
//
// Written from scratch; shares no code with pack_v2 / pack_v3 / solver.cpp. It trusts nothing from the
// trace except the traversal order and the prune witnesses, which it verifies:
//   * M (largest Sidon subset of [n]) and the list of all Sidon M-subsets of [n] are computed here
//     by a plain ruler DFS; the profiles (deficiency partitions of kM - n) are generated here;
//   * every node's candidate list is recomputed (later in key order (span, mask), disjoint from the
//     chosen sets); branch children are regenerated here (span budget, reflection rule at the root);
//   * prune records are re-verified (P0 count, P2 distinct minima/maxima, P3 span sums, P4 points in no
//     candidate, P5 by checking that a given vertex cover of the (min,max) graph has < NF vertices);
//   * clique records: all leaves below are enumerated here (same documented rules) and their number and
//     hash compared with the trace; every leaf (all full classes chosen) is re-decided by an exact
//     search (class of min R enumerated by DFS, or from a ruler table built here with --tab t);
//   * every profile has a root record and every root child (= task) is covered by a task chunk.
// Verdict all-or-nothing: "VALID" only if every chunk verifies and coverage is complete.
// usage: check_trace [--tab t[:L]]... [--threads T] [-v] [--part i --nparts m --done-out F] [--done-in F]... FILE...
//   (format: README.md; -v: one line per task chunk)
// --threads T: task chunks are checked by T threads (shared read-only tables; per-thread search state).
// Split checking (runs on several machines): --part i --nparts m checks only the task chunks with
// (task id + profile index) mod m == i (root chunks always) and, if all verify, writes the done file F
// (one line per task: profile, task id, FNV-1a hash and length of the chunk body, node/leaf counts).
// --done-in F: tasks listed in F count as checked if the trace holds a task chunk with exactly that
// profile, id, body hash and length (else REJECT); all other task chunks are checked by this run.
// Coverage and the verdict are computed over the union. A done file is a record that a run of this
// checker verified the chunk; the hash binds it to the bytes of the chunk (against mix-ups, not forgery).
#include <algorithm>
#include <mutex>
#include <atomic>
#include <thread>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;
static inline u128 bit(int i) { return (u128)1 << i; }
static inline int popc(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }
static inline int lowest(u128 x) { u64 a = (u64)x; return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll((u64)(x >> 64)); }
static inline int highest(u128 x) { u64 a = (u64)(x >> 64); return a ? 127 - __builtin_clzll(a) : 63 - __builtin_clzll((u64)x); }

[[noreturn]] static void reject(const string& why) {      // any thread: print once, stop the process
  static std::mutex mu; mu.lock();
  printf("REJECT: %s\nVERDICT: INVALID\n", why.c_str()); fflush(stdout);
  _Exit(1);
}

// ---------------- rulers: all m-mark sets {0 = a_1 < ... < a_m <= L} with distinct differences ----------------
// DFS; D = differences so far, F = positions y with y - a in D for a placed mark a (y would repeat a difference).
// Bound: the r missing marks add r consecutive gaps, distinct and not in D, so last + (sum of the r smallest
// positive integers not in D) <= L.  cb(mask) returns true to stop.
static bool rulerDfs(int m, int L, int* mk, int i, u128 D, u128 F, const function<bool(u128)>& cb) {
  if (i == m) { u128 s = 0; for (int j = 0; j < m; j++) s |= bit(mk[j]); return cb(s); }
  int s0 = 0; for (int d = 1, r = m - i - 1; r > 0 && d < 128; d++) if (!(D & bit(d))) { s0 += d; r--; }
  for (int x = mk[i - 1] + 1; x + s0 <= L; x++) {        // D2 contains D: its bound is >= s0 for every x
    if (F & bit(x)) continue;
    u128 D2 = D; for (int j = 0; j < i; j++) D2 |= bit(x - mk[j]);
    int s = 0; for (int d = 1, r = m - i - 1; r > 0 && d < 128; d++) if (!(D2 & bit(d))) { s += d; r--; }
    if (x + s > L) continue;
    mk[i] = x; u128 F2 = 0; for (int j = 0; j <= i; j++) F2 |= D2 << mk[j];
    if (rulerDfs(m, L, mk, i + 1, D2, F2, cb)) return true;
  }
  return false;
}
static bool rulers(int m, int L, const function<bool(u128)>& cb) {
  int mk[20] = {0};
  if (m == 1) return cb(1);
  return rulerDfs(m, L, mk, 1, 0, 0, cb);
}
static bool isSidon(u128 S) {
  u128 D = 0;
  for (u128 y = S; y; y &= y - 1) for (u128 z = y & (y - 1); z; z &= z - 1) {
    int d = lowest(z) - lowest(y); if (D & bit(d)) return false; D |= bit(d);
  }
  return true;
}

// ---------------- problem data ----------------
static int n, k, M, refl = -1;
static thread_local int NF0, sumT, need[16], nShort;      // per-chunk (per-thread) profile state
static u128 ALL;
static vector<u128> S; static vector<int> spanOf, minOf, maxOf;           // all Sidon M-subsets, key order
static u64 leafMix(u128 R) {
  u64 x = (u64)R * 0x9E3779B97F4A7C15ULL ^ (u64)(R >> 64);
  x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29; return x;
}

// ---------------- leaves: can R be split into Sidon sets of the sizes need[] (sum = |R|)? ----------------
struct Table { int on = 0, maxLen = 0; vector<uint32_t> off; vector<u128> sets; vector<char> has; };  // t-mark rulers by (b, a_2, a_{t-1})
static Table tab[16];
static size_t tkey(int b, int a2, int a3) { return ((size_t)b * 128 + a2) * 128 + a3; }
// --tab t[:L]: all t-mark rulers of length <= L (default n-1). A listing whose spans may exceed L uses the DFS.
static void buildTable(int t, int L) {   // two passes: count per key, then place
  L = min(L, n - 1);
  Table& T = tab[t]; T.off.assign(128 * 128 * 128 + 1, 0);
  auto key = [&](u128 s) { u128 y = s & ~(u128)1; int a2 = lowest(y), b = highest(s); int a3 = highest(s & ~bit(b)); return tkey(b, a2, a3); };
  rulers(t, L, [&](u128 s) { T.off[key(s) + 1]++; return false; });
  for (size_t i = 0; i + 1 < T.off.size(); i++) T.off[i + 1] += T.off[i];
  T.sets.resize(T.off.back()); vector<uint32_t> pos(T.off.begin(), T.off.end() - 1);
  rulers(t, L, [&](u128 s) { T.sets[pos[key(s)]++] = s; return false; });
  T.has.assign(128 * 128, 0);                // has[b*128 + a2]: some ruler with length b and second mark a2
  for (int b = 0; b < 128; b++) for (int a2 = 0; a2 < 128; a2++) T.has[b * 128 + a2] = T.off[tkey(b, a2 + 1, 0)] > T.off[tkey(b, a2, 0)];
  T.on = 1; T.maxLen = L;
  printf("table t=%d: %zu rulers of length <= %d\n", t, T.sets.size(), L);
}
static thread_local long long leafCount = 0;
// every Sidon t-set X with min X = q and X subset of R is passed to out (DFS: marks increasing, F = positions
// that would repeat a difference; bounds: enough available points; the missing gaps are distinct unused
// differences, so last + (sum of the r smallest unused differences) <= max available point)
static void grow(u128 R, int t, int* mk, int nm, u128 D, u128 F, u128 X, vector<u128>& out) {
  if (nm == t) { out.push_back(X); return; }
  int last = mk[nm - 1], r = t - nm;
  u128 av = R & ~F & ~(bit(last + 1) - 1);
  if (popc(av) < r) return;
  int s = 0, c = 0; for (int d = 1; c < r && d < 128; d++) if (!(D & bit(d))) { s += d; c++; }
  if (last + s > highest(av)) return;
  for (u128 y = av; y && popc(y) >= r; y &= y - 1) {
    int x = lowest(y);
    u128 D2 = D; for (int j = 0; j < nm; j++) D2 |= bit(x - mk[j]);
    mk[nm] = x; u128 F2 = 0; for (int j = 0; j <= nm; j++) F2 |= D2 << mk[j];
    grow(R, t, mk, nm + 1, D2, F2, X | bit(x), out);
  }
}
// (lo, hi: only sets whose span lies in [lo, hi] are needed; the table path lists exactly those)
static void setsWithMin(u128 R, int q, int t, vector<u128>& out, int lo = 1, int hi = 127) {
  if (!tab[t].on || min(hi, highest(R) - q) > tab[t].maxLen) { int mk[16]; mk[0] = q; grow(R, t, mk, 1, 0, 0, bit(q), out); return; }
  u128 Xr = R >> q, nX = ~Xr; const Table& T = tab[t];     // q + ruler, ruler subset of R - q
  lo = max(lo, 1); if (hi < lo) return;
  u128 inRange = (hi >= 127 ? ~(u128)0 : bit(hi + 1) - 1) & ~(bit(lo) - 1);
  for (u128 yb = Xr & inRange; yb; yb &= yb - 1) {
    int b = lowest(yb);
    for (u128 y2 = Xr & (bit(b) - 1) & ~(u128)1; y2; y2 &= y2 - 1)
      if (T.has[b * 128 + lowest(y2)]) for (u128 y3 = y2 & (y2 - 1); y3; y3 &= y3 - 1) {
        size_t kk = tkey(b, lowest(y2), lowest(y3));
        for (uint32_t i = T.off[kk]; i < T.off[kk + 1]; i++) if (!(T.sets[i] & nX)) out.push_back(T.sets[i] << q);
      }
  }
}
// exact cover of R by pairwise disjoint sets from cand with need[t] sets of size t: branch on the point of
// R in the fewest usable sets (it must be covered by one of them)
static bool cover(u128 R, const vector<u128>& cand) {
  if (!R) return true;
  int best = -1, bc = 1 << 30;
  for (u128 y = R; y; y &= y - 1) {
    int x = lowest(y), c = 0;
    for (u128 X : cand) if ((X & bit(x)) && need[popc(X)]) c++;
    if (c < bc) { bc = c; best = x; }
    if (c == 0) return false;
  }
  for (u128 X : cand) {
    if (!(X & bit(best)) || !need[popc(X)]) continue;
    vector<u128> rest; for (u128 Y : cand) if (!(Y & X)) rest.push_back(Y);
    need[popc(X)]--; bool ok = cover(R & ~X, rest); need[popc(X)]++;
    if (ok) return true;
  }
  return false;
}
// at most 3 classes, one of size r (need[r] == 1): choose the other classes from cand (all Sidon subsets
// of R of the other sizes) in increasing list order (every collection of disjoint sets once); the rest
// must then be a Sidon r-set
static bool pick(u128 R, const vector<u128>& cand, size_t from, int classes) {
  if (classes == 1) return isSidon(R);              // sizes add up: |R| = r
  for (size_t i = from; i < cand.size(); i++) {
    u128 X = cand[i]; int t = popc(X);
    if ((X & ~R) || !need[t]) continue;
    need[t]--; bool ok = pick(R & ~X, cand, i + 1, classes - 1); need[t]++;
    if (ok) return true;
  }
  return false;
}
// shortest first: list the classes of a split in key order (span, mask) and branch on the first one, X.
// Bounds on its span s (m = number of classes, S_1 < .. < S_m the m smallest and T_1 < .. < T_m the m
// largest points of R): (a) m * s <= sum of spans = sum of maxima - sum of minima <= sum_i (T_i - S_i), as
// the maxima (minima) are m distinct points of R; (b) s <= min_i (T_i - S_i): order the classes by minimum;
// classes i..m have minima >= S_i and m-i+1 distinct maxima, the least of which is <= T_i. The other classes
// are at least as long as X, so (b) for R \ X with m-1 classes must be >= s. Every set ever needed is a Sidon
// subset of the leaf R0 of a given (size, span), so those lists are built once per leaf, on first use.
static int sfMode = 1;                          // 0: never, 1: more than 3 classes, 2: at least 2 classes
static void extremes(u128 R, int m, long long& sum, int& bott) {
  int lo[16], tp[16]; u128 y = R;
  for (int i = 0; i < m; i++) { lo[i] = lowest(y); y &= y - 1; }
  y = R; for (int i = m - 1; i >= 0; i--) { tp[i] = highest(y); y &= ~bit(tp[i]); }
  sum = 0; bott = 1 << 30; for (int i = 0; i < m; i++) { sum += tp[i] - lo[i]; bott = min(bott, tp[i] - lo[i]); }
}
static thread_local vector<u128> sfL[16][128]; static thread_local u64 sfStamp[16][128], sfEpoch = 0; static thread_local u128 sfR0;
static const vector<u128>& sfList(int t, int b) {         // all Sidon t-subsets of R0 with span exactly b
  vector<u128>& L = sfL[t][b];
  if (sfStamp[t][b] != sfEpoch) {
    sfStamp[t][b] = sfEpoch; L.clear();
    for (u128 y = sfR0; y; y &= y - 1) { int q = lowest(y); if (q + b > 127 || !(sfR0 & bit(q + b))) continue; setsWithMin(sfR0 & (bit(q + b + 1) - 1), q, t, L, b, b); }
    if (!tab[t].on || b > tab[t].maxLen) { size_t w = 0; for (u128 X : L) if (highest(X) - lowest(X) == b) L[w++] = X; L.resize(w); }
    sort(L.begin(), L.end());
  }
  return L;
}
static bool sfRec(u128 R, int classes, int s0, u128 X0) {
  if (classes == 1) { for (int t = 1; t < 16; t++) if (need[t]) return popc(R) == t && isSidon(R); }
  long long sum; int bott; extremes(R, classes, sum, bott);
  for (int b = max(s0, 1); b <= bott && (long long)b * classes <= sum; b++)
    for (int t = 2; t < 16; t++) {
      if (!need[t]) continue;
      for (u128 X : sfList(t, b)) {
        if ((X & ~R) || (b == s0 && X <= X0)) continue;
        long long s2; int b2; extremes(R & ~X, classes - 1, s2, b2);
        if (b2 < b) continue;
        need[t]--; bool ok = sfRec(R & ~X, classes - 1, b, X); need[t]++;
        if (ok) return true;
      }
    }
  return false;
}
static bool sfSplit(u128 R) { int c = 0; for (int t = 1; t < 16; t++) c += need[t]; sfR0 = R; sfEpoch++; return sfRec(R, c, 0, 0); }
static bool split(u128 R, int classes) {      // classes = sum of need[]
  if (classes >= 2 && need[1] == 0 && (sfMode == 2 || (sfMode == 1 && classes > 3))) return sfSplit(R);
  if (classes == 1) { for (int t = 1; t < 16; t++) if (need[t]) return popc(R) == t && isSidon(R); }
  int r = 0; for (int t = 15; t >= 1; t--) if (need[t] == 1) r = t;     // smallest size needed once
  if (classes > 3) r = 0;
  vector<u128> cand;                         // all Sidon subsets of R of the needed sizes (except r)
  for (int t = 1; t < 16; t++) if (need[t] && t != r) for (u128 y = R; y; y &= y - 1) setsWithMin(R, lowest(y), t, cand);
  if (!r) return cover(R, cand);
  need[r]--; bool ok = pick(R, cand, 0, classes); need[r]++;
  return ok;
}
static thread_local u64 hashAcc = 0;
static void leaf(u128 R) {
  leafCount++; hashAcc += leafMix(R);
  if (popc(R) == sumT && (nShort == 0 || split(R, nShort))) {
    string w; for (u128 y = R; y; y &= y - 1) w += " " + to_string(lowest(y));
    reject("leaf is feasible (the claim is false or the trace is wrong): R =" + w);
  }
}

// ---------------- trace reading ----------------
struct Rd {
  const unsigned char *p, *e;
  int u8() { if (p >= e) reject("truncated record"); return *p++; }
  u64 var() { u64 v = 0; for (int s = 0; s < 64; s += 7) { int b = u8(); v |= (u64)(b & 127) << s; if (!(b & 128)) return v; } reject("bad varint"); }
  u64 u64v() { u64 v = 0; for (int i = 0; i < 8; i++) v |= (u64)u8() << (8 * i); return v; }
  u128 mask() { u64 a = u64v(), b = u64v(); return (u128)b << 64 | a; }
};

// ---------------- node verification ----------------
struct Bounds { int nmin = 0, nmax = 0; long long top = 0, bot = 0, low = 0; };
// distinct minima / maxima of the candidates and the span-sum bounds for `need` future disjoint sets
static Bounds bounds(const int* P, int np, int need) {
  Bounds b; u128 mn = 0, mx = 0; int ms[128];
  for (int i = 0; i < np; i++) {
    int c = P[i];
    if (!(mn & bit(minOf[c]))) { mn |= bit(minOf[c]); ms[minOf[c]] = spanOf[c]; }   // key order: first = least span
    mx |= bit(maxOf[c]);
  }
  b.nmin = popc(mn); b.nmax = popc(mx);
  if (b.nmin < need || b.nmax < need) return b;
  vector<int> v;
  for (u128 y = mn; y; y &= y - 1) v.push_back(ms[lowest(y)]);
  sort(v.begin(), v.end());
  for (int i = 0; i < need; i++) { b.low += v[i]; b.bot += lowest(mn); mn &= mn - 1; int h = highest(mx); b.top += h; mx &= ~bit(h); }
  return b;
}
// leaves below a clique node: rem more sets from P (list order), span sum <= left (see README)
static void clique(int rem, const int* P, int np, long long left, u128 R) {
  if (rem >= 3) {
    Bounds b = bounds(P, np, rem);
    if (b.nmin < rem || b.nmax < rem) return;
    left = min(left, b.top - b.bot);
    if (b.low > left) return;
  }
  vector<int> Q;
  for (int i = 0; i < np; i++) {
    int c = P[i];
    if ((long long)spanOf[c] * rem > left) return;
    long long lim = left - (long long)(rem - 1) * spanOf[c];     // every later set has span <= lim
    u128 R2 = R & ~S[c];
    Q.clear();
    for (int j = i + 1; j < np && spanOf[P[j]] <= lim; j++) if (!(S[P[j]] & S[c])) Q.push_back(P[j]);
    if (rem == 2) { for (int d : Q) leaf(R2 & ~S[d]); continue; }
    if ((int)Q.size() >= rem - 1) clique(rem - 1, Q.data(), Q.size(), left - spanOf[c], R2);
  }
}
static thread_local long long nodesChecked = 0, cliqueLeaves = 0;
// verify the record at a node with candidates cand (key order), covered points, NF sets still to choose.
// root: children are tasks (returned in *rootKids), not records.
static void node(Rd& rd, const vector<int>& cand, u128 covered, int NF, vector<int>* rootKids) {
  nodesChecked++;
  int code = rd.u8(); int nc = cand.size(); u128 unc = ALL & ~covered;
  if (code == 'L') { if (NF != 0) reject("L at a node with NF > 0"); leaf(unc); return; }
  if (NF < 1) reject(string("record '") + (char)code + "' at a node with NF = 0");
  if (code == '0') { if (nc >= NF) reject("P0 but enough candidates"); return; }
  Bounds b = bounds(cand.data(), nc, NF);
  bool p2 = b.nmin < NF || b.nmax < NF;
  if (code == '2') { if (!p2) reject("P2 but enough distinct minima and maxima"); return; }
  if (code == '3') { if (p2 || b.low <= b.top - b.bot) reject("P3 does not hold"); return; }
  if (code == '4') {
    u128 cov = 0; for (int c : cand) cov |= S[c];
    if (popc(unc & ~cov) <= sumT) reject("P4 does not hold");
    return;
  }
  if (code == '5') {
    int nv = rd.u8(); u128 cl = 0, cr = 0;
    for (int i = 0; i < nv; i++) { int v = rd.u8(); if (v & 128) cr |= bit(v & 127); else cl |= bit(v); }
    if (nv >= NF || popc(cl) + popc(cr) != nv) reject("P5 cover too large or repeated");
    for (int c : cand) if (!(cl & bit(minOf[c])) && !(cr & bit(maxOf[c]))) reject("P5 cover misses an edge");
    return;
  }
  if (code == 'C' || code == 'c') {
    if (rootKids) reject("clique record at the root");
    long long budget = 1LL << 60;
    vector<int> list(cand);
    if (code == 'C') {
      if (p2) reject("C at a node where P2 holds");
      budget = b.top - b.bot;
      while (!list.empty() && (long long)spanOf[list[0]] * (NF - 1) + spanOf[list.back()] > budget) list.pop_back();
    }
    long long l0 = leafCount; u64 h0 = hashAcc;
    if ((int)list.size() >= NF) {
      if (NF == 1) for (int c : list) leaf(unc & ~S[c]);
      else clique(NF, list.data(), list.size(), budget, unc);
    }
    long long nl = rd.var(); u64 h = rd.u64v();
    if (nl != leafCount - l0 || h != hashAcc - h0)
      reject("clique leaf count/hash mismatch: trace " + to_string(nl) + ", checker " + to_string(leafCount - l0));
    cliqueLeaves += nl; return;
  }
  if (code != 'B') reject(string("unknown record code ") + to_string(code));
  if (p2) reject("B at a node where P2 holds");
  long long budget = b.top - b.bot;
  for (int i = 0; i < nc; i++) {
    int x = cand[i];
    if ((long long)spanOf[x] * NF > budget) break;      // spans are non-decreasing: the rest is over budget too
    if (rootKids) {
      u128 r = 0; for (u128 y = S[x]; y; y &= y - 1) r |= bit(n + 1 - lowest(y));
      if (!refl || S[x] <= r) rootKids->push_back(x);
      continue;
    }
    vector<int> sub; for (int j = i + 1; j < nc; j++) if (!(S[cand[j]] & S[x])) sub.push_back(cand[j]);
    node(rd, sub, covered | S[x], NF - 1, nullptr);
  }
  if (rd.u8() != 'E') reject("branch: trace has more children than the checker");
}

// ---------------- main ----------------
struct Prof { vector<int> parts; bool rootSeen = false; vector<int> kids; vector<char> done; };
static vector<Prof> profs;
static void genProfiles(int s, int maxPart, vector<int>& cur) {
  if (s == 0) { profs.push_back(Prof()); profs.back().parts = cur; return; }
  if ((int)cur.size() == k) return;
  for (int p = min(s, maxPart); p >= 1; p--) { cur.push_back(p); genProfiles(s - p, p, cur); cur.pop_back(); }
}
int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  vector<string> files, doneIn; vector<pair<int, int>> tabs; bool verbose = false; int nthreads = 1, part = -1, nparts = 0; string doneOut;
  for (int i = 1; i < argc; i++) {
    string a = argv[i];
    if (a == "--tab" && i + 1 < argc) { string v = argv[++i]; size_t c = v.find(':'); tabs.push_back({atoi(v.c_str()), c == string::npos ? 127 : atoi(v.c_str() + c + 1)}); } else if (a == "--threads" && i + 1 < argc) nthreads = max(1, atoi(argv[++i]));
    else if (a == "--part" && i + 1 < argc) part = atoi(argv[++i]); else if (a == "--nparts" && i + 1 < argc) nparts = atoi(argv[++i]);
    else if (a == "--done-out" && i + 1 < argc) doneOut = argv[++i]; else if (a == "--done-in" && i + 1 < argc) doneIn.push_back(argv[++i]);
    else if (a == "--sf" && i + 1 < argc) sfMode = atoi(argv[++i]);
    else if (a == "-v") verbose = true; else files.push_back(a);
  }
  bool splitMode = nparts > 0 || part >= 0 || !doneOut.empty();
  if (files.empty() || (splitMode && (nparts < 1 || part < 0 || part >= nparts || doneOut.empty()))) {
    fprintf(stderr, "usage: check_trace [--tab t[:L]]... [--threads T] [-v] [--part i --nparts m --done-out F] [--done-in F]... FILE...\n"); return 2;
  }
  vector<string> data;
  for (auto& f : files) {
    FILE* fp = fopen(f.c_str(), "rb"); if (!fp) reject("cannot open " + f);
    string s; char buf[1 << 16]; size_t r; while ((r = fread(buf, 1, sizeof buf, fp)) > 0) s.append(buf, r); fclose(fp);
    if (s.size() < 12 || s.compare(0, 8, "SRTRACE1")) reject("bad header in " + f);
    int fn = (unsigned char)s[8], fk = (unsigned char)s[9], fr = (unsigned char)s[10];
    if (data.empty()) { n = fn; k = fk; refl = fr; } else if (fn != n || fk != k || fr != refl) reject("files disagree on n, k or reflection");
    data.push_back(s);
  }
  if (n < 1 || n > 126 || k < 1 || refl > 1) reject("bad n, k or reflection flag");
  ALL = (bit(n + 1) - 1) & ~(u128)1;
  M = 1; while (M + 1 <= n && rulers(M + 1, n - 1, [](u128) { return true; })) M++;
  printf("claim: [%d] has no partition into %d Sidon sets; largest Sidon subset of [%d]: %d (no %d-subset)\n", n, k, n, M, M + 1);
  int slack = k * M - n;
  if (slack < 0) { printf("k*M < n: nothing to check\nVERDICT: VALID\n"); return 0; }
  rulers(M, n - 1, [&](u128 r) { int L = highest(r); for (int a = 1; a + L <= n; a++) S.push_back(r << a); return false; });
  sort(S.begin(), S.end(), [](u128 a, u128 b) { int sa = highest(a) - lowest(a), sb = highest(b) - lowest(b); return sa != sb ? sa < sb : a < b; });
  for (u128 s : S) { minOf.push_back(lowest(s)); maxOf.push_back(highest(s)); spanOf.push_back(highest(s) - lowest(s)); }
  printf("Sidon %d-subsets of [%d]: %zu\n", M, n, S.size());
  for (auto [t, L] : tabs) if (t >= 4 && t < M) buildTable(t, L);
  vector<int> cur; genProfiles(slack, M, cur);
  auto pkey = [](const vector<int>& parts) { string r = "p"; for (size_t i = 0; i < parts.size(); i++) r += (i ? "." : "") + to_string(parts[i]); return r; };
  auto fnv = [](const Rd& b) { u64 h = 1469598103934665603ULL; for (auto q = b.p; q < b.e; q++) h = (h ^ *q) * 1099511628211ULL; return h; };
  struct DoneRec { u64 hash, len; long long nodes, leaves, clique; bool used = false; };
  map<pair<string, u64>, DoneRec> doneRecs;      // (profile key, task id) -> record from --done-in
  for (auto& f : doneIn) {
    FILE* fp = fopen(f.c_str(), "r"); if (!fp) reject("cannot open done file " + f);
    char line[512]; int ln = 0;
    while (fgets(line, sizeof line, fp)) {
      ln++;
      if (ln == 1) {
        int a, b, c, d;
        if (sscanf(line, "# SRDONE1 n=%d k=%d refl=%d M=%d", &a, &b, &c, &d) != 4 || a != n || b != k || c != refl || d != M)
          reject("done file " + f + ": header missing or for another instance");
        continue;
      }
      if (line[0] == '#') continue;
      char key[64], hx[32]; unsigned long long id, len; long long nd, lv, cl; int pos = 0;
      if (sscanf(line, "%63s %llu %31s %llu %lld %lld %lld%n", key, &id, hx, &len, &nd, &lv, &cl, &pos) != 7 || strlen(hx) != 16 || strspn(hx, "0123456789abcdef") != 16)
        reject("done file " + f + ": bad line " + to_string(ln));
      for (const char* q = line + pos; *q; q++) if (*q != ' ' && *q != '\n') reject("done file " + f + ": bad line " + to_string(ln));
      DoneRec R{strtoull(hx, nullptr, 16), len, nd, lv, cl};
      auto it = doneRecs.find({key, id});
      if (it != doneRecs.end() && (it->second.hash != R.hash || it->second.len != R.len)) reject("done files disagree on task " + string(key) + ":" + to_string(id));
      doneRecs[{key, id}] = R;
    }
    fclose(fp);
  }
  vector<int> all(S.size()); for (size_t i = 0; i < S.size(); i++) all[i] = i;
  long long tasksChecked = 0;
  struct Job { Prof* P; vector<int> parts; u64 id; Rd body; long long nodes = 0, leaves = 0, clique = 0; };
  long long doneTasks = 0, doneNodes = 0, doneLeaves = 0, doneClique = 0;
  vector<Job> jobs;
  for (int pass = 0; pass < 2; pass++)          // pass 0: root chunks, pass 1: task chunks
    for (auto& s : data) {
      Rd rd{(const unsigned char*)s.data() + 12, (const unsigned char*)s.data() + s.size()};
      while (rd.p < rd.e) {
        int type = rd.u8(), d = rd.u8(); vector<int> parts(d); for (auto& x : parts) x = rd.u8();
        u64 id = rd.var(); u128 s1 = rd.mask(); u64 len = rd.var();
        if (len > (u64)(rd.e - rd.p)) reject("truncated chunk");
        Rd body{rd.p, rd.p + len}; rd.p += len;
        Prof* P = nullptr; for (auto& q : profs) if (q.parts == parts) P = &q;
        if (!P) reject("chunk for an unknown profile");
        NF0 = k - d; sumT = 0; nShort = 0; memset(need, 0, sizeof need);
        for (int p : parts) { int t = M - p; sumT += t; if (t > 0) { need[t]++; nShort++; } }
        if ((type == 'R') != (pass == 0)) continue;
        if (type == 'R') {
          vector<int> kids;
          node(body, all, 0, NF0, &kids);
          if (id != kids.size() && !(id == 0 && kids.empty())) reject("root: task count differs from the checker's");
          if (P->rootSeen && kids != P->kids) reject("root chunks disagree");
          P->rootSeen = true; P->kids = kids; P->done.assign(kids.size(), 0);
        } else if (type == 'T') {
          if (!P->rootSeen) reject("task chunk without a root chunk for its profile");
          if (id >= P->kids.size() || S[P->kids[id]] != s1) reject("task id / first set mismatch");
          auto it = doneRecs.find({pkey(parts), id});
          if (it != doneRecs.end()) {                 // checked by an earlier run: bind to these bytes
            if (it->second.hash != fnv(body) || it->second.len != (u64)(body.e - body.p)) reject("done record does not match the task chunk " + pkey(parts) + ":" + to_string(id));
            if (!it->second.used) { it->second.used = true; P->done[id] = 1; doneTasks++; doneNodes += it->second.nodes; doneLeaves += it->second.leaves; doneClique += it->second.clique; }
            continue;
          }
          if (splitMode && (id + (u64)(P - &profs[0])) % (u64)nparts != (u64)part) continue;
          jobs.push_back({P, parts, id, body});      // checked below, possibly in parallel
          continue;
        } else reject("unknown chunk type");
        if (body.p != body.e) reject("trailing bytes in a chunk");
      }
    }
  // task chunks: each job is independent (own Rd, own per-thread profile state); shared data is read-only
  atomic<size_t> nextJob{0}; atomic<long long> totNodes{nodesChecked}, totLeaves{leafCount}, totClique{cliqueLeaves};
  mutex outMu;
  auto worker = [&]() {
    nodesChecked = leafCount = cliqueLeaves = 0;
    for (size_t j; (j = nextJob++) < jobs.size();) {
      Job& J = jobs[j]; Prof* P = J.P;
      NF0 = k - (int)J.parts.size(); sumT = 0; nShort = 0; memset(need, 0, sizeof need);
      for (int p : J.parts) { int t = M - p; sumT += t; if (t > 0) { need[t]++; nShort++; } }
      int x = P->kids[J.id]; vector<int> sub; long long n0 = nodesChecked, l0 = leafCount, c0 = cliqueLeaves;
      auto t0 = chrono::steady_clock::now();
      for (size_t i = x + 1; i < S.size(); i++) if (!(S[i] & S[x])) sub.push_back(i);
      Rd body = J.body;
      node(body, sub, S[x], NF0 - 1, nullptr);
      if (body.p != body.e) reject("trailing bytes in a chunk");
      J.nodes = nodesChecked - n0; J.leaves = leafCount - l0; J.clique = cliqueLeaves - c0;
      if (verbose) { lock_guard<mutex> g(outMu); printf("task %d:%llu nodes %lld leaves %lld time %.3f\n", (int)(P - &profs[0]), (unsigned long long)J.id,
                              nodesChecked - n0, leafCount - l0, chrono::duration<double>(chrono::steady_clock::now() - t0).count()); }
    }
    totNodes += nodesChecked; totLeaves += leafCount; totClique += cliqueLeaves;
  };
  vector<thread> ths; for (int t = 0; t < nthreads; t++) ths.emplace_back(worker);
  for (auto& t : ths) t.join();
  for (auto& J : jobs) J.P->done[J.id] = 1;            // reached only if every job verified
  for (auto& kv : doneRecs) if (!kv.second.used) reject("done record for a task chunk not in the trace: " + kv.first.first + ":" + to_string(kv.first.second));
  if (splitMode) {
    string tmp = doneOut + ".tmp"; FILE* fp = fopen(tmp.c_str(), "w"); if (!fp) reject("cannot write " + tmp);
    fprintf(fp, "# SRDONE1 n=%d k=%d refl=%d M=%d part=%d/%d\n", n, k, refl, M, part, nparts);
    long long sn = 0, sl = 0;
    for (auto& J : jobs) {
      fprintf(fp, "%s %llu %016llx %llu %lld %lld %lld\n", pkey(J.parts).c_str(), (unsigned long long)J.id, (unsigned long long)fnv(J.body),
              (unsigned long long)(J.body.e - J.body.p), J.nodes, J.leaves, J.clique);
      sn += J.nodes; sl += J.leaves;
    }
    if (fclose(fp) != 0 || rename(tmp.c_str(), doneOut.c_str()) != 0) reject("cannot write " + doneOut);
    printf("PART VERIFIED: part %d/%d, %zu task chunks, %lld trace nodes, %lld leaves re-decided; done file %s\n", part, nparts, jobs.size(), sn, sl, doneOut.c_str());
    return 0;
  }
  printf("re-decided by this run: %zu task chunks; taken from done files: %lld\n", jobs.size(), doneTasks);
  tasksChecked = jobs.size() + doneTasks; nodesChecked = totNodes + doneNodes; leafCount = totLeaves + doneLeaves; cliqueLeaves = totClique + doneClique;
  bool complete = true;
  for (auto& P : profs) {
    long long nd = count(P.done.begin(), P.done.end(), 1);
    printf("profile (");
    for (size_t i = 0; i < P.parts.size(); i++) printf("%s%d", i ? "," : "", P.parts[i]);
    printf("): root %s, tasks %lld/%zu\n", P.rootSeen ? "ok" : "MISSING", nd, P.kids.size());
    if (!P.rootSeen || nd != (long long)P.kids.size()) complete = false;
  }
  printf("checked: %lld task chunks, %lld trace nodes, %lld leaves re-decided (%lld in clique records)\n", tasksChecked, nodesChecked, leafCount, cliqueLeaves);
  if (!complete) { printf("coverage incomplete: the trace verifies, but does not prove the claim\nVERDICT: INCOMPLETE\n"); return 1; }
  printf("VERDICT: VALID -- [%d] has no partition into %d Sidon sets\n", n, k);
  return 0;
}
