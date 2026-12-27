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
// (one line per task: profile, task id, SHA-256 and length of the whole chunk, node/leaf counts).
// --done-in F: tasks listed in F count as checked if the trace holds a task chunk with exactly that
// profile, id, SHA-256 and length (else REJECT); all other task chunks are checked by this run.
// Coverage and the verdict are computed over the union. A done file is a record that a run of this
// checker verified the chunk; SHA-256 binds it to the chunk's bytes (header with profile, id and first set, and body).
// Done files record the SHA-256 of the checker binary that wrote them; SRDONE1 files (FNV-1a 64 of the body,
// build 3d2fbfd) are accepted too. Duplicate task chunks are rejected in every mode.
#include <climits>
#include <random>
#include <algorithm>
#include <mutex>
#include <set>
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
static inline u128 lowMask(int i) { return i >= 128 ? ~(u128)0 : (bit(i) - 1); }   // bits 0..i-1; i = 128 is the case n = 127
static inline int popc(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }
static inline int lowest(u128 x) { u64 a = (u64)x; return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll((u64)(x >> 64)); }
static inline int highest(u128 x) { u64 a = (u64)(x >> 64); return a ? 127 - __builtin_clzll(a) : 63 - __builtin_clzll((u64)x); }

[[noreturn]] static void reject(const string& why) {      // any thread: print once, stop the process
  static std::mutex mu; mu.lock();
  printf("REJECT: %s\nVERDICT: INVALID\n", why.c_str()); fflush(stdout);
  _Exit(1);
}

// ---------------- rulers: all m-mark sets {0 = a_1 < ... < a_m <= L} with distinct differences ----------------
// G[r] = minimum length of an r-mark Golomb ruler, bootstrapped from scratch at start-up for 1..M (G[1] = 0).
// No Golomb lengths are hard-coded; every call with m marks reads only G[1..m-1], already proved exact.
static int G[20];
static inline int minGapSum(u128 D, int r) {   // sum of the r smallest positive integers d >= 1 not in D
  u128 u = ~D & ~(u128)1; int s = 0;
  while (r-- > 0) { if (!u) return 1 << 20; s += lowest(u); u &= u - 1; }
  return s;
}
struct RulerTask { int m1, m2; u128 D, F; };
// Canonical one-ended ruler DFS for m >= 3 marks {0 = mk[0] < ... < mk[m-1] <= L}:
//   (a) Sidon invariant: mk[0..i-1] is Sidon with difference set D and F = union_{j<i} (D << mk[j]). For
//       x > mk[i-1], the new differences {x - mk[j] : j < i} are pairwise distinct, so {mk[0..i-1], x}
//       is Sidon iff none lies in D, iff !(F & bit(x)).
//   (b) G-tail + unused-gap bound: {mk[i], ..., mk[m-1]} is a Sidon (rem+1)-set (rem = m - 1 - i) in
//       [mk[i], L], so L - mk[i] >= G[rem+1] (rem+1 <= m - 1, already proved) and L - mk[i] >= minGapSum(D2, rem).
//   (c) Midpoint/mirror rule (m >= 3): let p = (m - 1) / 2, q = m / 2 (0 < p <= q < m - 1). No Golomb
//       ruler has mk[p] + mk[q] == mk[m-1], else mk[q] - mk[0] == mk[m-1] - mk[p] repeats a difference
//       between distinct pairs {0, q} and {p, m-1}. Under mirror b_j = Lr - a_{m-1-j} (Lr = mk[m-1]),
//       b_p + b_q = 2*Lr - (a_p + a_q), so every ruler and its mirror are distinct and exactly one
//       satisfies mk[p] + mk[q] < mk[m-1]. Searching only canonical rulers (and emitting both s and its
//       mirror when emitMirror is true) visits every m-mark ruler of length <= L exactly once.
//       Necessary bounds for mk[p] + mk[q] < mk[m-1] <= L: mk[p] <= pMax = (m&1 ? (L-1)/2 : (L-2)/2);
//       for i <= p, {mk[i],...,mk[p]} gives mk[i] + max(G[p-i+1], minGapSum(D2, p-i)) <= pMax;
//       for even m at i == q, mk[q] <= L - 1 - mk[p]; at i == m - 1, mk[m-1] >= mk[p] + mk[q] + 1.
//   (d) Thread split: when tasks != nullptr (m >= 4), stop at i == 2 and record surviving prefixes;
//       workers resume from i = 3 under the same bounds, partitioning the search tree disjointly.
template <class CB>
static bool rulerDfs(int m, int L, int* mk, int i, u128 D, u128 F, bool emitMirror,
                     atomic<bool>* stop, vector<RulerTask>* tasks, const CB& cb) {
  int p = (m - 1) / 2, q = m / 2;
  int pMax = (m & 1) ? (L - 1) / 2 : (L - 2) / 2;
  int rem = m - 1 - i;
  int hi = L - max(G[rem + 1], minGapSum(D, rem));
  if (i <= p) hi = min(hi, pMax - max(G[p - i + 1], minGapSum(D, p - i)));
  if (i == q && q > p) hi = min(hi, L - 1 - mk[p]);
  int lo = mk[i - 1] + 1;
  if (i == m - 1) lo = max(lo, mk[p] + mk[q] + 1);
  if (lo > hi) return false;
  if (i == m - 1) {
    u128 valid = ~F & lowMask(hi + 1) & ~lowMask(lo);
    if (!valid) return false;
    u128 pref = 0; for (int j = 0; j < i; j++) pref |= bit(mk[j]);
    for (u128 y = valid; y; y &= y - 1) {
      int x = lowest(y);
      if (cb(pref | bit(x))) return true;
      if (emitMirror) {
        u128 rev = 1; for (int j = 0; j < i; j++) rev |= bit(x - mk[j]);
        if (cb(rev)) return true;
      }
    }
    return false;
  }
  for (int x = lo; x <= hi; x++) {
    if (F & bit(x)) continue;
    if (stop && i <= 5 && stop->load(memory_order_relaxed)) return true;
    u128 D2 = D; for (int j = 0; j < i; j++) D2 |= bit(x - mk[j]);
    if (x + minGapSum(D2, rem) > L) continue;
    if (i < p && x + minGapSum(D2, p - i) > pMax) continue;
    mk[i] = x; u128 F2 = 0; for (int j = 0; j <= i; j++) F2 |= D2 << mk[j];
    if (tasks && i == 2) { tasks->push_back({mk[1], mk[2], D2, F2}); continue; }
    if (rulerDfs(m, L, mk, i + 1, D2, F2, emitMirror, stop, tasks, cb)) return true;
  }
  return false;
}
template <class CB>
static bool rulers(int m, int L, const CB& cb) {
  if (m == 1) return L >= 0 ? cb((u128)1) : false;
  if (m == 2) { for (int x = 1; x <= L; x++) if (cb((u128)1 | bit(x))) return true; return false; }
  if (L < max(G[m - 1] + 1, m * (m - 1) / 2)) return false;
  int mk[20] = {0};
  return rulerDfs(m, L, mk, 1, 0, 0, true, nullptr, nullptr, cb);
}
static bool hasRuler(int m, int L, int nt, int* foundLen = nullptr) {
  if (m == 1) { if (L < 0) return false; if (foundLen) *foundLen = 0; return true; }
  if (m == 2) { if (L < 1) return false; if (foundLen) *foundLen = 1; return true; }
  if (L < max(G[m - 1] + 1, m * (m - 1) / 2)) return false;
  if (nt <= 1 || m < 4) {
    int mk[20] = {0}, wl = L;
    bool ok = rulerDfs(m, L, mk, 1, 0, 0, false, nullptr, nullptr, [&](u128 s) { wl = highest(s); return true; });
    if (ok && foundLen) *foundLen = wl;
    return ok;
  }
  vector<RulerTask> tasks; int mk0[20] = {0};
  rulerDfs(m, L, mk0, 1, 0, 0, false, nullptr, &tasks, [](u128) { return false; });
  if (tasks.empty()) return false;
  atomic<size_t> nextT{0}; atomic<bool> found{false}; atomic<int> wl{L};
  int nw = min(nt, (int)tasks.size());
  vector<thread> ths; ths.reserve(nw);
  for (int t = 0; t < nw; t++) ths.emplace_back([&]() {
    int mk[20] = {0};
    for (size_t idx; !found.load(memory_order_relaxed) && (idx = nextT++) < tasks.size();) {
      mk[1] = tasks[idx].m1; mk[2] = tasks[idx].m2;
      rulerDfs(m, L, mk, 3, tasks[idx].D, tasks[idx].F, false, &found, nullptr, [&](u128 s) {
        wl.store(highest(s), memory_order_relaxed); found.store(true, memory_order_relaxed); return true;
      });
    }
  });
  for (auto& th : ths) th.join();
  if (found.load() && foundLen) *foundLen = wl.load();
  return found.load();
}
static vector<u128> allRulers(int m, int L, int nt) {
  vector<u128> out;
  if (m == 1) { if (L >= 0) out.push_back((u128)1); return out; }
  if (m == 2) { for (int x = 1; x <= L; x++) out.push_back((u128)1 | bit(x)); return out; }
  if (L < max(G[m - 1] + 1, m * (m - 1) / 2)) return out;
  if (nt <= 1 || m < 4) { rulers(m, L, [&](u128 s) { out.push_back(s); return false; }); return out; }
  vector<RulerTask> tasks; int mk0[20] = {0};
  rulerDfs(m, L, mk0, 1, 0, 0, true, nullptr, &tasks, [](u128) { return false; });
  if (tasks.empty()) return out;
  atomic<size_t> nextT{0}; int nw = min(nt, (int)tasks.size());
  vector<vector<u128>> parts(nw); vector<thread> ths; ths.reserve(nw);
  for (int t = 0; t < nw; t++) ths.emplace_back([&, t]() {
    int mk[20] = {0}; auto& loc = parts[t];
    for (size_t idx; (idx = nextT++) < tasks.size();) {
      mk[1] = tasks[idx].m1; mk[2] = tasks[idx].m2;
      rulerDfs(m, L, mk, 3, tasks[idx].D, tasks[idx].F, true, nullptr, nullptr, [&](u128 s) { loc.push_back(s); return false; });
    }
  });
  for (auto& th : ths) th.join();
  size_t tot = 0; for (auto& v : parts) tot += v.size();
  out.reserve(tot);
  for (auto& v : parts) out.insert(out.end(), v.begin(), v.end());
  return out;
}
// every m-mark ruler of length <= L (both reflections), on nt threads; cb(thread, ruler) (same split as allRulers)
template <class CB>
static void forEachRulerPar(int m, int L, int nt, const CB& cb) {
  if (m < 4 || nt <= 1) { rulers(m, L, [&](u128 s) { cb(0, s); return false; }); return; }
  if (L < max(G[m - 1] + 1, m * (m - 1) / 2)) return;
  vector<RulerTask> tasks; int mk0[20] = {0};
  rulerDfs(m, L, mk0, 1, 0, 0, true, nullptr, &tasks, [](u128) { return false; });
  atomic<size_t> nextT{0}; int nw = min(nt, (int)tasks.size()); vector<thread> ths;
  for (int t = 0; t < nw; t++) ths.emplace_back([&, t]() {
    int mk[20] = {0};
    for (size_t idx; (idx = nextT++) < tasks.size();) {
      mk[1] = tasks[idx].m1; mk[2] = tasks[idx].m2;
      rulerDfs(m, L, mk, 3, tasks[idx].D, tasks[idx].F, true, nullptr, nullptr, [&](u128 s) { cb(t, s); return false; });
    }
  });
  for (auto& th : ths) th.join();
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
// ---------------- light-pool weight floor (header byte 11 = CAP > 0; used for [125]) ----------------
// Tent weight w(x) = max(LA - x, 0, x - (n + 1 - LA)), LA = 45. Pool = every Sidon (M-1)-subset of [n] of weight <= CAP,
// enumerated at start-up by this checker's own ruler DFS (all (M-1)-mark rulers of length <= n - 1, every offset), sorted
// by (weight, mask). Any Sidon (M-1)-set outside the pool weighs >= CAP + 1.
// F(U, d): lower bound on the total weight of d pairwise disjoint Sidon (M-1)-subsets of U. L = pool sets inside U (pool
// order). d = 0: 0. L empty: d (CAP + 1). Else F = w(L[0]) + F(U minus point p, d - 1), where p is the point of L[0]
// maximizing the length of the prefix of L whose sets all contain p (ties: smallest p). Proof (induction on d): of d
// disjoint sets inside U at most one contains p; d - 1 others lie inside U - p (weigh >= F(U - p, d - 1)); the remaining
// one weighs >= min(w(L[0]), CAP + 1) = w(L[0]) (pool sets inside U are L; others weigh > CAP). Any p is sound.
// Use, only in a profile whose short classes all have M - 1 points (d = their number), for a clique record at a node with
// uncovered points R0: B0 = W(R0) - F(R0, d). A leaf (R0 minus the chosen full sets c_1..c_NF) is generated (counted,
// hashed) only if w(c_1) + ... + w(c_NF) <= B0: its short classes are d disjoint Sidon (M-1)-subsets of R0 covering
// R0 - c_1 - ... - c_NF, so W(R0) - sum w(c_i) = their weight >= F(R0, d). Each generated leaf R with W(R) < F(R, d) is
// infeasible by the same argument (the split's classes are inside R).
static const int LA = 45; static int locCap = 0; static int wt45[128]; static vector<pair<int, u128>> pool;
static inline int wOf(u128 s) { int w = 0; for (u128 y = s; y; y &= y - 1) w += wt45[lowest(y)]; return w; }
static thread_local bool locOn = false; static thread_local int locD = 0;   // per chunk: profile is d short classes of M - 1
// recPool: the pool sets inside the current clique record's R0, in pool order (every leaf of the record lies in R0, so
// filtering recPool gives the same L as filtering pool); empty use flag = filter the whole pool
static thread_local vector<pair<int, u128>> recPool; static thread_local bool useRec = false;
static int floorF(u128 U, int d) {
  static thread_local vector<pair<int, u128>> L, L2; L.clear();
  for (auto& q : (useRec ? recPool : pool)) if (!(q.second & ~U)) L.push_back(q);
  int F = 0;
  for (int j = 0; j < d; j++) {
    if (L.empty()) return F + (d - j) * (locCap + 1);
    F += L[0].first;
    int bp = -1; size_t best = 0;
    for (u128 y = L[0].second; y; y &= y - 1) {
      int p = lowest(y); size_t e = 0; while (e < L.size() && (L[e].second & bit(p))) e++;
      if (bp < 0 || e > best) { best = e; bp = p; }
    }
    L2.clear(); for (auto& q : L) if (!(q.second & bit(bp))) L2.push_back(q); L.swap(L2);
  }
  return F;
}
static atomic<long long> locLeafCuts{0}; static thread_local long long locCutsT = 0;   // per-thread, summed at job end
static long long locSelf = 0;   // --loc-selftest N (opt-in: exits after the test, never VALID)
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
// that would repeat a difference; bounds: enough available points; {last, mk[nm], ..., mk[t-1]} is a Sidon
// (r+1)-set whose r consecutive gaps are distinct unused differences, so last + max(G[r+1], minGapSum(D, r))
// <= max available point (at nm = 1, span >= G[t]); each candidate x starts a Sidon r-set, so x + G[r] <= hiAv)
static void grow(u128 R, int t, int* mk, int nm, u128 D, u128 F, u128 X, vector<u128>& out) {
  if (nm == t) { out.push_back(X); return; }
  int last = mk[nm - 1], r = t - nm;
  u128 av = R & ~F & ~lowMask(last + 1);
  if (popc(av) < r) return;
  int hiAv = highest(av);
  int s = max(G[r + 1], minGapSum(D, r));
  if (last + s > hiAv) return;
  for (u128 y = av; y && popc(y) >= r; y &= y - 1) {
    int x = lowest(y);
    if (x + G[r] > hiAv) break;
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
    for (u128 y = sfR0; y; y &= y - 1) { int q = lowest(y); if (q + b > 127 || !(sfR0 & bit(q + b))) continue; setsWithMin(sfR0 & lowMask(q + b + 1), q, t, L, b, b); }
    if (!tab[t].on || b > tab[t].maxLen) { size_t w = 0; for (u128 X : L) if (highest(X) - lowest(X) == b) L[w++] = X; L.resize(w); }
    sort(L.begin(), L.end());
  }
  return L;
}
static bool sfRec(u128 R, int classes, int s0, u128 X0) {
  if (classes == 1) { for (int t = 1; t < 16; t++) if (need[t]) return popc(R) == t && isSidon(R); }
  long long sum; int bott; extremes(R, classes, sum, bott);
  // Every Sidon class of size t >= 2 has span >= G[t] (exact minimum length of a t-mark Golomb ruler),
  // so the shortest remaining class has span >= min_{need[t] > 0} G[t], and each size t requires b >= G[t].
  int minG = 1 << 30;
  for (int t = 2; t < 16; t++) if (need[t]) minG = min(minG, G[t]);
  for (int b = max(s0, max(minG, 1)); b <= bott && (long long)b * classes <= sum; b++)
    for (int t = 2; t < 16; t++) {
      if (!need[t] || b < G[t]) continue;
      for (u128 X : sfList(t, b)) {
        if ((X & ~R) || (b == s0 && X <= X0)) continue;
        long long s2; int b2; extremes(R & ~X, classes - 1, s2, b2);
        if (b2 < b || (long long)b * (classes - 1) > s2) continue;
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
// Positive-control mode (--control-leaf, opt-in, never used for a verdict): only the leaf whose point set is ctrlR
// is decided; every other leaf is counted and hashed but not decided. A run in this mode never prints VALID.
static bool ctrlMode = false; static u128 ctrlR = 0; static atomic<long long> ctrlHits{0};
// Leaf sub-ranges of one task chunk (--task K:ID --sub r m, opt-in): inside the job, the leaves are numbered 0, 1, ...
// in the order the checker reaches them; only those with number = r mod m are decided. Every record, node, leaf
// count and hash is still checked. The m runs r = 0..m-1 together decide every leaf of the chunk.
static thread_local long long leafBase = 0; static thread_local int tSubR = 0, tSubM = 0;
// --loc-crosscheck (opt-in test mode, never VALID): every clique record with a light-pool budget is enumerated a second
// time with no budget, counting only leaves R with W(R) >= F(R0, d) (equivalent to: chosen full sets weigh <= B0, since
// they are R0 - R); count and hash must equal the budgeted enumeration. Tests the budget plumbing of every clique path.
static bool locXc = false; static thread_local bool xcPass = false; static thread_local int xcF = 0; static thread_local long long xcN = 0; static thread_local u64 xcH = 0;
static atomic<long long> xcRecords{0};
static void leaf(u128 R) {
  if (xcPass) { if (wOf(R) >= xcF) { xcN++; xcH += leafMix(R); } return; }
  long long idx = leafCount - leafBase;
  leafCount++; hashAcc += leafMix(R);
  if (tSubM && idx % tSubM != tSubR) return;
  if (ctrlMode) { if (R != ctrlR) return; ctrlHits++; }
  if (locOn && wOf(R) < floorF(R, locD)) { locCutsT++; return; }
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
// Endpoint bounds for r pairwise disjoint sets with minima in mn and maxima in mx
// (precondition: popc(mn) >= r, popc(mx) >= r, 1 <= r <= 16).
// Let S_0 < .. < S_{r-1} be the r smallest points of mn and T_0 < .. < T_{r-1} the r largest of mx:
//   (a) sum of spans = sum(max) - sum(min) <= sum_i (T_i - S_i) = spanCap;
//   (b) ordering the r sets by increasing minimum, sets i..r-1 have minima >= S_i and r-i distinct
//       maxima in mx (the least of which is <= T_i), so the shortest set has span <= min_i (T_i - S_i) = bott.
static inline void endBounds(u128 mn, u128 mx, int r, long long& spanCap, int& bott) {
  int lo[16], tp[16]; u128 y = mn;
  for (int i = 0; i < r; i++) { lo[i] = lowest(y); y &= y - 1; }
  y = mx; for (int i = r - 1; i >= 0; i--) { int h = highest(y); tp[i] = h; y &= ~bit(h); }
  long long cap = 0; int bt = 1 << 30;
  for (int i = 0; i < r; i++) { int d = tp[i] - lo[i]; cap += d; if (d < bt) bt = d; }
  spanCap = cap; bott = bt;
}
// Local uint64_t bitset context for clique enumeration (independent of pack_v3; handles arbitrary list
// sizes, including NF = 5 roots with 32,768+ candidates, without blowing L3 cache).
// disj[p * W + w] has bit j set iff point p is NOT in ms[j]. When m <= 2048 (useAdj), upper-triangular
// disjointness rows adj[c * W + w] (bit j set iff c < j < m and ms[c] & ms[j] == 0) are cached lazily;
// larger roots intersect disj[] directly and re-compact surviving children into L1-resident contexts.
struct CliqueCtx {
  int m = 0, W = 0; bool useAdj = false;
  int lastOfSpan[128];
  vector<u128> ms; vector<int> sp, lo, hi, wt;     // wt: tent weight (light-pool budget)
  vector<u64> disj, adj; vector<uint8_t> adjReady;
  void initBitset(int nCand) {
    m = nCand; W = (m + 63) >> 6; useAdj = (m <= 2048);
    fill(lastOfSpan, lastOfSpan + 128, -1);
    for (int i = 0; i < m; i++) lastOfSpan[sp[i]] = i;
    for (int s = 1; s < 128; s++) if (lastOfSpan[s] < lastOfSpan[s - 1]) lastOfSpan[s] = lastOfSpan[s - 1];
    disj.assign((size_t)128 * W, ~0ULL);
    for (int i = 0; i < m; i++) {
      int wi = i >> 6; u64 clr = ~(1ULL << (i & 63));
      for (u128 y = ms[i]; y; y &= y - 1) disj[(size_t)lowest(y) * W + wi] &= clr;
    }
    if (useAdj) { adjReady.assign(m, 0); if (adj.size() < (size_t)m * W) adj.resize((size_t)m * W); }
  }
  void buildFromIdx(const CliqueCtx& src, const int* idx, int cnt) {
    ms.resize(cnt); sp.resize(cnt); lo.resize(cnt); hi.resize(cnt); wt.resize(cnt);
    for (int i = 0; i < cnt; i++) {
      int c = idx[i]; ms[i] = src.ms[c]; sp[i] = src.sp[c]; lo[i] = src.lo[c]; hi[i] = src.hi[c]; wt[i] = src.wt[c];
    }
    initBitset(cnt);
  }
  const u64* getAdj(int c) {
    u64* row = adj.data() + (size_t)c * W;
    if (adjReady[c]) return row;
    int pts[20], npts = 0;
    for (u128 y = ms[c]; y; y &= y - 1) pts[npts++] = lowest(y);
    int rw0 = (c + 1) >> 6;
    for (int w = 0; w < rw0; w++) row[w] = 0;
    u64 rm0 = ~0ULL << ((c + 1) & 63);
    u64 mLast = (m & 63) ? ((1ULL << (m & 63)) - 1ULL) : ~0ULL;
    for (int w = rw0; w < W; w++) {
      u64 q = (w == rw0 ? rm0 : ~0ULL) & (w == W - 1 ? mLast : ~0ULL);
      for (int t = 0; t < npts; t++) { q &= disj[(size_t)pts[t] * W + w]; if (!q) break; }
      row[w] = q;
    }
    adjReady[c] = 1;
    return row;
  }
};
struct CliqueBuf { vector<u64> P; vector<int> childIdx; vector<u128> sufMin, sufMax; };
static thread_local CliqueCtx cliquePool[17];
static thread_local CliqueBuf cliqueBuf[18];
// Forced-Endpoint Filter (FEP) + P2/P3 span bounds iterated to fixed point on idx[0..cnt-1] (key order).
// Soundness: let F be any rem-clique in idx with sum_{c in F} span(c) <= left.
//   1. The rem sets of F are pairwise disjoint, so their minima (maxima) are rem distinct points of
//      A (B), forcing |A| >= rem, |B| >= rem, sum span <= spanCap(A, B, rem) (tightening left),
//      sum span >= max(lowA, lowB) (sum of rem smallest per-min / per-max spans), and
//      min_{c in F} span(c) <= min(left / rem, bott(A, B, rem)).
//   2. For every c in F, the other rem-1 sets F \ {c} are pairwise disjoint and disjoint from c, so
//      their minima lie in A \ c and maxima in B \ c (giving |A \ c| >= rem - 1, |B \ c| >= rem - 1),
//      and their spans sum to at least max(lowA - maxA, lowB - maxB), forcing span(c) <= hiLim.
// Hence no member of any valid rem-clique is removed; shrinking idx monotonically shrinks A and B,
// reaching a unique fixed point while preserving strict key order and the exact set of rem-cliques.
static bool fepCompact(const CliqueCtx& C, int rem, int* idx, int& cnt, long long& left) {
  while (true) {
    if (cnt < rem) return false;
    u128 A = 0, B = 0; int mspA[128], mspB[128];
    for (int i = 0; i < cnt; i++) {
      int c = idx[i], u = C.lo[c], v = C.hi[c];
      if (!(A & bit(u))) { A |= bit(u); mspA[u] = C.sp[c]; }   // key order: first seen = least span
      if (!(B & bit(v))) { B |= bit(v); mspB[v] = C.sp[c]; }
    }
    int na = popc(A), nb = popc(B);
    if (na < rem || nb < rem) return false;
    long long spanCap; int bott;
    endBounds(A, B, rem, spanCap, bott);
    if (spanCap < left) left = spanCap;
    int va[128], vb[128], ia = 0, ib = 0;
    for (u128 y = A; y; y &= y - 1) va[ia++] = mspA[lowest(y)];
    for (u128 y = B; y; y &= y - 1) vb[ib++] = mspB[lowest(y)];
    if (na > rem) nth_element(va, va + rem, va + na);
    if (nb > rem) nth_element(vb, vb + rem, vb + nb);
    long long lowA = 0, lowB = 0; int maxA = 0, maxB = 0;
    for (int i = 0; i < rem; i++) {
      lowA += va[i]; if (va[i] > maxA) maxA = va[i];
      lowB += vb[i]; if (vb[i] > maxB) maxB = vb[i];
    }
    if (lowA > left || lowB > left) return false;
    if (C.sp[idx[0]] > min(left / rem, (long long)bott)) return false;
    long long hiLim = left - max(lowA - maxA, lowB - maxB);
    int cnt2 = 0;
    for (int i = 0; i < cnt; i++) {
      int c = idx[i];
      if (C.sp[c] > hiLim) break;
      u128 s = C.ms[c];
      if (popc(A & ~s) < rem - 1 || popc(B & ~s) < rem - 1) continue;
      idx[cnt2++] = c;
    }
    if (cnt2 == cnt) return true;
    cnt = cnt2;
  }
}
// Recursive clique enumerator: emits leaf(R \ union(F)) EXACTLY ONCE for every rem-clique F subset of
// idx[0..cnt-1] (strictly increasing key-order indices in ctx, non-decreasing spans) with sum span <= left.
// Exactly-once enumeration argument:
//   * Canonical form: every rem-clique F has a unique strictly increasing index sequence c_1 < .. < c_rem
//     with span(c_1) <= .. <= span(c_rem). FEP, bitset extraction, and re-compaction preserve strict order.
//   * At most once: iterating i = 0..cnt-1 fixes c_1 = idx[i] and recurses only on indices > c_1 disjoint
//     from c_1, so distinct i yield cliques with distinct minimum indices; by induction on rem, no clique
//     is emitted twice.
//   * At least once: for any valid F = {c_1 < .. < c_rem}, FEP retains all of F (proved above). At i
//     with idx[i] = c_1: rem*span(c_1) <= sum span <= left and cnt - 1 - i >= rem - 1, so the loop does
//     not break early. The remaining rem - 1 sets lie strictly after i, are disjoint from c_1, and each
//     has span >= span(c_1), so their minima/maxima lie in smn = sufMin[i+1] & ~ms[c_1] and
//     smx = sufMax[i+1] & ~ms[c_1] (|smn|, |smx| >= rem - 1), their span sum lies in
//     [(rem-1)*span(c_1), min(left - span(c_1), childCap)], their least span <= childBott (so
//     childBott >= span(c_1)), and each has span <= childLeft - (rem-2)*span(c_1) = hiLim. Thus c_1
//     passes the endpoint lookahead, {c_2, ..., c_rem} subset of child, and by induction F is emitted once.
static thread_local int locB0 = INT_MAX;   // light-pool budget of the current clique record (INT_MAX: off)
// acc = weight of the full sets chosen so far below the record; a leaf is generated only if its total is <= locB0
static void cliqueRec(CliqueCtx& ctx, int rem, int* idx, int cnt, long long left, u128 R, bool fepDone, int acc) {
  if (rem == 2) {
    if (cnt <= 32) {
      for (int i = 0; i < cnt; i++) {
        int c = idx[i], spc = ctx.sp[c];
        if ((long long)spc * 2 > left) break;
        long long lim = left - spc; u128 sc = ctx.ms[c], R2 = R & ~sc; int bw = locB0 - acc - ctx.wt[c];
        for (int j = i + 1; j < cnt; j++) {
          int d = idx[j]; if (ctx.sp[d] > lim) break;
          if (!(ctx.ms[d] & sc) && ctx.wt[d] <= bw) leaf(R2 & ~ctx.ms[d]);
        }
      }
      return;
    }
    CliqueBuf& lb = cliqueBuf[2];
    int wMin = idx[0] >> 6, wMax = idx[cnt - 1] >> 6;
    if ((int)lb.P.size() < ctx.W) lb.P.resize(ctx.W);
    memset(lb.P.data() + wMin, 0, (size_t)(wMax - wMin + 1) * sizeof(u64));
    for (int i = 0; i < cnt; i++) lb.P[idx[i] >> 6] |= 1ULL << (idx[i] & 63);
    for (int i = 0; i < cnt; i++) {
      int c = idx[i], spc = ctx.sp[c];
      if ((long long)spc * 2 > left) break;
      long long lim = left - spc;
      int hiEnd = min(ctx.lastOfSpan[(int)min(lim, 127LL)], idx[cnt - 1]);
      if (hiEnd <= c) continue;
      int w0 = (c + 1) >> 6, hw = hiEnd >> 6;
      u64 m0 = ~0ULL << ((c + 1) & 63);
      u64 mEnd = (hiEnd & 63) == 63 ? ~0ULL : ((1ULL << ((hiEnd & 63) + 1)) - 1ULL);
      u128 sc = ctx.ms[c], R2 = R & ~sc; int bw = locB0 - acc - ctx.wt[c];
      if (ctx.useAdj) {
        const u64* row = ctx.getAdj(c);
        for (int w = w0; w <= hw; w++) {
          u64 q = lb.P[w] & row[w];
          if (w == hw) q &= mEnd;
          int base = w << 6;
          while (q) { int e = base + __builtin_ctzll(q); if (ctx.wt[e] <= bw) leaf(R2 & ~ctx.ms[e]); q &= q - 1; }
        }
      } else {
        int pts[20], npts = 0;
        for (u128 y = sc; y; y &= y - 1) pts[npts++] = lowest(y);
        for (int w = w0; w <= hw; w++) {
          u64 q = lb.P[w];
          if (w == w0) q &= m0;
          if (w == hw) q &= mEnd;
          if (!q) continue;
          for (int t = 0; t < npts; t++) { q &= ctx.disj[(size_t)pts[t] * ctx.W + w]; if (!q) break; }
          int base = w << 6;
          while (q) { int e = base + __builtin_ctzll(q); if (ctx.wt[e] <= bw) leaf(R2 & ~ctx.ms[e]); q &= q - 1; }
        }
      }
    }
    return;
  }
  if (!fepDone && !fepCompact(ctx, rem, idx, cnt, left)) return;
  CliqueCtx* cp = &ctx;
  if (!fepDone && cnt > 24 && (!ctx.useAdj || (rem >= 4 && ctx.W > 8 && cnt * 4 <= ctx.m))) {
    CliqueCtx& sub = cliquePool[rem];
    sub.buildFromIdx(ctx, idx, cnt);
    for (int i = 0; i < cnt; i++) idx[i] = i;
    cp = &sub;
  }
  CliqueCtx& C = *cp;
  CliqueBuf& lb = cliqueBuf[rem];
  if ((int)lb.sufMin.size() < cnt + 1) { lb.sufMin.resize(cnt + 1); lb.sufMax.resize(cnt + 1); }
  if ((int)lb.childIdx.size() < cnt) lb.childIdx.resize(cnt);
  lb.sufMin[cnt] = 0; lb.sufMax[cnt] = 0;
  for (int i = cnt - 1; i >= 0; i--) {
    int c = idx[i];
    lb.sufMin[i] = lb.sufMin[i + 1] | bit(C.lo[c]);
    lb.sufMax[i] = lb.sufMax[i + 1] | bit(C.hi[c]);
  }
  bool useBits = cnt > 24;
  if (useBits) {
    int wMin = idx[0] >> 6, wMax = idx[cnt - 1] >> 6;
    if ((int)lb.P.size() < C.W) lb.P.resize(C.W);
    memset(lb.P.data() + wMin, 0, (size_t)(wMax - wMin + 1) * sizeof(u64));
    for (int i = 0; i < cnt; i++) lb.P[idx[i] >> 6] |= 1ULL << (idx[i] & 63);
  }
  int* child = lb.childIdx.data();
  for (int i = 0; i < cnt; i++) {
    int c = idx[i], spc = C.sp[c];
    if ((long long)spc * rem > left || cnt - 1 - i < rem - 1) break;
    if (acc + C.wt[c] > locB0) continue;
    u128 sc = C.ms[c];
    u128 smn = lb.sufMin[i + 1] & ~sc;
    if (popc(smn) < rem - 1) continue;
    u128 smx = lb.sufMax[i + 1] & ~sc;
    if (popc(smx) < rem - 1) continue;
    long long childCap; int childBott;
    endBounds(smn, smx, rem - 1, childCap, childBott);
    if (childCap < (long long)(rem - 1) * spc || childBott < spc) continue;
    long long childLeft = min(left - spc, childCap);
    long long hiLim = childLeft - (long long)(rem - 2) * spc;
    int childCnt = 0;
    if (!useBits) {
      for (int j = i + 1; j < cnt; j++) {
        int d = idx[j]; if (C.sp[d] > hiLim) break;
        if (!(C.ms[d] & sc)) child[childCnt++] = d;
      }
    } else {
      int hiEnd = min(C.lastOfSpan[(int)min(hiLim, 127LL)], idx[cnt - 1]);
      if (hiEnd <= c) continue;
      int w0 = (c + 1) >> 6, hw = hiEnd >> 6;
      u64 m0 = ~0ULL << ((c + 1) & 63);
      u64 mEnd = (hiEnd & 63) == 63 ? ~0ULL : ((1ULL << ((hiEnd & 63) + 1)) - 1ULL);
      if (C.useAdj) {
        const u64* row = C.getAdj(c);
        for (int w = w0; w <= hw; w++) {
          u64 q = lb.P[w] & row[w];
          if (w == hw) q &= mEnd;
          int base = w << 6;
          while (q) { child[childCnt++] = base + __builtin_ctzll(q); q &= q - 1; }
        }
      } else {
        int pts[20], npts = 0;
        for (u128 y = sc; y; y &= y - 1) pts[npts++] = lowest(y);
        for (int w = w0; w <= hw; w++) {
          u64 q = lb.P[w];
          if (w == w0) q &= m0;
          if (w == hw) q &= mEnd;
          if (!q) continue;
          for (int t = 0; t < npts; t++) { q &= C.disj[(size_t)pts[t] * C.W + w]; if (!q) break; }
          int base = w << 6;
          while (q) { child[childCnt++] = base + __builtin_ctzll(q); q &= q - 1; }
        }
      }
    }
    if (childCnt >= rem - 1) cliqueRec(C, rem - 1, child, childCnt, childLeft, R & ~sc, false, acc + C.wt[c]);
  }
}
// leaves below a clique node: rem more sets from P (key order), span sum <= left (see README)
static void clique(int rem, const int* P, int np, long long left, u128 R) {
  if (np < rem) return;
  if (rem == 2 && np <= 32) {
    for (int i = 0; i < np; i++) {
      int c = P[i]; if ((long long)spanOf[c] * 2 > left) break;
      long long lim = left - spanOf[c]; u128 sc = S[c], R2 = R & ~sc; int bw = locB0 == INT_MAX ? INT_MAX : locB0 - wOf(sc);
      for (int j = i + 1; j < np && spanOf[P[j]] <= lim; j++)
        if (!(S[P[j]] & sc) && (bw == INT_MAX || wOf(S[P[j]]) <= bw)) leaf(R2 & ~S[P[j]]);
    }
    return;
  }
  CliqueCtx& root = cliquePool[rem];
  root.ms.resize(np); root.sp.resize(np); root.lo.resize(np); root.hi.resize(np); root.wt.resize(np);
  for (int i = 0; i < np; i++) {
    int c = P[i]; root.ms[i] = S[c]; root.sp[i] = spanOf[c]; root.lo[i] = minOf[c]; root.hi[i] = maxOf[c]; root.wt[i] = wOf(S[c]);
  }
  auto& ridx = cliqueBuf[rem + 1].childIdx;
  if ((int)ridx.size() < np) ridx.resize(np);
  for (int i = 0; i < np; i++) ridx[i] = i;
  int m = np;
  if (!fepCompact(root, rem, ridx.data(), m, left)) return;
  for (int i = 0; i < m; i++) {
    int j = ridx[i];
    if (i != j) { root.ms[i] = root.ms[j]; root.sp[i] = root.sp[j]; root.lo[i] = root.lo[j]; root.hi[i] = root.hi[j]; root.wt[i] = root.wt[j]; }
    ridx[i] = i;
  }
  root.ms.resize(m); root.sp.resize(m); root.lo.resize(m); root.hi.resize(m); root.wt.resize(m);
  if ((rem == 2 && m > 32) || (rem >= 3 && m > 24)) root.initBitset(m);
  cliqueRec(root, rem, ridx.data(), m, left, R, true, 0);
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
    locB0 = INT_MAX; useRec = false;
    if (locOn && NF >= 2) { locB0 = wOf(unc) - floorF(unc, locD); recPool.clear(); for (auto& q : pool) if (!(q.second & ~unc)) recPool.push_back(q); useRec = true; }
    if ((int)list.size() >= NF) {
      if (NF == 1) for (int c : list) leaf(unc & ~S[c]);
      else clique(NF, list.data(), list.size(), budget, unc);
    }
    if (locXc && locB0 != INT_MAX && (int)list.size() >= NF) {
      int B0 = locB0; locB0 = INT_MAX; xcPass = true; xcF = wOf(unc) - B0; xcN = 0; xcH = 0;
      if (NF == 1) for (int c : list) leaf(unc & ~S[c]); else clique(NF, list.data(), list.size(), budget, unc);
      xcPass = false; xcRecords++;
      if (xcN != leafCount - l0 || xcH != hashAcc - h0) reject("loc cross-check: budgeted clique enumeration differs from the filtered full one");
    }
    locB0 = INT_MAX; useRec = false;
    long long nl = rd.var(); u64 h = rd.u64v();
    if (nl != leafCount - l0 || h != hashAcc - h0)
      reject("clique leaf count/hash mismatch: trace " + to_string(nl) + ", checker " + to_string(leafCount - l0));
    cliqueLeaves += nl; return;
  }
  if (code != 'B') reject(string("unknown record code ") + to_string(code));
  if (p2) reject("B at a node where P2 holds");
  long long budget = b.top - b.bot;
  vector<u128> cm, sufMin, sufMax;
  if (!rootKids && nc > 0 && (long long)spanOf[cand[0]] * NF <= budget) {
    cm.resize(nc);
    for (int i = 0; i < nc; i++) cm[i] = S[cand[i]];
    if (NF >= 2) {
      sufMin.assign(nc + 1, 0); sufMax.assign(nc + 1, 0);
      for (int i = nc - 1; i >= 0; i--) {
        sufMin[i] = sufMin[i + 1] | bit(minOf[cand[i]]);
        sufMax[i] = sufMax[i + 1] | bit(maxOf[cand[i]]);
      }
    }
  }
  for (int i = 0; i < nc; i++) {
    int x = cand[i];
    if ((long long)spanOf[x] * NF > budget) break;      // spans are non-decreasing: the rest is over budget too
    if (rootKids) {
      u128 r = 0; for (u128 y = S[x]; y; y &= y - 1) r |= bit(n + 1 - lowest(y));
      if (!refl || S[x] <= r) rootKids->push_back(x);
      continue;
    }
    u128 sx = cm[i];
    // Fast path for '2' (P2) records whose child list was never built by the search: every candidate of
    // the real child has index j > i and is disjoint from S[x], so its minimum (maximum) lies in
    // sufMin[i+1] & ~S[x] (sufMax[i+1] & ~S[x]). Fewer than NF - 1 distinct points there guarantees P2
    // holds on the real child. Any other code (or a '2' not caught by the superset test) builds sub.
    if (NF >= 2 && rd.p < rd.e && *rd.p == '2' &&
        (popc(sufMin[i + 1] & ~sx) < NF - 1 || popc(sufMax[i + 1] & ~sx) < NF - 1)) {
      rd.u8(); nodesChecked++; continue;
    }
    vector<int> sub(nc - i - 1); int ns = 0;     // the later candidates disjoint from S[x]; branch-free: write, advance if disjoint
    for (int j = i + 1; j < nc; j++) { sub[ns] = cand[j]; ns += !(cm[j] & sx); }
    sub.resize(ns);
    node(rd, sub, covered | sx, NF - 1, nullptr);
  }
  if (rd.u8() != 'E') reject("branch: trace has more children than the checker");
}

// ---------------- SHA-256 (FIPS 180-4), for binding done records to chunk bytes ----------------
static string sha256hex(const unsigned char* m, size_t len) {
  static const uint32_t K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,
    0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,
    0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,
    0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
  uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  auto rotr = [](uint32_t x, int r) { return (x >> r) | (x << (32 - r)); };
  vector<unsigned char> buf(m, m + len); buf.push_back(0x80);
  while (buf.size() % 64 != 56) buf.push_back(0);
  for (int i = 7; i >= 0; i--) buf.push_back((unsigned char)((u64)len * 8 >> (8 * i)));
  for (size_t off = 0; off < buf.size(); off += 64) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = (uint32_t)buf[off + 4*i] << 24 | (uint32_t)buf[off + 4*i + 1] << 16 | (uint32_t)buf[off + 4*i + 2] << 8 | buf[off + 4*i + 3];
    for (int i = 16; i < 64; i++) {
      uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3), s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
      w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
      uint32_t t1 = hh + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i];
      uint32_t t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
      hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
  }
  char out[65]; for (int i = 0; i < 8; i++) snprintf(out + 8 * i, 9, "%08x", h[i]);
  return string(out, 64);
}

// ---------------- main ----------------
struct Prof { vector<int> parts; bool rootSeen = false; vector<int> kids; vector<char> done, seen; };
static vector<Prof> profs;
static void genProfiles(int s, int maxPart, vector<int>& cur) {
  if (s == 0) { profs.push_back(Prof()); profs.back().parts = cur; return; }
  if ((int)cur.size() == k) return;
  for (int p = min(s, maxPart); p >= 1; p--) { cur.push_back(p); genProfiles(s - p, p, cur); cur.pop_back(); }
}
int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  vector<string> files, doneIn; vector<pair<int, int>> tabs; bool verbose = false; int nthreads = 1, part = -1, nparts = 0; string doneOut;
  string taskSel; int subR = 0, subM = 0; set<string> excluded;   // --task K:ID [--sub r m]; --exclude-task K:ID (split runs)
  for (int i = 1; i < argc; i++) {
    string a = argv[i];
    if (a == "--tab" && i + 1 < argc) { string v = argv[++i]; size_t c = v.find(':'); tabs.push_back({atoi(v.c_str()), c == string::npos ? 127 : atoi(v.c_str() + c + 1)}); } else if (a == "--threads" && i + 1 < argc) nthreads = max(1, atoi(argv[++i]));
    else if (a == "--control-leaf" && i + 1 < argc) { ctrlMode = true; string v = argv[++i]; for (char& ch : v) if (ch == ',') ch = ' ';
      const char* q = v.c_str(); char* e; long x; while ((x = strtol(q, &e, 10)), e != q) { if (x < 1 || x > 127) { fprintf(stderr, "bad --control-leaf point\n"); return 2; } ctrlR |= bit((int)x); q = e; } }
    else if (a == "--part" && i + 1 < argc) part = atoi(argv[++i]); else if (a == "--nparts" && i + 1 < argc) nparts = atoi(argv[++i]);
    else if (a == "--done-out" && i + 1 < argc) doneOut = argv[++i]; else if (a == "--done-in" && i + 1 < argc) doneIn.push_back(argv[++i]);
    else if (a == "--sf" && i + 1 < argc) sfMode = atoi(argv[++i]);
    else if (a == "--task" && i + 1 < argc) taskSel = argv[++i];
    else if (a == "--sub" && i + 2 < argc) { subR = atoi(argv[++i]); subM = atoi(argv[++i]); }
    else if (a == "--exclude-task" && i + 1 < argc) excluded.insert(argv[++i]);
    else if (a == "--loc-crosscheck") locXc = true;
    else if (a == "--loc-selftest" && i + 1 < argc) locSelf = atoll(argv[++i]);
    else if (a == "-v") verbose = true; else files.push_back(a);
  }
  bool splitMode = nparts > 0 || part >= 0 || !doneOut.empty() || !taskSel.empty();
  if (!taskSel.empty() && (nparts > 0 || part >= 0 || doneOut.empty())) { fprintf(stderr, "--task needs --done-out and no --part/--nparts\n"); return 2; }
  if (subM && (taskSel.empty() || subM < 2 || subR < 0 || subR >= subM)) { fprintf(stderr, "--sub r m needs --task, m >= 2 and 0 <= r < m\n"); return 2; }
  if (!excluded.empty() && (!splitMode || !taskSel.empty())) { fprintf(stderr, "--exclude-task only with --part/--nparts\n"); return 2; }
  if (ctrlMode && (splitMode || !doneIn.empty())) { fprintf(stderr, "--control-leaf cannot be combined with split checking\n"); return 2; }
  if (ctrlMode) printf("CONTROL MODE: only the leaf given by --control-leaf is decided; this run cannot accept\n");
  if (files.empty() || (splitMode && taskSel.empty() && (nparts < 1 || part < 0 || part >= nparts || doneOut.empty()))) {
    fprintf(stderr, "usage: check_trace [--tab t[:L]]... [--threads T] [-v] [--part i --nparts m [--exclude-task K:ID]... --done-out F]\n"
                    "                   [--task K:ID [--sub r m] --done-out F] [--done-in F]... FILE...\n"); return 2;
  }
  vector<string> data;
  for (auto& f : files) {
    FILE* fp = fopen(f.c_str(), "rb"); if (!fp) reject("cannot open " + f);
    string s; char buf[1 << 16]; size_t r; while ((r = fread(buf, 1, sizeof buf, fp)) > 0) s.append(buf, r); fclose(fp);
    if (s.size() < 12 || s.compare(0, 8, "SRTRACE1")) reject("bad header in " + f);
    int fn = (unsigned char)s[8], fk = (unsigned char)s[9], fr = (unsigned char)s[10], fc = (unsigned char)s[11];
    if (data.empty()) { n = fn; k = fk; refl = fr; locCap = fc; } else if (fn != n || fk != k || fr != refl || fc != locCap) reject("files disagree on n, k, reflection or light-pool cap");
    data.push_back(s);
  }
  if (n < 1 || n > 127 || k < 1 || k > 16 || refl > 1) reject("bad n, k or reflection flag (need 1 <= n <= 127, 1 <= k <= 16)");   // k <= 16: per-class arrays hold 16
  ALL = lowMask(n + 1) & ~(u128)1;
  auto tS = chrono::steady_clock::now();
  // Bootstrap G[1..M] and prove no (M+1)-subset of [n] by strong induction on r: G[1] = 0; for r >= 2,
  // hasRuler(r, L, nthreads) reads only G[1..r-1] (already proved exact). If no r-mark ruler has
  // length <= n - 1, then M = r - 1; else G[r] is the least L >= max(G[r-1]+1, r*(r-1)/2) with one.
  G[1] = 0; M = 1;
  for (int r = 2; r < 20; r++) {
    int minL = max(G[r - 1] + 1, r * (r - 1) / 2), wl = n - 1;
    if (minL > n - 1 || !hasRuler(r, n - 1, nthreads, &wl)) break;
    int g = wl;
    for (int L = minL; L < g; L++) if (hasRuler(r, L, nthreads)) { g = L; break; }
    G[r] = g; M = r;
  }
  if (locCap > 0 && M < 2) reject("light-pool cap set but M < 2");
  printf("Golomb G[1..%d]:", M); for (int r = 1; r <= M; r++) printf(" %d", G[r]); printf("\n");
  printf("claim: [%d] has no partition into %d Sidon sets; largest Sidon subset of [%d]: %d (no %d-subset)\n", n, k, n, M, M + 1);
  int slack = k * M - n;
  if (slack < 0) { printf("k*M < n: every class has at most M points\nVERDICT: VALID -- [%d] has no partition into %d Sidon sets\n", n, k); return 0; }
  for (u128 r : allRulers(M, n - 1, nthreads))
    { int L = highest(r); for (int a = 1; a + L <= n; a++) S.push_back(r << a); }
  sort(S.begin(), S.end(), [](u128 a, u128 b) { int sa = highest(a) - lowest(a), sb = highest(b) - lowest(b); return sa != sb ? sa < sb : a < b; });
  for (u128 s : S) { minOf.push_back(lowest(s)); maxOf.push_back(highest(s)); spanOf.push_back(highest(s) - lowest(s)); }
  printf("Sidon %d-subsets of [%d]: %zu (start-up %.1f s)\n", M, n, S.size(), chrono::duration<double>(chrono::steady_clock::now() - tS).count());
  for (auto [t, L] : tabs) if (t >= 4 && t < M) buildTable(t, L);
  if (locCap > 0) {
    auto tP = chrono::steady_clock::now();
    for (int x = 0; x < 128; x++) wt45[x] = (x < 1 || x > n) ? 0 : max({LA - x, 0, x - (n + 1 - LA)});
    vector<vector<pair<int, u128>>> pp(max(nthreads, 1));
    forEachRulerPar(M - 1, n - 1, nthreads, [&](int t, u128 r) { int L = highest(r); for (int a = 1; a + L <= n; a++) { int w = wOf(r << a); if (w <= locCap) pp[t].push_back({w, r << a}); } });
    for (auto& v : pp) pool.insert(pool.end(), v.begin(), v.end());
    sort(pool.begin(), pool.end());
    for (size_t i = 1; i < pool.size(); i++) if (pool[i] == pool[i - 1]) reject("light pool: duplicate set");
    for (auto& q : pool) if (popc(q.second) != M - 1 || !isSidon(q.second) || (q.second & ~ALL)) reject("light pool: bad set");
    printf("light pool: %zu Sidon %d-subsets of [%d] with tent weight (a = %d) <= %d (%.1f s)\n", pool.size(), M - 1, n, LA, locCap, chrono::duration<double>(chrono::steady_clock::now() - tP).count());
    if (locSelf > 0) {   // random d disjoint Sidon (M-1)-sets (pool sets, or a full set minus one point) inside a superset U
      mt19937_64 rng(7); long long bad = 0, ok = 0;
      for (long long it = 0; it < locSelf; it++) {
        int d = 1 + (int)(it % 6); u128 U = 0; int W = 0, got = 0;
        for (int att = 0; att < 100000 && got < d; att++) {
          u128 X;
          if (rng() % 2 && !pool.empty()) X = pool[rng() % pool.size()].second;
          else { u128 F = S[rng() % S.size()], y = F; int drop = (int)(rng() % M); for (int q = 0; q < drop; q++) y &= y - 1; X = F & ~bit(lowest(y)); }   // drop one point
          if (!X || popc(X) != M - 1 || (X & U)) continue;
          U |= X; W += wOf(X); got++;
        }
        if (got < d) continue;
        int extra = (int)(rng() % 40); for (int q = 0; q < extra; q++) U |= bit(1 + (int)(rng() % n));
        int F = floorF(U, d); if (F > W) { bad++; printf("loc self-test FAIL: d %d floor %d > weight %d\n", d, F, W); } else ok++;
      }
      printf("loc self-test: %lld ok, %lld bad\n", ok, bad); return bad ? 1 : 0;
    }
  }
  vector<int> cur; genProfiles(slack, M, cur);
  auto pkey = [](const vector<int>& parts) { string r = "p"; for (size_t i = 0; i < parts.size(); i++) r += (i ? "." : "") + to_string(parts[i]); return r; };
  if (sha256hex((const unsigned char*)"abc", 3) != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") reject("SHA-256 self-test failed");
  string exeHash;                                // sha256 of this checker binary: recorded in done files, printed by merges
  { FILE* ef = fopen("/proc/self/exe", "rb"); vector<unsigned char> eb; unsigned char tmpb[65536]; size_t r;
    if (ef) { while ((r = fread(tmpb, 1, sizeof tmpb, ef)) > 0) eb.insert(eb.end(), tmpb, tmpb + r); fclose(ef); exeHash = sha256hex(eb.data(), eb.size()); }
    else exeHash = "unknown"; }
  printf("checker binary sha256 %s\n", exeHash.c_str());
  auto chash = [](const Rd& c) { return sha256hex(c.p, c.e - c.p); };     // c = the whole chunk: header and body
  // SRDONE1 (older checker builds): FNV-1a 64 of the chunk body; accepted so that part runs of the older build merge
  auto fnv1 = [](const Rd& b) { u64 h = 1469598103934665603ULL; for (auto q = b.p; q < b.e; q++) h = (h ^ *q) * 1099511628211ULL;
                                char o[17]; snprintf(o, 17, "%016llx", (unsigned long long)h); return string(o, 16); };
  struct DoneRec { int ver; string hash; u64 len; long long nodes, leaves, clique; int sr = 0, sm = 0; };   // sm = 0: whole chunk
  struct DoneSet { vector<DoneRec> recs; bool used = false; };
  map<pair<string, u64>, DoneSet> doneRecs;      // (profile key, task id) -> records from --done-in
  for (auto& f : doneIn) {
    FILE* fp = fopen(f.c_str(), "r"); if (!fp) reject("cannot open done file " + f);
    char line[512]; int ln = 0, ver = 0;
    while (fgets(line, sizeof line, fp)) {
      ln++;
      if (ln == 1) {
        int a, b, c, d;
        if (sscanf(line, "# SRDONE%d n=%d k=%d refl=%d M=%d", &ver, &a, &b, &c, &d) != 5 || (ver != 1 && ver != 2) || a != n || b != k || c != refl || d != M)
          reject("done file " + f + ": header missing or for another instance");
        { const char* cp = strstr(line, " cap="); int fc = cp ? atoi(cp + 5) : 0;   // no cap recorded = written without the floor
          if (fc != locCap) reject("done file " + f + ": light-pool cap differs from the traces"); }
        const char* ex = strstr(line, " exe=");
        printf("done file %s: SRDONE%d%s%.*s\n", f.c_str(), ver, ex ? ", written by checker binary sha256 " : " (no binary hash recorded)", ex ? 64 : 0, ex ? ex + 5 : "");
        continue;
      }
      if (line[0] == '#') continue;
      char key[64], hx[80]; unsigned long long id, len; long long nd, lv, cl; int pos = 0, sr = 0, sm = 0, p2 = 0;
      if (sscanf(line, "%63s %llu %79s %llu %lld %lld %lld%n", key, &id, hx, &len, &nd, &lv, &cl, &pos) != 7 || strlen(hx) != (ver == 2 ? 64u : 16u) || strspn(hx, "0123456789abcdef") != strlen(hx))
        reject("done file " + f + ": bad line " + to_string(ln));
      if (sscanf(line + pos, " sub=%d/%d%n", &sr, &sm, &p2) == 2) {   // record for leaf sub-range r of m of this chunk
        if (ver != 2 || sm < 2 || sr < 0 || sr >= sm) reject("done file " + f + ": bad sub-range on line " + to_string(ln));
        pos += p2;
      } else sr = sm = 0;
      for (const char* q = line + pos; *q; q++) if (*q != ' ' && *q != '\n') reject("done file " + f + ": bad line " + to_string(ln));
      DoneRec R{ver, string(hx), len, nd, lv, cl, sr, sm};
      string tk = string(key) + ":" + to_string(id);
      auto& D = doneRecs[{key, id}];
      for (auto& Q : D.recs) {
        if (Q.ver != R.ver || Q.hash != R.hash || Q.len != R.len) reject("done files disagree on task " + tk);
        if ((Q.sm == 0) != (R.sm == 0)) reject("done files overlap on task " + tk + ": whole-chunk record and sub-range records");
        if (R.sm && Q.sm != R.sm) reject("done files overlap on task " + tk + ": sub-ranges of different m");
        if (R.sm && Q.sr == R.sr) reject("done files overlap on task " + tk + ": sub-range " + to_string(R.sr) + "/" + to_string(R.sm) + " twice");
        if (R.sm && (Q.nodes != R.nodes || Q.leaves != R.leaves || Q.clique != R.clique)) reject("sub-range records of task " + tk + " disagree on counts");
      }
      if (R.sm || D.recs.empty()) D.recs.push_back(R);   // identical whole-chunk records from two files: kept once
    }
    fclose(fp);
  }
  vector<int> all(S.size()); for (size_t i = 0; i < S.size(); i++) all[i] = i;
  long long tasksChecked = 0;
  struct Job { Prof* P; vector<int> parts; u64 id; Rd body, chunk; long long nodes = 0, leaves = 0, clique = 0; };
  long long doneTasks = 0, doneNodes = 0, doneLeaves = 0, doneClique = 0;
  vector<Job> jobs;
  for (int pass = 0; pass < 2; pass++)          // pass 0: root chunks, pass 1: task chunks
    for (auto& s : data) {
      Rd rd{(const unsigned char*)s.data() + 12, (const unsigned char*)s.data() + s.size()};
      while (rd.p < rd.e) {
        const unsigned char* c0 = rd.p;              // chunk start (for the done-record hash)
        int type = rd.u8(), d = rd.u8(); vector<int> parts(d); for (auto& x : parts) x = rd.u8();
        u64 id = rd.var(); u128 s1 = rd.mask(); u64 len = rd.var();
        if (len > (u64)(rd.e - rd.p)) reject("truncated chunk");
        Rd body{rd.p, rd.p + len}; rd.p += len; Rd chunk{c0, rd.p};
        Prof* P = nullptr; for (auto& q : profs) if (q.parts == parts) P = &q;
        if (!P) reject("chunk for an unknown profile");
        NF0 = k - d; sumT = 0; nShort = 0; memset(need, 0, sizeof need);
        for (int p : parts) { int t = M - p; sumT += t; if (t > 0) { need[t]++; nShort++; } }
        locOn = locCap > 0 && nShort > 0 && need[M - 1] == nShort; locD = nShort;
        if ((type == 'R') != (pass == 0)) continue;
        if (type == 'R') {
          vector<int> kids;
          node(body, all, 0, NF0, &kids);
          if (id != kids.size() && !(id == 0 && kids.empty())) reject("root: task count differs from the checker's");
          if (P->rootSeen && kids != P->kids) reject("root chunks disagree");
          P->rootSeen = true; P->kids = kids; P->done.assign(kids.size(), 0); P->seen.assign(kids.size(), 0);
        } else if (type == 'T') {
          if (!P->rootSeen) reject("task chunk without a root chunk for its profile");
          if (id >= P->kids.size() || S[P->kids[id]] != s1) reject("task id / first set mismatch");
          if (P->seen[id]++) reject("duplicate task chunk " + pkey(parts) + ":" + to_string(id));
          string tk = pkey(parts) + ":" + to_string(id);
          auto it = doneRecs.find({pkey(parts), id});
          if (it != doneRecs.end()) {                 // checked by earlier runs: bind to these bytes
            const DoneRec& R0 = it->second.recs[0];
            bool match = R0.ver == 2 ? R0.hash == chash(chunk) && R0.len == (u64)(chunk.e - chunk.p)
                                     : R0.hash == fnv1(body) && R0.len == (u64)(body.e - body.p);
            if (!match) reject("done record does not match the task chunk " + tk);
            if (R0.sm && (int)it->second.recs.size() != R0.sm)  // sub-ranges: r = 0..m-1 each exactly once (repeats rejected on reading)
              reject("sub-range records of task " + tk + " do not cover it: " + to_string(it->second.recs.size()) + " of " + to_string(R0.sm));
            it->second.used = true; P->done[id] = 1; doneTasks++; doneNodes += R0.nodes; doneLeaves += R0.leaves; doneClique += R0.clique;
            continue;
          }
          if (!taskSel.empty()) { if (tk != taskSel) continue; }
          else if (splitMode && ((id + (u64)(P - &profs[0])) % (u64)nparts != (u64)part || excluded.count(tk))) continue;
          jobs.push_back({P, parts, id, body, chunk});      // checked below, possibly in parallel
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
      locOn = locCap > 0 && nShort > 0 && need[M - 1] == nShort; locD = nShort;
      int x = P->kids[J.id]; vector<int> sub; long long n0 = nodesChecked, l0 = leafCount, c0 = cliqueLeaves;
      auto t0 = chrono::steady_clock::now();
      if (verbose) { lock_guard<mutex> g(outMu); printf("start task %s:%llu\n", pkey(J.parts).c_str(), (unsigned long long)J.id); }
      for (size_t i = x + 1; i < S.size(); i++) if (!(S[i] & S[x])) sub.push_back(i);
      Rd body = J.body;
      leafBase = l0; tSubR = subR; tSubM = subM;        // subM = 0 (default): every leaf is decided
      node(body, sub, S[x], NF0 - 1, nullptr);
      tSubM = 0;
      if (body.p != body.e) reject("trailing bytes in a chunk");
      locLeafCuts += locCutsT; locCutsT = 0;
      J.nodes = nodesChecked - n0; J.leaves = leafCount - l0; J.clique = cliqueLeaves - c0;
      if (verbose) { lock_guard<mutex> g(outMu); printf("task %d:%llu nodes %lld leaves %lld time %.3f\n", (int)(P - &profs[0]), (unsigned long long)J.id,
                              nodesChecked - n0, leafCount - l0, chrono::duration<double>(chrono::steady_clock::now() - t0).count()); }
    }
    totNodes += nodesChecked; totLeaves += leafCount; totClique += cliqueLeaves;
  };
  vector<thread> ths; for (int t = 0; t < nthreads; t++) ths.emplace_back(worker);
  for (auto& t : ths) t.join();
  for (auto& J : jobs) J.P->done[J.id] = 1;            // reached only if every job verified
  if (!taskSel.empty() && jobs.size() != 1) reject("--task " + taskSel + ": no such task chunk in the trace");
  for (auto& kv : doneRecs) if (!kv.second.used) reject("done record for a task chunk not in the trace: " + kv.first.first + ":" + to_string(kv.first.second));
  if (splitMode) {
    string tmp = doneOut + ".tmp"; FILE* fp = fopen(tmp.c_str(), "w"); if (!fp) reject("cannot write " + tmp);
    fprintf(fp, "# SRDONE2 n=%d k=%d refl=%d M=%d part=%d/%d exe=%s cap=%d\n", n, k, refl, M, part, nparts, exeHash.c_str(), locCap);
    long long sn = 0, sl = 0;
    for (auto& J : jobs) {
      fprintf(fp, "%s %llu %s %llu %lld %lld %lld", pkey(J.parts).c_str(), (unsigned long long)J.id, chash(J.chunk).c_str(),
              (unsigned long long)(J.chunk.e - J.chunk.p), J.nodes, J.leaves, J.clique);
      if (subM) fprintf(fp, " sub=%d/%d", subR, subM);
      fprintf(fp, "\n");
      sn += J.nodes; sl += J.leaves;
    }
    if (fclose(fp) != 0 || rename(tmp.c_str(), doneOut.c_str()) != 0) reject("cannot write " + doneOut);
    if (subM) printf("SUB-RANGE: task %s, leaves = %d mod %d decided\n", taskSel.c_str(), subR, subM);
    printf("PART VERIFIED: part %d/%d, %zu task chunks, %lld trace nodes, %lld leaves re-decided; done file %s\n", part, nparts, jobs.size(), sn, sl, doneOut.c_str());
    return 0;
  }
  printf("re-decided by this run: %zu task chunks; taken from done files: %lld\n", jobs.size(), doneTasks);
  tasksChecked = jobs.size() + doneTasks; nodesChecked = totNodes + doneNodes; leafCount = totLeaves + doneLeaves; cliqueLeaves = totClique + doneClique;
  if (ctrlMode) {
    printf("CONTROL: the target leaf was reached %lld times and never found feasible\nVERDICT: INVALID (control mode never accepts)\n", (long long)ctrlHits);
    return 1;
  }
  bool complete = true;
  for (auto& P : profs) {
    long long nd = count(P.done.begin(), P.done.end(), 1);
    printf("profile (");
    for (size_t i = 0; i < P.parts.size(); i++) printf("%s%d", i ? "," : "", P.parts[i]);
    printf("): root %s, tasks %lld/%zu\n", P.rootSeen ? "ok" : "MISSING", nd, P.kids.size());
    if (!P.rootSeen || nd != (long long)P.kids.size()) complete = false;
  }
  if (locCap > 0) printf("light pool: %lld generated leaves rejected by the weight floor (this run; done files not counted)\n", (long long)locLeafCuts);
  printf("checked: %lld task chunks, %lld trace nodes, %lld leaves re-decided (%lld in clique records)\n", tasksChecked, nodesChecked, leafCount, cliqueLeaves);
  if (locXc) printf("loc cross-check: %lld clique records, budgeted and filtered enumerations agree\n", (long long)xcRecords);
  if (!complete) { printf("coverage incomplete: the trace verifies, but does not prove the claim\nVERDICT: INCOMPLETE\n"); return 1; }
  if (locXc) { printf("CROSS-CHECK MODE: no verdict\n"); return 1; }
  printf("VERDICT: VALID -- [%d] has no partition into %d Sidon sets\n", n, k);
  return 0;
}
