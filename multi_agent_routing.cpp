#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <numeric>
#include <vector>
using namespace std;

namespace FI {
static constexpr size_t BS = 1 << 20;
static char buf[BS];
static size_t idx = 0, len = 0;
static inline char nc() {
  if (idx >= len) { len = fread(buf, 1, BS, stdin); idx = 0; if (!len) return 0; }
  return buf[idx++];
}
static inline int64_t ri() {
  char c = nc(); while (c && c <= ' ') c = nc();
  int64_t x = 0; while (c >= '0' && c <= '9') { x = x * 10 + (c - '0'); c = nc(); }
  return x;
}
static inline int32_t rf() {
  char c = nc(); while (c && c <= ' ') c = nc();
  int32_t x = 0; while (c >= '0' && c <= '9') { x = x * 10 + (c - '0'); c = nc(); }
  x *= 1000;
  if (c == '.') {
    int m = 100; c = nc();
    while (c >= '0' && c <= '9') { x += (c - '0') * m; m /= 10; c = nc(); }
  }
  return x;
}
}

struct RNG {
  uint64_t s;
  explicit RNG(uint64_t seed = 0x9e3779b97f4a7c15ULL) : s(seed ? seed : 1ULL) {}
  inline uint64_t u64() {
    uint64_t x = s; x ^= x >> 12; x ^= x << 25; x ^= x >> 27; s = x;
    return x * 0x2545f4914f6cdd1dULL;
  }
  inline int ni(int b) { return (int)(((unsigned __int128)u64() * (uint64_t)b) >> 64); }
  inline int nr(int lo, int hi) { return lo + ni(hi - lo + 1); }
  inline double nd() { return (u64() >> 11) * (1.0 / 9007199254740992.0); }
};

static constexpr int EXP_N = 4096;
static double expLUT[EXP_N + 1];
static void initExpLUT() { for (int i = 0; i <= EXP_N; ++i) expLUT[i] = exp(-16.0 * i / EXP_N); }
static inline double fastExp(double x) {
  if (x >= 0.0) return 1.0;
  if (x <= -16.0) return 0.0;
  return expLUT[(int)(x * (-(double)EXP_N / 16.0))];
}

static constexpr int MAXN = 500, TOPK = 32;
static constexpr double TIME_LIMIT = 4.82;

static int N, M, Klist = 0;
static int64_t L0, B, Qsum = 0, baseCost = 0;
static double invB;
static int32_t Qval[MAXN], outTok[MAXN], pin[MAXN], pout[MAXN];
static uint32_t SR[MAXN][MAXN];
static inline int32_t getS(int u, int v) { return (int32_t)(SR[u][v] >> 10); }
static inline int32_t getR(int u, int v) { return (int32_t)(SR[u][v] & 1023u); }
static inline void addEdgeDelta(int u, int v, int sign, int64_t& dG, int64_t& dE) {
  uint32_t sr = SR[u][v];
  dG += sign * (int64_t)(sr >> 10);
  dE += sign * (int64_t)(sr & 1023u);
}
static inline void swapEdgeDelta(int u1, int v1, int u2, int v2, int64_t& dG, int64_t& dE) {
  uint32_t a = SR[u1][v1], b = SR[u2][v2];
  dG += (int64_t)(a >> 10) - (int64_t)(b >> 10);
  dE += (int64_t)(a & 1023u) - (int64_t)(b & 1023u);
}

static int Lorig[MAXN], Rorig[MAXN], Llim[MAXN], Rlim[MAXN];
static int maxTightL = 0, minTightR = 0;
static bool isUncon = false;
static vector<int> adj[MAXN], radj[MAXN];
static bitset<MAXN> reach[MAXN], rreach[MAXN];
static int topoOrder[MAXN], indegOrig[MAXN];
static int16_t topSucc[MAXN][TOPK], topPred[MAXN][TOPK];
static float edgeW[MAXN][MAXN];
static double avgEdgeW = 0.0, avgTopW = 0.0;

static int bestPerm[MAXN];
static int64_t bestG = 0, bestE = 0, bestCost = 0;
static double bestObj = -1e100;
static bool hasBest = false;
static chrono::steady_clock::time_point tStart;

static inline double el() {
  return chrono::duration<double>(chrono::steady_clock::now() - tStart).count();
}
static inline double evalObj(int64_t G, int64_t E, int64_t cost) {
  int64_t qg = Qsum + G;
  return (qg > 0 ? log((double)qg) : -30.0) - (double)cost * invB - (double)E * 2e-6;
}
static void computeStats(const int* perm, int64_t& G, int64_t& E, int64_t& cost) {
  G = E = 0; int64_t pref = 0, pc = 0;
  for (int i = 0; i < N; ++i) {
    int u = perm[i]; pc += pref * (int64_t)pin[u]; pref += outTok[u];
    if (i > 0) addEdgeDelta(perm[i - 1], u, 1, G, E);
  }
  cost = baseCost + pc;
}
static bool isValid(const int* perm, int64_t& G, int64_t& E, int64_t& cost) {
  static int seen[MAXN], pOf[MAXN]; memset(seen, 0, sizeof(int) * N);
  for (int i = 0; i < N; ++i) {
    int u = perm[i];
    if (u < 0 || u >= N || seen[u]) return false;
    seen[u] = 1; pOf[u] = i;
    if (i < Lorig[u] || i > Rorig[u]) return false;
  }
  for (int u = 0; u < N; ++u) for (int v : adj[u]) if (pOf[u] >= pOf[v]) return false;
  computeStats(perm, G, E, cost);
  return cost <= B;
}
static inline void updBestObj(const int* perm, int64_t G, int64_t E, int64_t cost, double obj) {
  if (cost <= B && (!hasBest || obj > bestObj)) {
    hasBest = true; bestObj = obj; bestG = G; bestE = E; bestCost = cost;
    memcpy(bestPerm, perm, sizeof(int) * N);
  }
}
static inline void updBest(const int* perm, int64_t G, int64_t E, int64_t cost) {
  if (cost <= B) updBestObj(perm, G, E, cost, evalObj(G, E, cost));
}

static void preprocess() {
  for (int i = 0; i < N; ++i) { Llim[i] = Lorig[i]; Rlim[i] = Rorig[i]; }
  int indeg[MAXN], q[MAXN], qh = 0, qt = 0, tp = 0;
  memcpy(indeg, indegOrig, sizeof(int) * N);
  for (int i = 0; i < N; ++i) if (!indeg[i]) q[qt++] = i;
  while (qh < qt) {
    int u = q[qh++]; topoOrder[tp++] = u;
    for (int v : adj[u]) if (!--indeg[v]) q[qt++] = v;
  }
  for (int i = N - 1; i >= 0; --i) {
    int u = topoOrder[i]; reach[u].reset();
    for (int v : adj[u]) { reach[u].set(v); reach[u] |= reach[v]; }
  }
  for (int i = 0; i < N; ++i) {
    int u = topoOrder[i]; rreach[u].reset();
    for (int p : radj[u]) { rreach[u].set(p); rreach[u] |= rreach[p]; }
  }
  int cnt[MAXN]; bool ch = true;
  for (int it = 1; ch && it <= 15; ++it) {
    ch = false;
    for (int i = 0; i < N; ++i) {
      int u = topoOrder[i];
      for (int v : adj[u]) if (Llim[v] < Llim[u] + 1) { Llim[v] = Llim[u] + 1; ch = true; }
    }
    for (int i = N - 1; i >= 0; --i) {
      int u = topoOrder[i];
      for (int v : adj[u]) if (Rlim[u] > Rlim[v] - 1) { Rlim[u] = Rlim[v] - 1; ch = true; }
    }
    if (M > 0 && it <= 6) {
      bool mc = false;
      for (int u = 0; u < N; ++u) {
        if (adj[u].empty()) continue;
        int mx = -1;
        for (int v = 0; v < N; ++v) if (reach[u].test(v) && Rlim[v] > mx) mx = Rlim[v];
        if (mx < 0) continue;
        memset(cnt, 0, sizeof(int) * (mx + 1));
        for (int v = 0; v < N; ++v) if (reach[u].test(v)) cnt[Rlim[v]]++;
        int cum = 0, bR = Rlim[u];
        for (int d = 0; d <= mx; ++d) { cum += cnt[d]; if (cum > 0 && d - cum < bR) bR = d - cum; }
        if (bR < Rlim[u] && bR >= Llim[u]) { Rlim[u] = bR; ch = mc = true; }
      }
      for (int u = 0; u < N; ++u) {
        if (radj[u].empty()) continue;
        int mn = N;
        for (int v = 0; v < N; ++v) if (rreach[u].test(v) && Llim[v] < mn) mn = Llim[v];
        if (mn >= N) continue;
        for (int s = mn; s < N; ++s) cnt[s] = 0;
        for (int v = 0; v < N; ++v) if (rreach[u].test(v)) cnt[Llim[v]]++;
        int cum = 0, bL = Llim[u];
        for (int s = N - 1; s >= mn; --s) { cum += cnt[s]; if (cum > 0 && s + cum > bL) bL = s + cum; }
        if (bL > Llim[u] && bL <= Rlim[u]) { Llim[u] = bL; ch = mc = true; }
      }
      if (!mc && it > 2) break;
    }
  }
  maxTightL = 0; minTightR = N - 1;
  for (int i = 0; i < N; ++i) {
    if (Llim[i] > maxTightL) maxTightL = Llim[i];
    if (Rlim[i] < minTightR) minTightR = Rlim[i];
  }
  isUncon = (M == 0 && maxTightL == 0 && minTightR == N - 1);
}

static void buildTopK(double estQG) {
  Klist = min(TOPK, max(0, N - 1));
  double invQG = 1.0 / max(1.0, estQG);
  double sumAll = 0.0; int cntAll = 0;
  for (int u = 0; u < N; ++u)
    for (int v = 0; v < N; ++v) {
      float w = (float)((double)getS(u, v) * invQG - (double)getR(u, v) * 2e-6);
      edgeW[u][v] = w;
      if (u != v) { sumAll += w; ++cntAll; }
    }
  avgEdgeW = cntAll ? sumAll / cntAll : 0.0;
  int ord[MAXN]; double sumTop = 0.0; int cntTop = 0;
  for (int u = 0; u < N; ++u) {
    int m = 0;
    for (int v = 0; v < N; ++v) {
      if (v == u || (!isUncon && (reach[v].test(u) || Llim[u] + 1 > Rlim[v] || Llim[v] - 1 > Rlim[u]))) continue;
      ord[m++] = v;
    }
    int tk = min(Klist, m);
    partial_sort(ord, ord + tk, ord + m, [&](int a, int b) { return edgeW[u][a] > edgeW[u][b]; });
    for (int i = 0; i < tk; ++i) topSucc[u][i] = (int16_t)ord[i];
    for (int i = tk; i < Klist; ++i) topSucc[u][i] = -1;
    if (tk > 0) { sumTop += edgeW[u][ord[0]]; ++cntTop; }
    m = 0;
    for (int v = 0; v < N; ++v) {
      if (v == u || (!isUncon && (reach[u].test(v) || Llim[v] + 1 > Rlim[u] || Llim[u] - 1 > Rlim[v]))) continue;
      ord[m++] = v;
    }
    tk = min(Klist, m);
    partial_sort(ord, ord + tk, ord + m, [&](int a, int b) { return edgeW[a][u] > edgeW[b][u]; });
    for (int i = 0; i < tk; ++i) topPred[u][i] = (int16_t)ord[i];
    for (int i = tk; i < Klist; ++i) topPred[u][i] = -1;
  }
  avgTopW = cntTop ? sumTop / cntTop : avgEdgeW;
}

static bool buildGreedy(int* perm, int mode, RNG& rng, double noise = 0.0) {
  int indeg[MAXN]; memcpy(indeg, indegOrig, sizeof(int) * N);
  vector<int> rl; rl.reserve(N);
  for (int i = 0; i < N; ++i) if (!indeg[i]) rl.push_back(i);
  double estQG = max(1.0, (double)Qsum + 50000.0 * (N - 1)), invQG = 1.0 / estQG;
  double sumO = 0, sumP = 0, ratio[MAXN], maxR = 1.0;
  for (int i = 0; i < N; ++i) {
    sumO += outTok[i]; sumP += pin[i];
    ratio[i] = (double)outTok[i] / (double)pin[i];
    if (ratio[i] > maxR) maxR = ratio[i];
  }
  double cNorm = max(1e-12, (sumO * sumP * 0.5) * invB / max(1, N));
  for (int k = 0; k < N; ++k) {
    int mnD = N + 1, ec = 0, ug = 0, ugU = -1;
    for (int u : rl) if (Llim[u] <= k) {
      if (Rlim[u] < k) return false;
      ++ec; if (Rlim[u] < mnD) mnD = Rlim[u];
      if (Rlim[u] == k) { ++ug; ugU = u; }
    }
    if (!ec || ug > 1) return false;
    int bU = -1;
    if (ug == 1) bU = ugU;
    else if (mode == 0 || mode == 5) {
      double bSc = -1e100;
      for (int u : rl) if (Llim[u] <= k) {
        double sc = -(double)Rlim[u] * 100.0 + (mode == 0 ? -ratio[u] / maxR : (rng.nd() - 0.5) * noise * 100.0 - 0.2 * ratio[u] / maxR);
        if (sc > bSc) { bSc = sc; bU = u; }
      }
    } else {
      int prev = k > 0 ? perm[k - 1] : -1;
      double bSc = -1e100;
      for (int u : rl) {
        if (Llim[u] > k || (mnD - k <= 2 && Rlim[u] > mnD)) continue;
        double sl = (double)(Rlim[u] - k);
        double gt = prev >= 0 ? (double)getS(prev, u) * invQG : 0.0;
        double rt = prev >= 0 ? (double)getR(prev, u) * 2e-6 : 0.0;
        double sp = ratio[u] / maxR;
        double sc = (mode == 1) ? (-sp * 10.0 - 0.5 / (sl + 1.0) + 0.001 * gt - 0.005 * sl)
                  : (mode == 2) ? (gt - rt - sp * max(0.001, cNorm * 0.5))
                  : (mode == 3) ? (gt * 3.0 - rt * 0.5 - sp * 0.0005)
                                : (-rt * 5.0 + gt * 0.5 - sp * 0.0005);
        if (noise > 0.0) sc += (rng.nd() - 0.5) * noise;
        if (sc > bSc) { bSc = sc; bU = u; }
      }
    }
    if (bU < 0) return false;
    perm[k] = bU;
    for (size_t i = 0; i < rl.size(); ++i) if (rl[i] == bU) { rl[i] = rl.back(); rl.pop_back(); break; }
    for (int v : adj[bU]) if (!--indeg[v]) rl.push_back(v);
  }
  return true;
}

struct State {
  int perm[MAXN], pos[MAXN];
  int32_t outP[MAXN], pinP[MAXN];
  int64_t pO[MAXN + 1], pP[MAXN + 1], G = 0, E = 0, cost = 0;
  float curEW[MAXN];

  void init(const int* p) {
    for (int i = 0; i < N; ++i) { int u = p[i]; perm[i] = u; pos[u] = i; outP[i] = outTok[u]; pinP[i] = pin[u]; }
    rebuildAll();
  }
  void rebuildCurEW() { for (int i = 0; i + 1 < N; ++i) curEW[i] = edgeW[perm[i]][perm[i + 1]]; }
  void rebuildAll() {
    pO[0] = pP[0] = G = E = 0; int64_t pc = 0;
    for (int i = 0; i < N; ++i) {
      pc += pO[i] * (int64_t)pinP[i];
      pO[i + 1] = pO[i] + outP[i]; pP[i + 1] = pP[i] + pinP[i];
      if (i > 0) { addEdgeDelta(perm[i - 1], perm[i], 1, G, E); curEW[i - 1] = edgeW[perm[i - 1]][perm[i]]; }
    }
    cost = baseCost + pc;
  }
  inline void updPrefAndEW(int lo, int hi) {
    for (int i = lo; i <= hi; ++i) { pO[i + 1] = pO[i] + outP[i]; pP[i + 1] = pP[i] + pinP[i]; }
    int el = max(0, lo - 1), er = min(N - 2, hi);
    for (int i = el; i <= er; ++i) curEW[i] = edgeW[perm[i]][perm[i + 1]];
  }
  inline void updSwapEW(int a, int b) {
    if (a > 0) curEW[a - 1] = edgeW[perm[a - 1]][perm[a]];
    if (a + 1 < N) curEW[a] = edgeW[perm[a]][perm[a + 1]];
    if (b > 0) curEW[b - 1] = edgeW[perm[b - 1]][perm[b]];
    if (b + 1 < N) curEW[b] = edgeW[perm[b]][perm[b + 1]];
  }
  inline int64_t sO(int l, int r) const { return l <= r ? pO[r + 1] - pO[l] : 0; }
  inline int64_t sP(int l, int r) const { return l <= r ? pP[r + 1] - pP[l] : 0; }

  inline void relocRange(int a, int& lo, int& hi) const {
    if (isUncon) { lo = 0; hi = N - 1; return; }
    int u = perm[a]; lo = Llim[u]; hi = Rlim[u];
    for (int p : radj[u]) if (pos[p] + 1 > lo) lo = pos[p] + 1;
    for (int s : adj[u]) if (pos[s] - 1 < hi) hi = pos[s] - 1;
    if (lo > a) lo = a; if (hi < a) hi = a;
    int scanR = min(hi, maxTightL);
    for (int k = a + 1; k <= scanR; ++k) if (Llim[perm[k]] >= k) { hi = k - 1; break; }
    int scanL = max(lo, minTightR);
    for (int k = a - 1; k >= scanL; --k) if (Rlim[perm[k]] <= k) { lo = k + 1; break; }
  }
  inline bool canReloc(int a, int b) const {
    if (a == b) return false;
    if (isUncon) return true;
    int u = perm[a]; if (b < Llim[u] || b > Rlim[u]) return false;
    if (a < b) {
      for (int s : adj[u]) if (pos[s] <= b) return false;
      int sr = min(b, maxTightL);
      for (int k = a + 1; k <= sr; ++k) if (Llim[perm[k]] >= k) return false;
    } else {
      for (int p : radj[u]) if (pos[p] >= b) return false;
      int sl = max(b, minTightR);
      for (int k = sl; k < a; ++k) if (Rlim[perm[k]] <= k) return false;
    }
    return true;
  }
  inline void dReloc(int a, int b, int64_t& dG, int64_t& dE, int64_t& dC) const {
    int u = perm[a]; dG = dE = 0; int64_t oa = outP[a], pa = pinP[a];
    if (a < b) {
      dC = pa * sO(a + 1, b) - oa * sP(a + 1, b);
      if (b == a + 1) {
        int v = perm[b];
        if (a > 0) swapEdgeDelta(perm[a - 1], v, perm[a - 1], u, dG, dE);
        swapEdgeDelta(v, u, u, v, dG, dE);
        if (b + 1 < N) swapEdgeDelta(u, perm[b + 1], v, perm[b + 1], dG, dE);
      } else {
        int ar = perm[a + 1], bl = perm[b];
        if (a > 0) swapEdgeDelta(perm[a - 1], ar, perm[a - 1], u, dG, dE);
        swapEdgeDelta(bl, u, u, ar, dG, dE);
        if (b + 1 < N) swapEdgeDelta(u, perm[b + 1], bl, perm[b + 1], dG, dE);
      }
    } else {
      dC = oa * sP(b, a - 1) - pa * sO(b, a - 1);
      if (a == b + 1) {
        int v = perm[b];
        if (b > 0) swapEdgeDelta(perm[b - 1], u, perm[b - 1], v, dG, dE);
        swapEdgeDelta(u, v, v, u, dG, dE);
        if (a + 1 < N) swapEdgeDelta(v, perm[a + 1], u, perm[a + 1], dG, dE);
      } else {
        int br = perm[b], al = perm[a - 1];
        if (b > 0) swapEdgeDelta(perm[b - 1], u, perm[b - 1], br, dG, dE);
        swapEdgeDelta(u, br, al, u, dG, dE);
        if (a + 1 < N) swapEdgeDelta(al, perm[a + 1], u, perm[a + 1], dG, dE);
      }
    }
  }
  inline void aReloc(int a, int b, int64_t dG, int64_t dE, int64_t dC) {
    int u = perm[a]; int32_t oa = outP[a], pa = pinP[a];
    if (a < b) {
      for (int k = a; k < b; ++k) { perm[k] = perm[k + 1]; pos[perm[k]] = k; outP[k] = outP[k + 1]; pinP[k] = pinP[k + 1]; curEW[k] = curEW[k + 1]; }
      perm[b] = u; pos[u] = b; outP[b] = oa; pinP[b] = pa;
      for (int i = a; i <= b; ++i) { pO[i + 1] = pO[i] + outP[i]; pP[i + 1] = pP[i] + pinP[i]; }
      if (a > 0) curEW[a - 1] = edgeW[perm[a - 1]][perm[a]];
      if (b > 0) curEW[b - 1] = edgeW[perm[b - 1]][perm[b]];
      if (b + 1 < N) curEW[b] = edgeW[perm[b]][perm[b + 1]];
    } else {
      for (int k = a; k > b; --k) { perm[k] = perm[k - 1]; pos[perm[k]] = k; outP[k] = outP[k - 1]; pinP[k] = pinP[k - 1]; if (k < N - 1) curEW[k] = curEW[k - 1]; }
      perm[b] = u; pos[u] = b; outP[b] = oa; pinP[b] = pa;
      for (int i = b; i <= a; ++i) { pO[i + 1] = pO[i] + outP[i]; pP[i + 1] = pP[i] + pinP[i]; }
      if (b > 0) curEW[b - 1] = edgeW[perm[b - 1]][perm[b]];
      if (b + 1 < N) curEW[b] = edgeW[perm[b]][perm[b + 1]];
      if (a + 1 < N) curEW[a] = edgeW[perm[a]][perm[a + 1]];
    }
    G += dG; E += dE; cost += dC;
  }

  inline bool canSwap(int a, int b) const {
    if (a == b) return false;
    if (isUncon) return true;
    if (a > b) swap(a, b);
    int u = perm[a], v = perm[b];
    if (b < Llim[u] || b > Rlim[u] || a < Llim[v] || a > Rlim[v]) return false;
    for (int s : adj[u]) if (pos[s] <= b) return false;
    for (int p : radj[v]) if (pos[p] >= a) return false;
    return true;
  }
  inline void dSwap(int a, int b, int64_t& dG, int64_t& dE, int64_t& dC) const {
    if (a > b) swap(a, b);
    int u = perm[a], v = perm[b];
    int64_t oa = outP[a], pa = pinP[a], ob = outP[b], pb = pinP[b];
    dC = ob * pa - oa * pb;
    if (b > a + 1) dC += (ob - oa) * sP(a + 1, b - 1) + (pa - pb) * sO(a + 1, b - 1);
    dG = dE = 0;
    if (b == a + 1) {
      if (a > 0) swapEdgeDelta(perm[a - 1], v, perm[a - 1], u, dG, dE);
      swapEdgeDelta(v, u, u, v, dG, dE);
      if (b + 1 < N) swapEdgeDelta(u, perm[b + 1], v, perm[b + 1], dG, dE);
    } else {
      if (a > 0) swapEdgeDelta(perm[a - 1], v, perm[a - 1], u, dG, dE);
      swapEdgeDelta(v, perm[a + 1], u, perm[a + 1], dG, dE);
      swapEdgeDelta(perm[b - 1], u, perm[b - 1], v, dG, dE);
      if (b + 1 < N) swapEdgeDelta(u, perm[b + 1], v, perm[b + 1], dG, dE);
    }
  }
  inline void aSwap(int a, int b, int64_t dG, int64_t dE, int64_t dC) {
    if (a > b) swap(a, b);
    int u = perm[a], v = perm[b];
    perm[a] = v; perm[b] = u; pos[v] = a; pos[u] = b;
    swap(outP[a], outP[b]); swap(pinP[a], pinP[b]);
    for (int i = a; i <= b; ++i) { pO[i + 1] = pO[i] + outP[i]; pP[i + 1] = pP[i] + pinP[i]; }
    updSwapEW(a, b); G += dG; E += dE; cost += dC;
  }

  inline bool canBlk(int l, int m, int r) const {
    if (isUncon) return true;
    int la = m - l, lb = r - m + 1;
    if (minTightR < N - 1) for (int k = l; k < m; ++k) if (k + lb > Rlim[perm[k]]) return false;
    if (maxTightL > 0) for (int k = m; k <= r; ++k) if (k - la < Llim[perm[k]]) return false;
    if (M > 0) for (int k = l; k < m; ++k) for (int s : adj[perm[k]]) { int ps = pos[s]; if (ps >= m && ps <= r) return false; }
    return true;
  }
  inline void dBlk(int l, int m, int r, int64_t& dG, int64_t& dE, int64_t& dC) const {
    dC = sP(l, m - 1) * sO(m, r) - sO(l, m - 1) * sP(m, r);
    int fA = perm[l], lA = perm[m - 1], fB = perm[m], lB = perm[r];
    dG = dE = 0;
    swapEdgeDelta(lB, fA, lA, fB, dG, dE);
    if (l > 0) swapEdgeDelta(perm[l - 1], fB, perm[l - 1], fA, dG, dE);
    if (r + 1 < N) swapEdgeDelta(lA, perm[r + 1], lB, perm[r + 1], dG, dE);
  }
  inline void aBlk(int l, int m, int r, int64_t dG, int64_t dE, int64_t dC) {
    rotate(perm + l, perm + m, perm + r + 1);
    rotate(outP + l, outP + m, outP + r + 1);
    rotate(pinP + l, pinP + m, pinP + r + 1);
    for (int k = l; k <= r; ++k) pos[perm[k]] = k;
    updPrefAndEW(l, r); G += dG; E += dE; cost += dC;
  }

  // NON-ADJACENT BLOCK SWAP: swap A=[l1,r1] and B=[l2,r2] (r1+1 < l2) with M=[r1+1,l2-1] intact!
  inline bool canBlk2(int l1, int r1, int l2, int r2) const {
    if (isUncon) return true;
    int sA = r2 - r1, sB = l2 - l1, sM = (r2 - l2) - (r1 - l1);
    if (maxTightL > 0 || minTightR < N - 1) {
      for (int k = l1; k <= r1; ++k) { int nk = k + sA; if (nk < Llim[perm[k]] || nk > Rlim[perm[k]]) return false; }
      for (int k = r1 + 1; k < l2; ++k) { int nk = k + sM; if (nk < Llim[perm[k]] || nk > Rlim[perm[k]]) return false; }
      for (int k = l2; k <= r2; ++k) { int nk = k - sB; if (nk < Llim[perm[k]] || nk > Rlim[perm[k]]) return false; }
    }
    if (M > 0) {
      for (int k = l1; k <= r1; ++k)
        for (int s : adj[perm[k]]) { int ps = pos[s]; if (ps > r1 && ps <= r2) return false; }
      for (int k = r1 + 1; k < l2; ++k)
        for (int s : adj[perm[k]]) { int ps = pos[s]; if (ps >= l2 && ps <= r2) return false; }
    }
    return true;
  }
  inline void dBlk2(int l1, int r1, int l2, int r2, int64_t& dG, int64_t& dE, int64_t& dC) const {
    int64_t oA = sO(l1, r1), pA = sP(l1, r1), oM = sO(r1 + 1, l2 - 1), pM = sP(r1 + 1, l2 - 1), oB = sO(l2, r2), pB = sP(l2, r2);
    dC = (oB - oA) * pM + (pA - pB) * oM + (oB * pA - oA * pB);
    dG = dE = 0;
    int fA = perm[l1], lA = perm[r1], fM = perm[r1 + 1], lM = perm[l2 - 1], fB = perm[l2], lB = perm[r2];
    if (l1 > 0) swapEdgeDelta(perm[l1 - 1], fB, perm[l1 - 1], fA, dG, dE);
    swapEdgeDelta(lB, fM, lA, fM, dG, dE);
    swapEdgeDelta(lM, fA, lM, fB, dG, dE);
    if (r2 + 1 < N) swapEdgeDelta(lA, perm[r2 + 1], lB, perm[r2 + 1], dG, dE);
  }
  inline void aBlk2(int l1, int r1, int l2, int r2, int64_t dG, int64_t dE, int64_t dC) {
    static int tp[MAXN]; static int32_t to[MAXN], tpi[MAXN];
    int lenA = r1 - l1 + 1, lenM = l2 - r1 - 1, lenB = r2 - l2 + 1;
    memcpy(tp, perm + l2, sizeof(int) * lenB);
    memcpy(tp + lenB, perm + r1 + 1, sizeof(int) * lenM);
    memcpy(tp + lenB + lenM, perm + l1, sizeof(int) * lenA);
    memcpy(perm + l1, tp, sizeof(int) * (lenA + lenM + lenB));
    memcpy(to, outP + l2, sizeof(int32_t) * lenB);
    memcpy(to + lenB, outP + r1 + 1, sizeof(int32_t) * lenM);
    memcpy(to + lenB + lenM, outP + l1, sizeof(int32_t) * lenA);
    memcpy(outP + l1, to, sizeof(int32_t) * (lenA + lenM + lenB));
    memcpy(tpi, pinP + l2, sizeof(int32_t) * lenB);
    memcpy(tpi + lenB, pinP + r1 + 1, sizeof(int32_t) * lenM);
    memcpy(tpi + lenB + lenM, pinP + l1, sizeof(int32_t) * lenA);
    memcpy(pinP + l1, tpi, sizeof(int32_t) * (lenA + lenM + lenB));
    for (int k = l1; k <= r2; ++k) pos[perm[k]] = k;
    updPrefAndEW(l1, r2); G += dG; E += dE; cost += dC;
  }

  inline bool canRev(int l, int r) const {
    if (isUncon) return true;
    for (int k = l; k <= r; ++k) { int nk = l + r - k, u = perm[k]; if (nk < Llim[u] || nk > Rlim[u]) return false; }
    if (M > 0) for (int k = l; k <= r; ++k) for (int s : adj[perm[k]]) { int ps = pos[s]; if (ps >= l && ps <= r) return false; }
    return true;
  }
  inline void dRev(int l, int r, int64_t& dG, int64_t& dE, int64_t& dC) const {
    dG = dE = dC = 0;
    if (l > 0) swapEdgeDelta(perm[l - 1], perm[r], perm[l - 1], perm[l], dG, dE);
    if (r + 1 < N) swapEdgeDelta(perm[l], perm[r + 1], perm[r], perm[r + 1], dG, dE);
    for (int k = l; k < r; ++k) {
      int a = perm[k], b = perm[k + 1];
      swapEdgeDelta(b, a, a, b, dG, dE);
      dC += (int64_t)pinP[k] * sO(k + 1, r) - (int64_t)outP[k] * sP(k + 1, r);
    }
  }
  inline void aRev(int l, int r, int64_t dG, int64_t dE, int64_t dC) {
    reverse(perm + l, perm + r + 1); reverse(outP + l, outP + r + 1); reverse(pinP + l, pinP + r + 1);
    for (int k = l; k <= r; ++k) pos[perm[k]] = k;
    updPrefAndEW(l, r); G += dG; E += dE; cost += dC;
  }
};

// Ruin & Recreate (LNS): remove k nodes and re-insert each at its globally best valid position!
static bool lnsRuinRecreate(State& st, RNG& rng, int kRem) {
  if (N <= kRem + 1 || st.cost > B) return false;
  int oldP[MAXN]; memcpy(oldP, st.perm, sizeof(int) * N);
  int64_t oldG = st.G, oldE = st.E, oldC = st.cost;
  double oldObj = evalObj(oldG, oldE, oldC);

  // Pick kRem distinct nodes biased toward weak edges.
  uint8_t mark[MAXN] = {};
  int rem[16], nr = 0;
  for (int tries = 0; nr < kRem && tries < kRem * 10; ++tries) {
    int p;
    if (rng.ni(3) != 0) {
      int b = rng.ni(N - 1); float bw = st.curEW[b];
      int k1 = rng.ni(N - 1); if (st.curEW[k1] < bw) { bw = st.curEW[k1]; b = k1; }
      int k2 = rng.ni(N - 1); if (st.curEW[k2] < bw) { bw = st.curEW[k2]; b = k2; }
      p = b + rng.ni(2);
    } else p = rng.ni(N);
    int u = st.perm[p];
    if (!mark[u]) { mark[u] = 1; rem[nr++] = u; }
  }
  if (nr < 2) return false;
  // Build reduced array of length M0 = N - nr.
  int cur[MAXN], cpos[MAXN], M0 = 0;
  for (int i = 0; i < N; ++i) { int u = st.perm[i]; if (!mark[u]) { cpos[u] = M0; cur[M0++] = u; } }
  // Shuffle insertion order.
  for (int i = nr - 1; i > 0; --i) swap(rem[i], rem[rng.ni(i + 1)]);

  int64_t pO[MAXN + 1], pP[MAXN + 1];
  int64_t curG = 0, curE = 0, curPC = 0;
  pO[0] = pP[0] = 0;
  for (int i = 0; i < M0; ++i) {
    curPC += pO[i] * (int64_t)pin[cur[i]];
    pO[i + 1] = pO[i] + outTok[cur[i]]; pP[i + 1] = pP[i] + pin[cur[i]];
    if (i > 0) addEdgeDelta(cur[i - 1], cur[i], 1, curG, curE);
  }
  // Insert each removed node at its best valid position (checking original intervals & already-inserted precedences!).
  for (int idx = 0; idx < nr; ++idx) {
    int u = rem[idx];
    int remAfter = nr - 1 - idx;
    int lo = 0, hi = M0;
    // Direct precedence constraints with currently placed nodes.
    for (int p : radj[u]) if (!mark[p] && cpos[p] + 1 > lo) lo = cpos[p] + 1;
    for (int s : adj[u]) if (!mark[s] && cpos[s] < hi) hi = cpos[s];
    // Relaxed interval guard (shift margin = remAfter).
    int lBound = max(0, Llim[u] - remAfter);
    int rBound = min(M0, Rlim[u]);
    if (lo < lBound) lo = lBound;
    if (hi > rBound) hi = rBound;
    if (lo > hi) { return false; }

    int bestPos = -1; double bestSc = -1e100;
    int64_t bdG = 0, bdE = 0, bdPC = 0;
    int64_t ou = outTok[u], pu = pin[u];
    for (int k = lo; k <= hi; ++k) {
      int64_t dPC = pO[k] * pu + ou * (pP[M0] - pP[k]);
      int64_t dG = 0, dE = 0;
      if (k > 0) addEdgeDelta(cur[k - 1], u, 1, dG, dE);
      if (k < M0) addEdgeDelta(u, cur[k], 1, dG, dE);
      if (k > 0 && k < M0) addEdgeDelta(cur[k - 1], cur[k], -1, dG, dE);
      int64_t nc = baseCost + curPC + dPC;
      if (idx == nr - 1 && nc > B) continue;
      double sc = evalObj(curG + dG, curE + dE, nc);
      if (sc > bestSc) { bestSc = sc; bestPos = k; bdG = dG; bdE = dE; bdPC = dPC; }
    }
    if (bestPos < 0) return false;
    for (int k = M0; k > bestPos; --k) { cur[k] = cur[k - 1]; cpos[cur[k]] = k; }
    cur[bestPos] = u; cpos[u] = bestPos; mark[u] = 0; ++M0;
    curG += bdG; curE += bdE; curPC += bdPC;
    for (int i = bestPos; i < M0; ++i) { pO[i + 1] = pO[i] + outTok[cur[i]]; pP[i + 1] = pP[i] + pin[cur[i]]; }
  }
  // Strict final validity check (handles interval shifts cleanly).
  int64_t nC = baseCost + curPC;
  if (nC > B) return false;
  if (!isUncon) {
    for (int i = 0; i < N; ++i) if (i < Llim[cur[i]] || i > Rlim[cur[i]]) return false;
    for (int u = 0; u < N; ++u) for (int v : adj[u]) if (cpos[u] >= cpos[v]) return false;
  }
  double nObj = evalObj(curG, curE, nC);
  if (nObj > oldObj + 1e-12) {
    st.init(cur);
    updBestObj(st.perm, st.G, st.E, st.cost, nObj);
    return true;
  }
  return false;
}

static bool optimizeChains(State& st, double tEnd) {
  if (st.cost > B || N < 4 || el() >= tEnd) return false;
  bool anyImp = false;
  int cuts[MAXN], bnd[MAXN + 2];
  double curV = evalObj(st.G, st.E, st.cost);
  for (int pass = 0; pass < 8 && el() < tEnd; ++pass) {
    int nc = N - 1;
    for (int k = 0; k < nc; ++k) cuts[k] = k;
    int maxCuts = min(nc, 100);
    partial_sort(cuts, cuts + maxCuts, cuts + nc, [&](int a, int b) { return st.curEW[a] < st.curEW[b]; });
    float thresh = (float)(avgEdgeW + 0.50 * (avgTopW - avgEdgeW));
    int nb = 0; bnd[nb++] = 0;
    for (int i = 0; i < maxCuts; ++i) if (st.curEW[cuts[i]] < thresh || i < 40) bnd[nb++] = cuts[i] + 1;
    bnd[nb++] = N;
    sort(bnd, bnd + nb);
    int nSeg = (int)(unique(bnd, bnd + nb) - bnd) - 1;
    if (nSeg < 2) break;

    bool imp = false;
    for (int i = 0; i < nSeg && el() < tEnd; ++i) {
      int si = bnd[i], ei = bnd[i + 1] - 1;
      int bestJ = -1; int64_t bdG = 0, bdE = 0, bdC = 0; double bV = curV + 1e-12;
      int bl = 0, bm = 0, br = 0;
      for (int j = 0; j < nSeg; ++j) {
        if (j == i) continue;
        int l, m, r;
        if (j > i) { l = si; m = ei + 1; r = bnd[j + 1] - 1; }
        else { l = bnd[j]; m = si; r = ei; }
        if (!st.canBlk(l, m, r)) continue;
        int64_t dG, dE, dC; st.dBlk(l, m, r, dG, dE, dC);
        if (st.cost + dC > B) continue;
        double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
        if (nv > bV) { bV = nv; bestJ = j; bdG = dG; bdE = dE; bdC = dC; bl = l; bm = m; br = r; }
      }
      if (bestJ != -1) {
        st.aBlk(bl, bm, br, bdG, bdE, bdC);
        curV = bV; imp = anyImp = true;
        updBestObj(st.perm, st.G, st.E, st.cost, curV);
        break;
      }
      // Try swapping non-adjacent segment i and segment j!
      for (int j = i + 2; j < nSeg; ++j) {
        int sj = bnd[j], ej = bnd[j + 1] - 1;
        if (!st.canBlk2(si, ei, sj, ej)) continue;
        int64_t dG, dE, dC; st.dBlk2(si, ei, sj, ej, dG, dE, dC);
        if (st.cost + dC > B) continue;
        double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
        if (nv > curV + 1e-12) {
          st.aBlk2(si, ei, sj, ej, dG, dE, dC);
          curV = nv; imp = anyImp = true;
          updBestObj(st.perm, st.G, st.E, st.cost, curV);
          break;
        }
      }
      if (imp) break;
      if (ei > si && ei - si <= 60 && st.canRev(si, ei)) {
        int64_t dG, dE, dC; st.dRev(si, ei, dG, dE, dC);
        if (st.cost + dC <= B) {
          double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
          if (nv > curV + 1e-12) {
            st.aRev(si, ei, dG, dE, dC); curV = nv; imp = anyImp = true;
            updBestObj(st.perm, st.G, st.E, st.cost, curV);
            break;
          }
        }
      }
    }
    if (!imp) break;
  }
  return anyImp;
}

static bool repairSoft(int* outPerm, RNG& rng, double budget) {
  double tEnd = el() + budget;
  int p[MAXN], pOf[MAXN]; iota(p, p + N, 0);
  sort(p, p + N, [&](int a, int b) {
    int ka = Llim[a] + Rlim[a], kb = Llim[b] + Rlim[b];
    return ka != kb ? ka < kb : (double)outTok[a] / pin[a] < (double)outTok[b] / pin[b];
  });
  for (int i = 0; i < N; ++i) pOf[p[i]] = i;
  auto ip = [&](int u, int k) -> int64_t { return k < Llim[u] ? Llim[u] - k : (k > Rlim[u] ? k - Rlim[u] : 0); };
  int64_t viol = 0;
  for (int i = 0; i < N; ++i) viol += ip(p[i], i);
  for (int u = 0; u < N; ++u) for (int v : adj[u]) if (pOf[u] >= pOf[v]) viol += 1000;
  double temp = 50.0;
  for (int it = 1; viol > 0 && el() < tEnd; ++it) {
    if ((it & 1023) == 0) {
      double pr = clamp(1.0 - (tEnd - el()) / max(1e-6, budget), 0.0, 1.0);
      temp = 50.0 * pow(0.05 / 50.0, pr);
    }
    int a = rng.ni(N), b = rng.ni(N); if (a == b) continue;
    if (a > b) swap(a, b);
    int u = p[a], v = p[b];
    int64_t ov = ip(u, a) + ip(v, b), nv = ip(u, b) + ip(v, a);
    for (int s : adj[u]) { if (a >= pOf[s]) ov += 1000; if (b >= (s == v ? a : pOf[s])) nv += 1000; }
    for (int pr : radj[u]) { if (pOf[pr] >= a) ov += 1000; if ((pr == v ? a : pOf[pr]) >= b) nv += 1000; }
    for (int s : adj[v]) if (s != u) { if (b >= pOf[s]) ov += 1000; if (a >= pOf[s]) nv += 1000; }
    for (int pr : radj[v]) if (pr != u) { if (pOf[pr] >= b) ov += 1000; if (pOf[pr] >= a) nv += 1000; }
    int64_t dv = nv - ov;
    if (dv <= 0 || rng.nd() < exp(-(double)dv / temp)) { swap(p[a], p[b]); pOf[u] = b; pOf[v] = a; viol += dv; }
  }
  if (!viol) { memcpy(outPerm, p, sizeof(int) * N); return true; }
  return false;
}

static bool minimizeCost(State& st, RNG& rng, double budget, bool stopFeas) {
  if (stopFeas && st.cost <= B) return true;
  double t0 = el(), tEnd = t0 + budget;
  int64_t bestC = st.cost; int bestP[MAXN]; memcpy(bestP, st.perm, sizeof(int) * N);
  double sAbs = 0; int cnt = 0;
  for (int i = 0; i < min(120, N * 2); ++i) {
    int a = rng.ni(N), b = rng.ni(N);
    if (st.canSwap(a, b)) {
      int64_t dG, dE, dC; st.dSwap(a, b, dG, dE, dC);
      if (dC) { sAbs += fabs((double)dC); ++cnt; }
    }
  }
  double avg = cnt ? sAbs / cnt : (double)max<int64_t>(1, B / max(1, N * 10));
  double T0 = max(1.0, avg * 0.6), T1 = max(1.0, avg * 0.002), invT = 1.0 / T0, logR = log(T1 / T0);
  for (int it = 1; ; ++it) {
    if ((it & 1023) == 0) {
      double now = el(); if (now >= tEnd) break;
      invT = 1.0 / (T0 * exp(logR * (now - t0) / max(1e-6, budget)));
    }
    int mv = rng.ni(100); int64_t dG, dE, dC;
    if (mv < 45) {
      int a = rng.ni(N), lo, hi; st.relocRange(a, lo, hi); if (lo >= hi) continue;
      int b = rng.nr(lo, hi); if (b == a) continue;
      st.dReloc(a, b, dG, dE, dC);
      if (dC <= 0 || rng.nd() < fastExp(-(double)dC * invT)) st.aReloc(a, b, dG, dE, dC);
    } else if (mv < 75) {
      int a = rng.ni(N), lo = Llim[st.perm[a]], hi = Rlim[st.perm[a]]; if (lo >= hi) continue;
      int b = rng.nr(lo, hi); if (!st.canSwap(a, b)) continue;
      st.dSwap(a, b, dG, dE, dC);
      if (dC <= 0 || rng.nd() < fastExp(-(double)dC * invT)) st.aSwap(a, b, dG, dE, dC);
    } else if (mv < 90 && N >= 2) {
      int k = rng.ni(N - 1); if (!st.canSwap(k, k + 1)) continue;
      st.dSwap(k, k + 1, dG, dE, dC);
      if (dC <= 0 || rng.nd() < fastExp(-(double)dC * invT)) st.aSwap(k, k + 1, dG, dE, dC);
    } else if (N >= 3) {
      int l = rng.ni(N - 1), ml = min(20, N - l); if (ml < 2) continue;
      int r = l + rng.nr(2, ml) - 1, m = rng.nr(l + 1, r); if (!st.canBlk(l, m, r)) continue;
      st.dBlk(l, m, r, dG, dE, dC);
      if (dC <= 0 || rng.nd() < fastExp(-(double)dC * invT)) st.aBlk(l, m, r, dG, dE, dC);
    }
    if (st.cost < bestC) {
      bestC = st.cost; memcpy(bestP, st.perm, sizeof(int) * N);
      if (stopFeas && bestC <= B) { st.init(bestP); updBest(st.perm, st.G, st.E, st.cost); return true; }
    }
  }
  st.init(bestP);
  if (st.cost <= B) { updBest(st.perm, st.G, st.E, st.cost); return true; }
  return false;
}

// Physically-scaled local move temperature (NEVER inflated by 250-pos cost explosions!).
static double calcTemp(const State& st, RNG& rng) {
  double spread = max(0.0, avgTopW - avgEdgeW);
  vector<double> ds; ds.reserve(256);
  double cur = evalObj(st.G, st.E, st.cost);
  for (int t = 0; t < 500 && ds.size() < 200; ++t) {
    int64_t dG, dE, dC;
    if (N < 2) break;
    int k = rng.ni(N - 1);
    if (!st.canSwap(k, k + 1)) {
      int a = rng.ni(N), lo, hi; st.relocRange(a, lo, hi);
      if (lo >= hi) continue;
      int sp = min(4, hi - lo);
      int b = rng.nr(max(lo, a - sp), min(hi, a + sp));
      if (b == a) continue;
      st.dReloc(a, b, dG, dE, dC);
    } else st.dSwap(k, k + 1, dG, dE, dC);
    double d = fabs(evalObj(st.G + dG, st.E + dE, st.cost + dC) - cur);
    if (d > 1e-12 && d < 5.0) ds.push_back(d);
  }
  double med = ds.empty() ? 1e-4 : (sort(ds.begin(), ds.end()), ds[ds.size() / 2]);
  return max(spread, med * 0.5);
}

static void exactSmall() {
  int cur[MAXN], indeg[MAXN]; uint8_t used[MAXN] = {};
  memcpy(indeg, indegOrig, sizeof(int) * N);
  auto dfs = [&](auto&& self, int k, int64_t pO, int64_t pc, int64_t cG, int64_t cE) -> void {
    if (k == N) { if (baseCost + pc <= B) updBest(cur, cG, cE, baseCost + pc); return; }
    if (baseCost + pc > B) return;
    for (int u = 0; u < N; ++u) {
      if (used[u] || indeg[u] || k < Llim[u] || k > Rlim[u]) continue;
      used[u] = 1; cur[k] = u;
      for (int v : adj[u]) indeg[v]--;
      int64_t npc = pc + pO * (int64_t)pin[u];
      if (baseCost + npc <= B)
        self(self, k + 1, pO + outTok[u], npc, cG + (k ? getS(cur[k - 1], u) : 0), cE + (k ? getR(cur[k - 1], u) : 0));
      for (int v : adj[u]) indeg[v]++;
      used[u] = 0;
    }
  };
  dfs(dfs, 0, 0, 0, 0, 0);
}

static void runSA(State& st, RNG& rng, double budget, double tScale, bool softB, double tEndRatio = 0.0015) {
  if (N <= 1 || budget <= 0.002) return;
  double t0 = el(), tEnd = t0 + budget;
  updBest(st.perm, st.G, st.E, st.cost);
  double bd = calcTemp(st, rng);
  double T0 = max(1e-6, bd * tScale), T1 = max(1e-8, bd * tEndRatio), invT = 1.0 / T0;
  double logRatio = log(T1 / T0);
  double pen = softB ? 2.5 : 1e9, prog = 0.0;
  bool strict = !softB;
  int64_t qg = Qsum + st.G;
  double curLogQG = qg > 0 ? log((double)qg) : -30.0;
  double invQG = qg > 0 ? 1.0 / (double)qg : 0.0;
  double oldPen = 0.0;
  if (!strict && st.cost > B) { double ex = (double)(st.cost - B) * invB; oldPen = pen * (ex + 2.0 * ex * ex + 1e-4); }
  int64_t lastQG = qg;
  double goodBase = avgEdgeW, goodSpan = avgTopW - avgEdgeW;

  auto calcDiff = [&](int64_t dG, int64_t dE, int64_t dC) -> double {
    double dQ;
    if (qg > 0 && llabs(dG) * 16 < qg) { double x = (double)dG * invQG; dQ = x * (1.0 - 0.5 * x); }
    else { int64_t nqg = qg + dG; dQ = (nqg > 0 ? log((double)nqg) : -30.0) - curLogQG; }
    double diff = dQ - (double)dC * invB - (double)dE * 2e-6;
    if (!strict) {
      int64_t nC = st.cost + dC; double newPen = 0.0;
      if (nC > B) { double ex = (double)(nC - B) * invB; newPen = pen * (ex + 2.0 * ex * ex + 1e-4); }
      diff += (oldPen - newPen);
    }
    return diff;
  };
  auto acc = [&](int64_t dG, int64_t dE, int64_t dC) -> bool {
    if (strict && st.cost + dC > B) return false;
    double diff = calcDiff(dG, dE, dC);
    if (diff >= 0.0) return true;
    return diff * invT > -16.0 && rng.nd() < fastExp(diff * invT);
  };
  auto post = [&]() {
    qg = Qsum + st.G;
    curLogQG = qg > 0 ? log((double)qg) : -30.0;
    invQG = qg > 0 ? 1.0 / (double)qg : 0.0;
    if (softB && prog >= 0.80 && !strict && st.cost <= B) strict = true;
    oldPen = (!strict && st.cost > B)
               ? pen * ((double)(st.cost - B) * invB + 2.0 * ((double)(st.cost - B) * invB) * ((double)(st.cost - B) * invB) + 1e-4)
               : 0.0;
    if (st.cost <= B) {
      double obj = curLogQG - (double)st.cost * invB - (double)st.E * 2e-6;
      if (!hasBest || obj > bestObj) {
        hasBest = true; bestObj = obj; bestG = st.G; bestE = st.E; bestCost = st.cost;
        memcpy(bestPerm, st.perm, sizeof(int) * N);
      }
    }
  };
  auto pickWeakEdge = [&]() -> int {
    int best = rng.ni(N - 1); float bw = st.curEW[best];
    int k1 = rng.ni(N - 1); if (st.curEW[k1] < bw) { bw = st.curEW[k1]; best = k1; }
    int k2 = rng.ni(N - 1); if (st.curEW[k2] < bw) { bw = st.curEW[k2]; best = k2; }
    return best;
  };

  for (int64_t it = 1; ; ++it) {
    if ((it & 2047) == 0) {
      double now = el(); if (now >= tEnd) break;
      prog = min(1.0, (now - t0) / max(1e-6, budget));
      invT = 1.0 / (T0 * exp(logRatio * prog));
      if (softB) {
        if (prog < 0.80) { pen = 2.0 + 18.0 * prog * prog; strict = false; }
        else { pen = 1e9; strict = (st.cost <= B); }
        oldPen = (!strict && st.cost > B)
                   ? pen * ((double)(st.cost - B) * invB + 2.0 * ((double)(st.cost - B) * invB) * ((double)(st.cost - B) * invB) + 1e-4)
                   : 0.0;
      }
      if (abs(qg - lastQG) * 5 > max<int64_t>(1, lastQG)) {
        lastQG = qg; buildTopK((double)lastQG); st.rebuildCurEW();
        goodBase = avgEdgeW; goodSpan = avgTopW - avgEdgeW;
      }
    }
    int mv = rng.ni(100); int64_t dG, dE, dC;
    if (mv < 17) {
      int a = rng.ni(N), lo, hi; st.relocRange(a, lo, hi); if (lo >= hi) continue;
      int b = (rng.ni(100) < 55 && hi - lo > 16) ? rng.nr(max(lo, a - (rng.ni(2) ? 12 : 48)), min(hi, a + (rng.ni(2) ? 12 : 48))) : rng.nr(lo, hi);
      if (b == a) continue;
      st.dReloc(a, b, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aReloc(a, b, dG, dE, dC); post(); }
    } else if (mv < 29) {
      int a = rng.ni(N), lo = Llim[st.perm[a]], hi = Rlim[st.perm[a]]; if (lo >= hi) continue;
      int sp = rng.ni(2) ? 16 : 64;
      int b = (rng.ni(100) < 55 && hi - lo > 20) ? rng.nr(max(lo, a - sp), min(hi, a + sp)) : rng.nr(lo, hi);
      if (!st.canSwap(a, b)) continue;
      st.dSwap(a, b, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aSwap(a, b, dG, dE, dC); post(); }
    } else if (mv < 35) {
      int k = rng.ni(N - 1); if (!st.canSwap(k, k + 1)) continue;
      st.dSwap(k, k + 1, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aSwap(k, k + 1, dG, dE, dC); post(); }
    } else if (mv < 41 && N >= 4) {
      // Weak-boundary adjacent chain swap.
      int k = pickWeakEdge();
      float th = (float)(goodBase + goodSpan * (0.20 + 0.60 * rng.nd()));
      int l = k, r = k + 1, limL = max(0, k - max(12, N / 4)), limR = min(N - 1, k + 1 + max(12, N / 4));
      while (l > limL && st.curEW[l - 1] >= th) --l;
      while (r < limR && st.curEW[r] >= th) ++r;
      if (l >= k + 1 || k + 1 > r || !st.canBlk(l, k + 1, r)) continue;
      st.dBlk(l, k + 1, r, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aBlk(l, k + 1, r, dG, dE, dC); post(); }
    } else if (mv < 44 && N >= 5) {
      // Weak-boundary NON-ADJACENT BLOCK SWAP (directed 3-opt exchanging two intact chains!).
      int k1 = pickWeakEdge(), k2 = pickWeakEdge();
      if (k1 == k2) continue;
      if (k1 > k2) swap(k1, k2);
      int l1 = k1 + 1, l2 = k2 + 1;
      if (l2 <= l1 + 1) continue;
      int len1 = rng.nr(1, min(10, l2 - l1 - 1));
      int len2 = rng.nr(1, min(10, N - l2));
      int r1 = l1 + len1 - 1, r2 = l2 + len2 - 1;
      if (r1 + 1 >= l2 || r2 >= N || !st.canBlk2(l1, r1, l2, r2)) continue;
      st.dBlk2(l1, r1, l2, r2, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aBlk2(l1, r1, l2, r2, dG, dE, dC); post(); }
    } else if (mv < 51 && N >= 3) {
      int l = rng.ni(N - 1), mt = rng.ni(4) ? min(N - l, 24) : min(N - l, max(4, N / 4));
      if (mt < 2) continue;
      int r = l + rng.nr(2, mt) - 1, m = rng.nr(l + 1, r); if (!st.canBlk(l, m, r)) continue;
      st.dBlk(l, m, r, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aBlk(l, m, r, dG, dE, dC); post(); }
    } else if (mv < 56 && N >= 4) {
      // Best-of-8 relocation.
      int a = rng.ni(N), lo, hi; st.relocRange(a, lo, hi); if (lo >= hi) continue;
      int bestB = -1; int64_t bdG = 0, bdE = 0, bdC = 0; double bScore = -1e100;
      int tries = min(8, hi - lo);
      for (int t = 0; t < tries; ++t) {
        int b = rng.nr(lo, hi); if (b == a) continue;
        st.dReloc(a, b, dG, dE, dC);
        if (strict && st.cost + dC > B) continue;
        double sc = calcDiff(dG, dE, dC);
        if (sc > bScore) { bScore = sc; bestB = b; bdG = dG; bdE = dE; bdC = dC; }
      }
      if (bestB != -1 && (bScore >= 0.0 || (bScore * invT > -16.0 && rng.nd() < fastExp(bScore * invT)))) {
        st.aReloc(a, bestB, bdG, bdE, bdC); post();
      }
    } else if (mv < 94 && Klist > 0) {
      int kd = rng.ni(6), rk = rng.ni(2) ? rng.ni(Klist) : rng.ni(min(Klist, 6));
      bool useWeak = (rng.ni(100) < 70);
      if (kd == 0) {
        int u = useWeak ? st.perm[pickWeakEdge()] : rng.ni(N), pu = st.pos[u];
        int v = topSucc[u][rk]; if (v < 0) continue;
        int pv = st.pos[v]; if (pv == pu + 1) continue;
        bool okA = false, okB = false;
        int tgA = pv < pu ? pu : pu + 1, tgB = pu < pv ? pv - 1 : pv;
        int64_t dGA = 0, dEA = 0, dCA = 0, dGB = 0, dEB = 0, dCB = 0;
        double scA = -1e100, scB = -1e100;
        if (pu + 1 < N && pv != tgA && st.canReloc(pv, tgA)) {
          st.dReloc(pv, tgA, dGA, dEA, dCA);
          if (!strict || st.cost + dCA <= B) { okA = true; scA = calcDiff(dGA, dEA, dCA); }
        }
        if (pv > 0 && pu != tgB && st.canReloc(pu, tgB)) {
          st.dReloc(pu, tgB, dGB, dEB, dCB);
          if (!strict || st.cost + dCB <= B) { okB = true; scB = calcDiff(dGB, dEB, dCB); }
        }
        if (!okA && !okB) continue;
        if (okA && (!okB || scA >= scB)) {
          if (scA >= 0.0 || (scA * invT > -16.0 && rng.nd() < fastExp(scA * invT))) { st.aReloc(pv, tgA, dGA, dEA, dCA); post(); }
        } else {
          if (scB >= 0.0 || (scB * invT > -16.0 && rng.nd() < fastExp(scB * invT))) { st.aReloc(pu, tgB, dGB, dEB, dCB); post(); }
        }
      } else if (kd == 1) {
        int u = useWeak ? st.perm[pickWeakEdge() + 1] : rng.ni(N), pu = st.pos[u];
        int v = topPred[u][rk]; if (v < 0) continue;
        int pv = st.pos[v]; if (pv + 1 == pu) continue;
        bool okA = false, okB = false;
        int tgA = pv > pu ? pu : pu - 1, tgB = pu > pv ? pv + 1 : pv;
        int64_t dGA = 0, dEA = 0, dCA = 0, dGB = 0, dEB = 0, dCB = 0;
        double scA = -1e100, scB = -1e100;
        if (pu > 0 && pv != tgA && st.canReloc(pv, tgA)) {
          st.dReloc(pv, tgA, dGA, dEA, dCA);
          if (!strict || st.cost + dCA <= B) { okA = true; scA = calcDiff(dGA, dEA, dCA); }
        }
        if (pv + 1 < N && pu != tgB && st.canReloc(pu, tgB)) {
          st.dReloc(pu, tgB, dGB, dEB, dCB);
          if (!strict || st.cost + dCB <= B) { okB = true; scB = calcDiff(dGB, dEB, dCB); }
        }
        if (!okA && !okB) continue;
        if (okA && (!okB || scA >= scB)) {
          if (scA >= 0.0 || (scA * invT > -16.0 && rng.nd() < fastExp(scA * invT))) { st.aReloc(pv, tgA, dGA, dEA, dCA); post(); }
        } else {
          if (scB >= 0.0 || (scB * invT > -16.0 && rng.nd() < fastExp(scB * invT))) { st.aReloc(pu, tgB, dGB, dEB, dCB); post(); }
        }
      } else if (kd == 2) {
        int u = useWeak ? st.perm[pickWeakEdge()] : rng.ni(N), pu = st.pos[u];
        int v = topSucc[u][rk]; if (v < 0 || pu + 1 >= N) continue;
        int pv = st.pos[v]; if (pv == pu + 1) continue;
        float th = (float)(goodBase + goodSpan * (0.25 + 0.55 * rng.nd()));
        int vR = pv, lim = min(N - 1, pv + 28);
        while (vR < lim && vR + 1 != pu && st.curEW[vR] >= th) ++vR;
        int l, m, r;
        if (pv > pu) { l = pu + 1; m = pv; r = vR; }
        else { if (vR >= pu) vR = pu - 1; if (vR < pv) continue; l = pv; m = vR + 1; r = pu; }
        if (!st.canBlk(l, m, r)) continue;
        st.dBlk(l, m, r, dG, dE, dC);
        if (acc(dG, dE, dC)) { st.aBlk(l, m, r, dG, dE, dC); post(); }
      } else if (kd == 3) {
        int u = useWeak ? st.perm[pickWeakEdge() + 1] : rng.ni(N), pu = st.pos[u];
        int v = topPred[u][rk]; if (v < 0 || pu == 0) continue;
        int pv = st.pos[v]; if (pv == pu - 1) continue;
        float th = (float)(goodBase + goodSpan * (0.25 + 0.55 * rng.nd()));
        int vL = pv, lim = max(0, pv - 28);
        while (vL > lim && vL - 1 != pu && st.curEW[vL - 1] >= th) --vL;
        int l, m, r;
        if (pv < pu) { l = vL; m = pv + 1; r = pu - 1; }
        else { if (vL <= pu) vL = pu + 1; if (vL > pv) continue; l = pu; m = vL; r = pv; }
        if (!st.canBlk(l, m, r)) continue;
        st.dBlk(l, m, r, dG, dE, dC);
        if (acc(dG, dE, dC)) { st.aBlk(l, m, r, dG, dE, dC); post(); }
      } else if (kd == 4) {
        int u = useWeak ? st.perm[pickWeakEdge()] : rng.ni(N), pu = st.pos[u];
        int v = topSucc[u][rk]; if (v < 0 || pu + 1 >= N) continue;
        int a = pu + 1, b = st.pos[v]; if (a == b || !st.canSwap(a, b)) continue;
        st.dSwap(a, b, dG, dE, dC);
        if (acc(dG, dE, dC)) { st.aSwap(a, b, dG, dE, dC); post(); }
      } else {
        if (rng.ni(2)) {
          int u = useWeak ? st.perm[pickWeakEdge()] : rng.ni(N), pu = st.pos[u];
          int v = topSucc[u][rk]; if (v < 0) continue;
          int pv = st.pos[v]; if (pu + 1 >= pv || pv - pu > 40) continue;
          if (!st.canRev(pu + 1, pv)) continue;
          st.dRev(pu + 1, pv, dG, dE, dC);
          if (acc(dG, dE, dC)) { st.aRev(pu + 1, pv, dG, dE, dC); post(); }
        } else {
          int u = useWeak ? st.perm[pickWeakEdge() + 1] : rng.ni(N), pu = st.pos[u];
          int v = topPred[u][rk]; if (v < 0) continue;
          int pv = st.pos[v]; if (pv + 1 >= pu || pu - pv > 40) continue;
          if (!st.canRev(pv, pu - 1)) continue;
          st.dRev(pv, pu - 1, dG, dE, dC);
          if (acc(dG, dE, dC)) { st.aRev(pv, pu - 1, dG, dE, dC); post(); }
        }
      }
    } else if (N >= 3) {
      int k = pickWeakEdge();
      int ml = rng.ni(4) ? min(N - 1 - k, 20) : min(N - 1 - k, 48);
      if (ml < 2) continue;
      int l = k + 1, r = min(N - 1, l + rng.nr(1, ml - 1));
      if (l >= r || !st.canRev(l, r)) continue;
      st.dRev(l, r, dG, dE, dC);
      if (acc(dG, dE, dC)) { st.aRev(l, r, dG, dE, dC); post(); }
    }
  }
}

static void polish(State& st, double tEnd, RNG& rng) {
  if (st.cost > B || N <= 1) return;
  optimizeChains(st, min(tEnd, el() + 0.08));
  double curV = evalObj(st.G, st.E, st.cost);
  bool imp = true;
  float th = (float)(avgEdgeW + 0.55 * (avgTopW - avgEdgeW));
  for (int rd = 0; imp && rd < 30 && el() < tEnd; ++rd) {
    imp = false;
    for (int k = 0; k + 1 < N; ++k) {
      if (!st.canSwap(k, k + 1)) continue;
      int64_t dG, dE, dC; st.dSwap(k, k + 1, dG, dE, dC);
      if (st.cost + dC > B) continue;
      double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
      if (nv > curV + 1e-12) { st.aSwap(k, k + 1, dG, dE, dC); curV = nv; imp = true; }
    }
    for (int u = 0; u < N; ++u) {
      if ((u & 31) == 0 && el() >= tEnd) break;
      int a = st.pos[u], lo, hi; st.relocRange(a, lo, hi);
      int bB = -1; int64_t bdG = 0, bdE = 0, bdC = 0; double bV = curV + 1e-12;
      for (int b = lo; b <= hi; ++b) {
        if (b == a) continue;
        int64_t dG, dE, dC; st.dReloc(a, b, dG, dE, dC);
        if (st.cost + dC > B) continue;
        double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
        if (nv > bV) { bV = nv; bB = b; bdG = dG; bdE = dE; bdC = dC; }
      }
      if (bB != -1) { st.aReloc(a, bB, bdG, bdE, bdC); curV = bV; imp = true; }
    }
    if (el() >= tEnd) break;
    for (int u = 0; u < N; ++u) {
      if ((u & 31) == 0 && el() >= tEnd) break;
      int pu = st.pos[u];
      for (int r = 0; r < Klist; ++r) {
        int v = topSucc[u][r]; if (v < 0) break;
        int pv = st.pos[v];
        if (pu + 1 < N && pu + 1 != pv) {
          if (st.canSwap(pu + 1, pv)) {
            int64_t dG, dE, dC; st.dSwap(pu + 1, pv, dG, dE, dC);
            if (st.cost + dC <= B) {
              double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
              if (nv > curV + 1e-12) { st.aSwap(pu + 1, pv, dG, dE, dC); curV = nv; imp = true; pu = st.pos[u]; pv = st.pos[v]; }
            }
          }
          int vR = pv, lim = min(N - 1, pv + 24);
          while (vR < lim && vR + 1 != pu && st.curEW[vR] >= th) ++vR;
          int bl = 0, bm = 0, br = 0; bool ok = false;
          if (pv > pu) { bl = pu + 1; bm = pv; br = vR; ok = true; }
          else { if (vR >= pu) vR = pu - 1; if (vR >= pv) { bl = pv; bm = vR + 1; br = pu; ok = true; } }
          if (ok && st.canBlk(bl, bm, br)) {
            int64_t dG, dE, dC; st.dBlk(bl, bm, br, dG, dE, dC);
            if (st.cost + dC <= B) {
              double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
              if (nv > curV + 1e-12) { st.aBlk(bl, bm, br, dG, dE, dC); curV = nv; imp = true; pu = st.pos[u]; }
            }
          }
        }
      }
    }
    if (el() >= tEnd) break;
    // Ruin & Recreate bursts inside polish!
    for (int t = 0; t < 10 && el() < tEnd; ++t) {
      if (lnsRuinRecreate(st, rng, 3 + rng.ni(4))) { curV = evalObj(st.G, st.E, st.cost); imp = true; }
    }
    if (el() >= tEnd) break;
    if (N <= 150) {
      for (int a = 0; a < N; ++a) {
        if ((a & 15) == 0 && el() >= tEnd) break;
        int lo = max(a + 1, Llim[st.perm[a]]), hi = min(N - 1, Rlim[st.perm[a]]);
        for (int b = lo; b <= hi; ++b) {
          if (!st.canSwap(a, b)) continue;
          int64_t dG, dE, dC; st.dSwap(a, b, dG, dE, dC);
          if (st.cost + dC > B) continue;
          double nv = evalObj(st.G + dG, st.E + dE, st.cost + dC);
          if (nv > curV + 1e-12) {
            st.aSwap(a, b, dG, dE, dC); curV = nv; imp = true;
            lo = max(a + 1, Llim[st.perm[a]]); hi = min(N - 1, Rlim[st.perm[a]]);
          }
        }
      }
    } else if (optimizeChains(st, min(tEnd, el() + 0.04))) {
      curV = evalObj(st.G, st.E, st.cost); imp = true;
    }
    updBestObj(st.perm, st.G, st.E, st.cost, curV);
  }
  updBestObj(st.perm, st.G, st.E, st.cost, curV);
}

static void perturbBlk(State& st, RNG& rng, int cnt) {
  int done = 0, tries = 0;
  while (done < cnt && tries < cnt * 10) {
    ++tries; int64_t dG, dE, dC;
    if (N >= 4 && rng.ni(3) != 0) {
      int l = rng.ni(N - 1), mt = min(N - l, max(4, N / 5)); if (mt < 2) continue;
      int r = l + rng.nr(2, mt) - 1, m = rng.nr(l + 1, r); if (!st.canBlk(l, m, r)) continue;
      st.dBlk(l, m, r, dG, dE, dC); st.aBlk(l, m, r, dG, dE, dC); ++done;
    } else {
      int a = rng.ni(N), lo, hi; st.relocRange(a, lo, hi); if (lo >= hi) continue;
      int b = rng.nr(lo, hi); if (b == a) continue;
      st.dReloc(a, b, dG, dE, dC); st.aReloc(a, b, dG, dE, dC); ++done;
    }
  }
}

int main() {
  tStart = chrono::steady_clock::now();
  initExpLUT();
  N = (int)FI::ri(); L0 = FI::ri(); B = FI::ri(); invB = 1.0 / (double)B;
  for (int i = 0; i < N; ++i) {
    Qval[i] = FI::rf(); outTok[i] = (int32_t)FI::ri(); pin[i] = (int32_t)FI::ri(); pout[i] = (int32_t)FI::ri();
    Qsum += Qval[i]; baseCost += (int64_t)pin[i] * L0 + (int64_t)pout[i] * outTok[i];
  }
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) SR[i][j] = ((uint32_t)FI::rf()) << 10;
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) SR[i][j] |= (uint32_t)FI::rf();
  M = (int)FI::ri();
  for (int i = 0; i < M; ++i) {
    int u = (int)FI::ri() - 1, v = (int)FI::ri() - 1;
    adj[u].push_back(v); radj[v].push_back(u); indegOrig[v]++;
  }
  for (int i = 0; i < N; ++i) { Lorig[i] = (int)FI::ri() - 1; Rorig[i] = (int)FI::ri() - 1; }
  if (N == 1) { puts("1"); return 0; }

  preprocess();
  if (N <= 8) {
    exactSmall();
    if (hasBest) {
      for (int i = 0; i < N; ++i) { if (i) putchar(' '); printf("%d", bestPerm[i] + 1); }
      putchar('\n'); return 0;
    }
  }
  buildTopK((double)Qsum + 50000.0 * (N - 1));
  RNG rng(0x123456789abcdef1ULL ^ ((uint64_t)N << 32) ^ (uint64_t)B);

  vector<array<int, MAXN>> starts;
  int tmp[MAXN]; State st;
  auto pushS = [&](const int* p) {
    st.init(p); updBest(p, st.G, st.E, st.cost);
    array<int, MAXN> arr; memcpy(arr.data(), p, sizeof(int) * N); starts.push_back(arr);
  };
  if (isUncon) {
    iota(tmp, tmp + N, 0);
    sort(tmp, tmp + N, [&](int a, int b) { return (int64_t)outTok[a] * pin[b] < (int64_t)outTok[b] * pin[a]; });
    pushS(tmp);
  }
  for (int md : {1, 2, 0, 3, 4}) if (buildGreedy(tmp, md, rng, 0.0)) pushS(tmp);
  for (int t = 0; t < 25; ++t) {
    int md = t % 3 == 0 ? 5 : (t % 3 == 1 ? 2 : 1);
    double ns = md == 5 ? 0.5 : 0.02 * (1 + (t % 4));
    if (buildGreedy(tmp, md, rng, ns)) {
      int64_t G, E, c; computeStats(tmp, G, E, c); updBest(tmp, G, E, c);
      if (starts.size() < 12) { array<int, MAXN> arr; memcpy(arr.data(), tmp, sizeof(int) * N); starts.push_back(arr); }
    }
  }
  if (starts.empty()) for (int a = 0; a < 8 && starts.empty() && el() < 1.5; ++a) if (repairSoft(tmp, rng, 0.25)) pushS(tmp);
  if (starts.empty()) { array<int, MAXN> arr; memcpy(arr.data(), topoOrder, sizeof(int) * N); starts.push_back(arr); }

  if (!hasBest) {
    int minP[MAXN]; int64_t minC = numeric_limits<int64_t>::max();
    memcpy(minP, starts[0].data(), sizeof(int) * N);
    for (size_t i = 0; i < starts.size() && !hasBest && el() < 2.8; ++i) {
      st.init(starts[i].data());
      if (st.cost < minC) { minC = st.cost; memcpy(minP, st.perm, sizeof(int) * N); }
      double bgt = min(0.35, 2.8 - el());
      if (bgt > 0.02 && minimizeCost(st, rng, bgt, true)) break;
    }
    for (int tr = 1; !hasBest && el() < 3.6 && tr <= 6; ++tr) {
      st.init(minP); if (tr > 1) perturbBlk(st, rng, 5 + tr * 3);
      if (minimizeCost(st, rng, 0.4, true)) break;
      if (st.cost < minC) { minC = st.cost; memcpy(minP, st.perm, sizeof(int) * N); }
    }
    if (!hasBest) memcpy(bestPerm, minP, sizeof(int) * N);
  }

  if (hasBest) buildTopK((double)(Qsum + bestG));
  double mainEnd = TIME_LIMIT - 0.22;
  if (el() < mainEnd && hasBest) {
    double rem = mainEnd - el();
    if (N <= 60) {
      for (int rd = 0; el() < mainEnd; ++rd) {
        double sl = min(0.28, mainEnd - el()); if (sl < 0.02) break;
        if (rd % 3 == 0) {
          st.init(bestPerm); if (rd > 0) perturbBlk(st, rng, 3 + rng.ni(max(1, N / 4)));
          runSA(st, rng, sl, rd == 0 ? 1.8 : 0.35, true, 0.002);
        } else {
          st.init(starts[rd % starts.size()].data());
          if (st.cost > B) { minimizeCost(st, rng, sl * 0.25, true); sl = min(sl * 0.75, mainEnd - el()); }
          runSA(st, rng, sl, 1.8, true, 0.002);
        }
      }
    } else {
      int bIdx = -1; double bObj = -1e100;
      for (size_t i = 0; i < starts.size(); ++i) {
        int64_t G, E, c; computeStats(starts[i].data(), G, E, c);
        if (c <= B) { double o = evalObj(G, E, c); if (o > bObj) { bObj = o; bIdx = (int)i; } }
      }
      // Stage 1: Deep physically-scaled SA (68% budget, sweet-spot T0=1.65*scale).
      st.init(bIdx >= 0 ? starts[bIdx].data() : bestPerm);
      runSA(st, rng, rem * 0.68, 1.65, true, 0.0016);
      optimizeChains(st, min(mainEnd, el() + 0.06));
      polish(st, min(mainEnd, el() + 0.05), rng);

      // Stage 2: Gentle warm reheat from bestPerm (NO nuking bestPerm!) + quick LNS burst.
      if (el() < mainEnd - 0.10) {
        st.init(bestPerm);
        buildTopK((double)(Qsum + bestG));
        st.rebuildCurEW();
        optimizeChains(st, min(mainEnd, el() + 0.05));
        for (int t = 0; t < 12 && el() < mainEnd - 0.08; ++t) lnsRuinRecreate(st, rng, 3 + rng.ni(4));
        perturbBlk(st, rng, max(2, N / 120));
        double t2 = mainEnd - el();
        if (t2 > 0.04) runSA(st, rng, t2, 0.14, true, 0.0008);
      }
    }
  }
  if (hasBest) { st.init(bestPerm); buildTopK((double)(Qsum + bestG)); st.rebuildCurEW(); polish(st, TIME_LIMIT, rng); }

  int64_t fG, fE, fC;
  if (!isValid(bestPerm, fG, fE, fC))
    for (const auto& arr : starts)
      if (isValid(arr.data(), fG, fE, fC)) { memcpy(bestPerm, arr.data(), sizeof(int) * N); break; }
  for (int i = 0; i < N; ++i) { if (i) putchar(' '); printf("%d", bestPerm[i] + 1); }
  putchar('\n');
  return 0;
}
