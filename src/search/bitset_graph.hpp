#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#include <algorithm>

namespace indsat {

// Fixed-width multi-word bitset (W = 1 => 64, W = 2 => 128, W = 4 => 256)
template <int W>
struct Bitset {
    static constexpr int MAX_BITS = W * 64;
    std::array<uint64_t, W> w{};

    constexpr Bitset() = default;

    inline void clear() { w.fill(0ULL); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }

    inline bool any() const {
        if constexpr (W == 1) return w[0] != 0;
        else if constexpr (W == 2) return (w[0] | w[1]) != 0;
        else {
            uint64_t acc = 0;
            for (int i = 0; i < W; ++i) acc |= w[i];
            return acc != 0;
        }
    }
    inline bool none() const { return !any(); }

    inline int count() const {
        int c = 0;
        for (int i = 0; i < W; ++i) c += std::popcount(w[i]);
        return c;
    }

    inline int first() const {
        for (int i = 0; i < W; ++i) {
            if (w[i]) return (i << 6) + std::countr_zero(w[i]);
        }
        return -1;
    }

    inline int pop_first() {
        for (int i = 0; i < W; ++i) {
            if (w[i]) {
                int b = std::countr_zero(w[i]);
                w[i] &= w[i] - 1;
                return (i << 6) + b;
            }
        }
        return -1;
    }

    inline Bitset operator&(const Bitset& o) const {
        Bitset r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    inline Bitset operator|(const Bitset& o) const {
        Bitset r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    inline Bitset operator^(const Bitset& o) const {
        Bitset r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] ^ o.w[i];
        return r;
    }
    inline Bitset& operator&=(const Bitset& o) {
        for (int i = 0; i < W; ++i) w[i] &= o.w[i];
        return *this;
    }
    inline Bitset& operator|=(const Bitset& o) {
        for (int i = 0; i < W; ++i) w[i] |= o.w[i];
        return *this;
    }
    inline Bitset andnot(const Bitset& o) const {
        Bitset r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    inline Bitset operator~() const {
        Bitset r;
        for (int i = 0; i < W; ++i) r.w[i] = ~w[i];
        return r;
    }
    inline bool intersects(const Bitset& o) const {
        if constexpr (W == 1) return (w[0] & o.w[0]) != 0;
        else if constexpr (W == 2) return ((w[0] & o.w[0]) | (w[1] & o.w[1])) != 0;
        else {
            for (int i = 0; i < W; ++i) if (w[i] & o.w[i]) return true;
            return false;
        }
    }

    static inline Bitset low_mask(int n) {
        Bitset r;
        int full = n >> 6;
        int rem = n & 63;
        for (int i = 0; i < full; ++i) r.w[i] = ~0ULL;
        if (rem && full < W) r.w[full] = (1ULL << rem) - 1;
        return r;
    }

    static inline Bitset gt_mask(int u, int n) {
        Bitset r = low_mask(n);
        int full = (u + 1) >> 6;
        int rem = (u + 1) & 63;
        for (int i = 0; i < full && i < W; ++i) r.w[i] = 0ULL;
        if (rem && full < W) r.w[full] &= ~((1ULL << rem) - 1);
        return r;
    }

    template <typename Fn>
    inline void for_each(Fn&& fn) const {
        for (int i = 0; i < W; ++i) {
            uint64_t x = w[i];
            while (x) {
                int b = std::countr_zero(x);
                fn((i << 6) + b);
                x &= x - 1;
            }
        }
    }
};

template <int W>
struct Graph {
    static constexpr int MAX_N = W * 64;
    int n = 0;
    std::array<Bitset<W>, MAX_N> adj{};

    Graph() = default;
    explicit Graph(int n_) : n(n_) {
        for (int i = 0; i < n; ++i) adj[i].clear();
    }

    inline void add_edge(int u, int v) {
        if (u == v) return;
        adj[u].set(v);
        adj[v].set(u);
    }
    inline void remove_edge(int u, int v) {
        adj[u].reset(v);
        adj[v].reset(u);
    }
    inline void toggle_edge(int u, int v) {
        if (u == v) return;
        if (adj[u].test(v)) remove_edge(u, v);
        else add_edge(u, v);
    }
    inline bool has_edge(int u, int v) const { return adj[u].test(v); }
    inline int deg(int u) const { return adj[u].count(); }
    inline int num_edges() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += adj[i].count();
        return s / 2;
    }
    inline Bitset<W> all_mask() const { return Bitset<W>::low_mask(n); }

    inline bool save_edge_list(const std::string& path, const std::string& comment = "") const {
        std::ofstream out(path);
        if (!out) return false;
        if (!comment.empty()) out << "# " << comment << "\n";
        out << n << " " << num_edges() << "\n";
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (adj[u].test(v)) out << u << " " << v << "\n";
            }
        }
        return true;
    }

    static inline bool load_edge_list(const std::string& path, Graph<W>& g) {
        std::ifstream in(path);
        if (!in) return false;
        std::string line;
        int n = -1, m = -1;
        while (std::getline(in, line)) {
            size_t pos = line.find_first_not_of(" \t\r");
            if (pos == std::string::npos || line[pos] == '#') continue;
            if (n < 0) {
                if (std::sscanf(line.c_str(), "%d %d", &n, &m) == 2 && n > 0 && n <= MAX_N) {
                    g = Graph<W>(n);
                } else {
                    return false;
                }
            } else {
                int u, v;
                if (std::sscanf(line.c_str(), "%d %d", &u, &v) == 2) {
                    if (u >= 0 && u < n && v >= 0 && v < n && u != v) g.add_edge(u, v);
                }
            }
        }
        return n > 0;
    }
};

// Expand bitset `frontier` by one step inside `allowed`.
template <int W>
inline Bitset<W> expand_step(const Graph<W>& g, const Bitset<W>& frontier, const Bitset<W>& allowed) {
    Bitset<W> next;
    for (int i = 0; i < W; ++i) {
        uint64_t x = frontier.w[i];
        while (x) {
            int b = std::countr_zero(x);
            next |= g.adj[(i << 6) + b];
            x &= x - 1;
        }
    }
    return next & allowed;
}

// Sound necessary condition: does an induced path from `cur` to `target` of `rem` edges
// exist using internal vertices strictly inside `allowed` (and intermediate ones not adjacent to `target`)?
// Precondition: rem >= 4, cur != target, !g.has_edge(cur, target).
template <int W>
inline bool can_reach_induced(const Graph<W>& g, int cur, int target, int rem, const Bitset<W>& allowed) {
    Bitset<W> target_nbr = g.adj[target] & allowed.andnot(g.adj[cur]);
    if (target_nbr.none()) return false;

    Bitset<W> no_t = allowed.andnot(g.adj[target]);
    Bitset<W> f_front = g.adj[cur] & no_t;
    if (f_front.none()) return false;

    Bitset<W> avail = no_t.andnot(g.adj[cur]);
    // Bidirectional BFS: check if dist from f_front to target_nbr in induced graph of (avail | f_front | target_nbr) is <= rem - 2.
    // Specifically, need steps_left = rem - 2 edges connecting f_front to target_nbr.
    // Every intermediate vertex is in avail.
    int steps = rem - 2;
    Bitset<W> b_front = target_nbr;
    Bitset<W> f_vis = f_front;
    Bitset<W> b_vis = b_front;

    // First check distance 1 (steps >= 1): does f_front have an edge to b_front?
    for (int s = 0; s < steps; ++s) {
        // Expand the smaller frontier
        if (f_front.count() <= b_front.count()) {
            Bitset<W> next;
            for (int i = 0; i < W; ++i) {
                uint64_t x = f_front.w[i];
                while (x) {
                    int b = std::countr_zero(x);
                    next |= g.adj[(i << 6) + b];
                    x &= x - 1;
                }
            }
            if (next.intersects(b_vis)) return true;
            f_front = next & avail.andnot(f_vis);
            if (f_front.none()) return false;
            f_vis |= f_front;
        } else {
            Bitset<W> next;
            for (int i = 0; i < W; ++i) {
                uint64_t x = b_front.w[i];
                while (x) {
                    int b = std::countr_zero(x);
                    next |= g.adj[(i << 6) + b];
                    x &= x - 1;
                }
            }
            if (next.intersects(f_vis)) return true;
            b_front = next & avail.andnot(b_vis);
            if (b_front.none()) return false;
            b_vis |= b_front;
        }
    }
    return false;
}

// Fast exact check: does there exist an induced path of `rem` edges from `cur` to `target`
// whose internal vertices all lie in `allowed`?
// Assumes: `cur` and `target` are NOT adjacent, `cur` and `target` are NOT in `allowed`,
// and NO previously visited path vertex (before `cur`) is adjacent to any vertex in `allowed` or `target`.
template <int W>
bool has_induced_path_dfs(const Graph<W>& g, int cur, int target, int rem, const Bitset<W>& allowed) {
    if (rem == 1) return g.adj[cur].test(target);
    if (rem == 2) return (g.adj[cur] & g.adj[target]).intersects(allowed);
    if (rem == 3) {
        Bitset<W> t_nbr = g.adj[target] & allowed.andnot(g.adj[cur]);
        if (t_nbr.none()) return false;
        Bitset<W> cands = g.adj[cur] & allowed.andnot(g.adj[target]);
        for (int i = 0; i < W; ++i) {
            uint64_t x = cands.w[i];
            while (x) {
                int v = (i << 6) + std::countr_zero(x);
                if (g.adj[v].intersects(t_nbr)) return true;
                x &= x - 1;
            }
        }
        return false;
    }

    // rem >= 4: prune using bidirectional reachability
    if (!can_reach_induced(g, cur, target, rem, allowed)) return false;

    Bitset<W> next_allowed_base = allowed.andnot(g.adj[cur]);
    Bitset<W> cands = g.adj[cur] & allowed.andnot(g.adj[target]);
    for (int i = 0; i < W; ++i) {
        uint64_t x = cands.w[i];
        while (x) {
            int v = (i << 6) + std::countr_zero(x);
            if (has_induced_path_dfs(g, v, target, rem - 1, next_allowed_base)) return true;
            x &= x - 1;
        }
    }
    return false;
}

// Entry point for induced path of `rem` edges from `u` to `v` (length = rem edges, rem+1 vertices)
// with internal vertices in `allowed`. Automatically ensures u,v not in allowed and starts from smaller degree side.
template <int W>
inline bool has_induced_path(const Graph<W>& g, int u, int v, int rem, Bitset<W> allowed) {
    if (rem <= 0) return false;
    if (rem == 1) return g.adj[u].test(v);
    if (g.adj[u].test(v)) return false;
    allowed.reset(u);
    allowed.reset(v);
    int du = (g.adj[u] & allowed).count();
    int dv = (g.adj[v] & allowed).count();
    if (du == 0 || dv == 0) return false;
    if (du <= dv) return has_induced_path_dfs(g, u, v, rem, allowed);
    return has_induced_path_dfs(g, v, u, rem, allowed);
}

// Exact check: does G + uv (for non-edge uv) contain an induced C_k (k >= 4)?
// Equivalent to an induced path of length k - 1 edges between u and v in G.
template <int W>
inline bool add_edge_creates_ck(const Graph<W>& g, int u, int v, int k) {
    return has_induced_path(g, u, v, k - 1, g.all_mask());
}

// Helper for del-sat: enumerate induced paths u = p_0 - p_1 - ... - p_{a-1} - v of length `a` in G - uv
// and for each, test whether an induced path v = q_0 - ... - q_{k-a} = u of length `k-a` exists
// in the remaining allowed vertices (not adjacent to p_1..p_{a-1}).
template <int W>
bool del_sat_dfs(const Graph<W>& g, int cur, int u, int v, int a_rem, int b_len, const Bitset<W>& allowed, int p1, bool check_sym) {
    if (a_rem == 1) {
        if (!g.adj[cur].test(v)) return false;
        // Now check path from v to u of length b_len in allowed (with u,v excluded, and cur's neighbors excluded).
        // Note: allowed ALREADY excludes N[p_0..p_{a-2}]. We must exclude N[cur] as well!
        // WAIT! For p_0 = u: we did NOT exclude N[u] from allowed for Q, because q_{b-1} MUST be in N(u)!
        // Let's handle N[u] carefully: `allowed` passed into del_sat_dfs excludes N[p_1..p_{d-1}] and {p_0..p_{d-1}, v}.
        // It does NOT exclude N[u] or N[v].
        // Wait: in the P-path, p_2..p_{a-1} MUST NOT be adjacent to u! We enforce that when choosing next vertex on P!
        Bitset<W> q_allowed = allowed.andnot(g.adj[cur]);
        q_allowed.reset(cur);
        // If check_sym (a == b == k/2), we don't strictly need to filter q_1 > p1, though it's safe if we do.
        (void)p1; (void)check_sym;
        return has_induced_path(g, v, u, b_len, q_allowed);
    }

    // Need a_rem >= 2 edges left on P to reach v.
    // Next vertex `x` must be in adj[cur] & allowed, NOT adjacent to u (since we are past p_1), and if a_rem > 2, NOT adjacent to v.
    Bitset<W> cands = g.adj[cur] & allowed;
    if (p1 >= 0) cands = cands.andnot(g.adj[u]);
    if (a_rem > 2) cands = cands.andnot(g.adj[v]);
    if (cands.none()) return false;

    // For next step on P: exclude N[cur] (only if cur != u! Because q_{b-1} needs to be adjacent to u!).
    Bitset<W> next_allowed = (cur == u) ? allowed : allowed.andnot(g.adj[cur]);
    next_allowed.reset(cur);

    // Quick reachability check on P if a_rem >= 4? Wait: Q can't use N[p_1..cur], while P just needs to reach v without hitting u's neighbors.
    // Usually a <= 6 (for C_12, t = 6), so small degrees make this fast without heavy BFS overhead.
    for (int i = 0; i < W; ++i) {
        uint64_t x = cands.w[i];
        while (x) {
            int nxt = (i << 6) + std::countr_zero(x);
            int np1 = (p1 < 0) ? nxt : p1;
            Bitset<W> na = next_allowed;
            na.reset(nxt);
            if (del_sat_dfs(g, nxt, u, v, a_rem - 1, b_len, na, np1, check_sym)) return true;
            x &= x - 1;
        }
    }
    return false;
}

// Exact check: does G - uv (for edge uv) contain an induced C_k (k >= 4) containing both u and v?
// Since G is C_k-free, this is exact for del-sat on edge uv.
template <int W>
inline bool del_edge_creates_ck(Graph<W>& g, int u, int v, int k) {
    // Temporarily remove edge uv
    bool had = g.has_edge(u, v);
    if (had) g.remove_edge(u, v);

    Bitset<W> base = g.all_mask();
    base.reset(u);
    base.reset(v);

    bool found = false;
    int half = k / 2;
    // Try split lengths a + b = k with 2 <= a <= b.
    for (int a = 2; a <= half && !found; ++a) {
        int b = k - a;
        if (a == 2) {
            // Fast path: pick common neighbor w of u and v
            Bitset<W> cn = g.adj[u] & g.adj[v];
            for (int i = 0; i < W && !found; ++i) {
                uint64_t x = cn.w[i];
                while (x) {
                    int w = (i << 6) + std::countr_zero(x);
                    Bitset<W> q_allowed = base.andnot(g.adj[w]);
                    q_allowed.reset(w);
                    if (has_induced_path(g, v, u, b, q_allowed)) {
                        found = true;
                        break;
                    }
                    x &= x - 1;
                }
            }
        } else {
            // General a >= 3
            found = del_sat_dfs(g, u, u, v, a, b, base, -1, a == b);
        }
    }

    if (had) g.add_edge(u, v);
    return found;
}

// Const overload (makes a copy only if edge is present? Actually non-mutating version avoids copying Graph<W>)
template <int W>
inline bool del_edge_creates_ck_const(const Graph<W>& g, int u, int v, int k) {
    Graph<W> copy = g;
    return del_edge_creates_ck(copy, u, v, k);
}

// Exact check: does G contain an induced C_k passing through vertex `u` using ONLY vertices in `allowed` (plus `u`)?
template <int W>
inline bool has_induced_ck_through_vertex(const Graph<W>& g, int u, int k, const Bitset<W>& allowed_in) {
    Bitset<W> nbr = g.adj[u] & allowed_in;
    int deg = nbr.count();
    if (deg < 2) return false;
    std::array<int, Graph<W>::MAX_N> list{};
    int cnt = 0;
    nbr.for_each([&](int v) { list[cnt++] = v; });

    Bitset<W> allowed = allowed_in.andnot(g.adj[u]);
    allowed.reset(u);
    if (allowed.count() < k - 3) return false;

    for (int i = 0; i < cnt; ++i) {
        int v1 = list[i];
        for (int j = i + 1; j < cnt; ++j) {
            int v2 = list[j];
            if (g.adj[v1].test(v2)) continue;
            if (has_induced_path(g, v1, v2, k - 2, allowed)) return true;
        }
    }
    return false;
}

// Exact check: is G C_k-free?
template <int W>
inline bool has_induced_ck_full(const Graph<W>& g, int k) {
    for (int u = 0; u <= g.n - k; ++u) {
        Bitset<W> allowed = Bitset<W>::gt_mask(u, g.n);
        if (has_induced_ck_through_vertex(g, u, k, allowed)) return true;
    }
    return false;
}

// Exact check for vertex-transitive graphs: only needs vertex 0.
template <int W>
inline bool has_induced_ck_vt(const Graph<W>& g, int k) {
    return has_induced_ck_through_vertex(g, 0, k, g.all_mask());
}

struct CheckResult {
    bool free = false;
    int add_fail = 0;
    int add_total = 0;
    int del_fail = 0;
    int del_total = 0;
    bool is_indsat() const { return free && add_fail == 0 && del_fail == 0; }
};

// Fast exact check assuming G is vertex-transitive!
// Only checks induced C_k through vertex 0, and edges/non-edges incident to vertex 0.
// If `early_exit` is true, stops as soon as any failure is found.
template <int W>
inline CheckResult check_vt(Graph<W>& g, int k, bool early_exit = true) {
    CheckResult r;
    if (has_induced_ck_vt(g, k)) {
        r.free = false;
        if (early_exit) return r;
    } else {
        r.free = true;
    }

    // Check pairs (0, v) for v = 1..n-1
    for (int v = 1; v < g.n; ++v) {
        if (g.has_edge(0, v)) {
            r.del_total++;
            if (!del_edge_creates_ck(g, 0, v, k)) {
                r.del_fail++;
                if (early_exit) return r;
            }
        } else {
            r.add_total++;
            if (!add_edge_creates_ck(g, 0, v, k)) {
                r.add_fail++;
                if (early_exit) return r;
            }
        }
    }
    return r;
}

// Even faster check for circulants C_n(S):
// Wait: in a circulant, (0, d) and (0, n-d) are equivalent via reflection x -> -x!
// So we only check d = 1 .. n/2!
template <int W>
inline CheckResult check_circulant(Graph<W>& g, int k, bool early_exit = true) {
    CheckResult r;
    if (has_induced_ck_vt(g, k)) {
        r.free = false;
        if (early_exit) return r;
    } else {
        r.free = true;
    }

    int half = g.n / 2;
    for (int d = 1; d <= half; ++d) {
        if (g.has_edge(0, d)) {
            r.del_total++;
            if (!del_edge_creates_ck(g, 0, d, k)) {
                r.del_fail++;
                if (early_exit) return r;
            }
        } else {
            r.add_total++;
            if (!add_edge_creates_ck(g, 0, d, k)) {
                r.add_fail++;
                if (early_exit) return r;
            }
        }
    }
    return r;
}

// Check full (arbitrary, non-symmetric) graph.
template <int W>
inline CheckResult check_full(Graph<W>& g, int k, bool early_exit = true) {
    CheckResult r;
    if (has_induced_ck_full(g, k)) {
        r.free = false;
        if (early_exit) return r;
    } else {
        r.free = true;
    }

    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) {
                r.del_total++;
                if (!del_edge_creates_ck(g, u, v, k)) {
                    r.del_fail++;
                    if (early_exit) return r;
                }
            } else {
                r.add_total++;
                if (!add_edge_creates_ck(g, u, v, k)) {
                    r.add_fail++;
                    if (early_exit) return r;
                }
            }
        }
    }
    return r;
}

// Check a graph with a known list of representative pairs (orbit reps of vertices, edges, non-edges).
template <int W>
inline CheckResult check_orbits(
    Graph<W>& g, int k,
    const std::vector<int>& v_reps,
    const std::vector<std::pair<int,int>>& e_reps,
    const std::vector<std::pair<int,int>>& ne_reps,
    bool early_exit = true)
{
    CheckResult r;
    r.free = true;
    for (int u : v_reps) {
        if (has_induced_ck_through_vertex(g, u, k, g.all_mask())) {
            r.free = false;
            if (early_exit) return r;
            break;
        }
    }
    for (auto [u, v] : e_reps) {
        r.del_total++;
        if (!del_edge_creates_ck(g, u, v, k)) {
            r.del_fail++;
            if (early_exit) return r;
        }
    }
    for (auto [u, v] : ne_reps) {
        r.add_total++;
        if (!add_edge_creates_ck(g, u, v, k)) {
            r.add_fail++;
            if (early_exit) return r;
        }
    }
    return r;
}

// Diameter check (cheap necessary filter for add-sat: diam <= k - 1).
template <int W>
inline bool diameter_le(const Graph<W>& g, int max_d, int src = 0) {
    Bitset<W> vis;
    vis.set(src);
    Bitset<W> front = vis;
    int reached = 1;
    for (int d = 0; d < max_d; ++d) {
        Bitset<W> next;
        for (int i = 0; i < W; ++i) {
            uint64_t x = front.w[i];
            while (x) {
                int b = std::countr_zero(x);
                next |= g.adj[(i << 6) + b];
                x &= x - 1;
            }
        }
        front = next.andnot(vis);
        if (front.none()) break;
        vis |= front;
        reached = vis.count();
        if (reached == g.n) return true;
    }
    return reached == g.n;
}

// Fast exact check: is G bipartite? (A C_{2t}-indsat graph can NEVER be bipartite!)
template <int W>
inline bool is_bipartite(const Graph<W>& g) {
    std::array<int8_t, Graph<W>::MAX_N> col{};
    col.fill(-1);
    std::array<int, Graph<W>::MAX_N> q{};
    for (int s = 0; s < g.n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0;
        int head = 0, tail = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            int8_t nc = 1 - col[u];
            bool bad = false;
            g.adj[u].for_each([&](int v) {
                if (col[v] == -1) {
                    col[v] = nc;
                    q[tail++] = v;
                } else if (col[v] != nc) {
                    bad = true;
                }
            });
            if (bad) return false;
        }
    }
    return true;
}

} // namespace indsat
