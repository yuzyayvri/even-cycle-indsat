#include "bitset_graph.hpp"
#include "families.hpp"

#include <atomic>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace indsat;

// Find and return an explicit induced path of `rem` edges from cur to target in allowed.
template <int W>
bool find_induced_path_dfs(const Graph<W>& g, int cur, int target, int rem,
                           const Bitset<W>& allowed, std::vector<int>& path) {
    if (rem == 1) {
        if (g.adj[cur].test(target)) {
            path.push_back(target);
            return true;
        }
        return false;
    }
    if (rem == 2) {
        Bitset<W> mid = (g.adj[cur] & g.adj[target]) & allowed;
        if (mid.any()) {
            path.push_back(mid.first());
            path.push_back(target);
            return true;
        }
        return false;
    }
    if (rem == 3) {
        Bitset<W> t_nbr = g.adj[target] & allowed.andnot(g.adj[cur]);
        if (t_nbr.none()) return false;
        Bitset<W> cands = g.adj[cur] & allowed.andnot(g.adj[target]);
        int found_x = -1, found_y = -1;
        cands.for_each([&](int v) {
            if (found_x >= 0) return;
            Bitset<W> ys = g.adj[v] & t_nbr;
            if (ys.any()) { found_x = v; found_y = ys.first(); }
        });
        if (found_x >= 0) {
            path.push_back(found_x);
            path.push_back(found_y);
            path.push_back(target);
            return true;
        }
        return false;
    }
    if (!can_reach_induced(g, cur, target, rem, allowed)) return false;

    Bitset<W> next_allowed = allowed.andnot(g.adj[cur]);
    Bitset<W> cands = g.adj[cur] & allowed.andnot(g.adj[target]);
    bool ok = false;
    cands.for_each([&](int v) {
        if (ok) return;
        path.push_back(v);
        if (find_induced_path_dfs(g, v, target, rem - 1, next_allowed, path)) {
            ok = true;
        } else {
            path.pop_back();
        }
    });
    return ok;
}

template <int W>
std::vector<int> find_induced_path(const Graph<W>& g, int u, int v, int rem, Bitset<W> allowed) {
    if (g.adj[u].test(v)) return {};
    allowed.reset(u);
    allowed.reset(v);
    std::vector<int> path = {u};
    if (find_induced_path_dfs(g, u, v, rem, allowed, path)) return path;
    return {};
}

// Verify an induced path strictly (sanity check!)
template <int W>
bool verify_path(const Graph<W>& g, const std::vector<int>& p, int expected_len) {
    if ((int)p.size() != expected_len + 1) return false;
    for (size_t i = 0; i < p.size(); ++i) {
        for (size_t j = i + 1; j < p.size(); ++j) {
            if (p[i] == p[j]) return false;
            bool adj = g.has_edge(p[i], p[j]);
            if ((j == i + 1) != adj) return false;
        }
    }
    return true;
}

// Parallel free check for vertex-transitive Gamma_d: splits depth-2 frontier across OpenMP threads!
// If found, writes an explicit witness C_k into `witness_out`.
template <int W>
bool check_free_vt_parallel(const Graph<W>& g, int k, std::vector<int>& witness_out) {
    // Only need vertex 0 = (0,0).
    // Up to reflection j -> -j, pairs of neighbors of 0 are:
    // N(0) = {(0,1), (0,3d-1), (1,0), (1,d), (1,2d)}.
    int n = g.n;
    int m = n / 2; // 3d
    int d = m / 3;
    std::vector<std::pair<int,int>> pairs = {
        {1, m - 1},         // (0,1) and (0,-1)
        {1, m},             // (0,1) and (1,0)
        {1, m + d},         // (0,1) and (1,d)
        {1, m + 2 * d},     // (0,1) and (1,2d)
        {m, m + d},         // (1,0) and (1,d)
        {m + d, m + 2 * d}, // (1,d) and (1,2d)
    };
    Bitset<W> base_allowed = g.all_mask().andnot(g.adj[0]);
    base_allowed.reset(0);

    // Build work items at depth 2 from v1 (so p = [0, v1, x1, x2, ..., v2])
    struct Task { int v1, v2, x1, x2; Bitset<W> allowed; };
    std::vector<Task> tasks;
    for (auto [v1, v2] : pairs) {
        if (g.has_edge(v1, v2)) continue;
        Bitset<W> a1 = base_allowed.andnot(g.adj[v2]);
        Bitset<W> c1 = g.adj[v1] & a1;
        Bitset<W> al1 = base_allowed.andnot(g.adj[v1]);
        al1.reset(v1);
        c1.for_each([&](int x1) {
            Bitset<W> al2 = al1.andnot(g.adj[x1]);
            al2.reset(x1);
            Bitset<W> c2 = g.adj[x1] & al1.andnot(g.adj[v2]);
            c2.for_each([&](int x2) {
                tasks.push_back({v1, v2, x1, x2, al2});
            });
        });
    }

    std::atomic<bool> found{false};
    std::mutex mtx;
    int rem_after_x2 = k - 4; // edges left from x2 to v2

    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < tasks.size(); ++i) {
        if (found.load(std::memory_order_relaxed)) continue;
        const auto& tk = tasks[i];
        std::vector<int> sub = {tk.x2};
        if (find_induced_path_dfs(g, tk.x2, tk.v2, rem_after_x2, tk.allowed, sub)) {
            if (!found.exchange(true)) {
                std::lock_guard<std::mutex> lk(mtx);
                witness_out.clear();
                witness_out.push_back(0);
                witness_out.push_back(tk.v1);
                witness_out.push_back(tk.x1);
                for (int w : sub) witness_out.push_back(w);
            }
        }
    }
    return found.load();
}

template <int W>
void inspect_gamma_d(int d, bool dump_paths, bool run_free) {
    int m = 3 * d;
    int n = 2 * m;
    int k = 2 * d + 2;
    auto g = make_bicirculant<W>(m, {1}, {1}, {0, d, 2 * d});
    auto fmt = [m](int v) -> std::string {
        return "(" + std::to_string(v / m) + "," + std::to_string(v % m) + ")";
    };

    std::cout << "\n================ Gamma_" << d << " (n=" << n << ", k=C" << k << ", 5-reg, g=4) ================\n";

    // 1. Del-sat (3 reps: (0,1), (1,0), (1,d))
    int del_fail = 0;
    for (int v : {1, m, m + d}) {
        if (!del_edge_creates_ck(g, 0, v, k)) {
            del_fail++;
            std::cout << "  [DEL FAIL] (0,0)-" << fmt(v) << "\n";
        }
    }
    std::cout << "  del-sat: " << (3 - del_fail) << "/3 edge orbits PASS\n" << std::flush;

    // 2. Add-sat (all non-edge orbits from (0,0) up to reflection j -> -j)
    std::vector<int> ne_targets;
    for (int j = 2; j <= m / 2; ++j) ne_targets.push_back(j);
    for (int j = 1; j <= m / 2; ++j) if (j != d) ne_targets.push_back(m + j);

    int add_fail = 0;
    auto t0 = std::chrono::steady_clock::now();
    for (int v : ne_targets) {
        auto p = find_induced_path(g, 0, v, k - 1, g.all_mask());
        if (p.empty()) {
            add_fail++;
            std::cout << "  [ADD FAIL] (0,0) -- " << fmt(v) << "\n" << std::flush;
        } else {
            if (!verify_path(g, p, k - 1)) {
                std::cout << "  [BUG] invalid witness path for " << fmt(v) << "!\n";
                return;
            }
            if (dump_paths) {
                std::cout << "  ADD " << std::setw(6) << fmt(v) << " [mod d=" << (v%m)%d << " q=" << (v%m)/d << "]: ";
                for (size_t i = 0; i < p.size(); ++i) std::cout << (i ? "-" : "") << fmt(p[i]);
                std::cout << "\n";
            }
        }
    }
    double ms_add = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "  add-sat: " << (ne_targets.size() - add_fail) << "/" << ne_targets.size()
              << " non-edge orbits PASS (" << std::fixed << std::setprecision(2) << ms_add << " ms)\n" << std::flush;

    // 3. Free check (parallelized!)
    if (run_free) {
        auto tf = std::chrono::steady_clock::now();
        std::vector<int> cyc;
        bool has_ck = check_free_vt_parallel(g, k, cyc);
        double sec_f = std::chrono::duration<double>(std::chrono::steady_clock::now() - tf).count();
        if (has_ck) {
            std::cout << "  free: FAIL! Found induced C" << k << " (" << std::fixed << std::setprecision(2) << sec_f << " s): ";
            for (size_t i = 0; i < cyc.size(); ++i) std::cout << (i ? "-" : "") << fmt(cyc[i]);
            std::cout << "\n" << std::flush;
        } else {
            std::cout << "  free: PASS (C" << k << "-free! " << std::fixed << std::setprecision(2) << sec_f << " s)\n" << std::flush;
        }
    }
}

int main(int argc, char** argv) {
    bool dump = true;
    int d_max = 13;
    bool run_free = true;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--nodump") dump = false;
        else if (a == "--dmax" && i + 1 < argc) d_max = std::atoi(argv[++i]);
        else if (a == "--nofree") run_free = false;
    }
    for (int d = 5; d <= d_max; d += 2) {
        if (6 * d <= 64) inspect_gamma_d<1>(d, dump && d <= 11, run_free && d <= 13);
        else inspect_gamma_d<2>(d, dump && d <= 13, run_free && d <= 13);
    }
    return 0;
}
