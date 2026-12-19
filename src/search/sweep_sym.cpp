#include "bitset_graph.hpp"
#include "families.hpp"

#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace indsat;

namespace fs = std::filesystem;

static std::mutex g_io_mtx;
static std::atomic<uint64_t> g_tested{0};
static std::atomic<uint64_t> g_skipped{0};
static std::atomic<uint64_t> g_hits{0};
static std::string g_out_dir = "data/candidates";

struct NearMiss {
    int score = 1e9;
    int add_fail = 0;
    int del_fail = 0;
    int n = 0;
    int m = 0;
    int deg_min = 0, deg_max = 0;
    std::string tag;
};
static NearMiss g_best_miss;

template <int W>
void record_hit_or_miss(Graph<W>& g, int k, const std::string& tag, const CheckResult& r_fast, bool verify_full = true) {
    if (r_fast.is_indsat()) {
        CheckResult rf = verify_full ? check_full(g, k, false) : r_fast;
        if (!rf.is_indsat()) {
            std::lock_guard<std::mutex> lk(g_io_mtx);
            std::cout << "[FALSE_POS_SYM] " << tag << " full=(free=" << rf.free
                      << " add_fail=" << rf.add_fail << "/" << rf.add_total
                      << " del_fail=" << rf.del_fail << "/" << rf.del_total << ")\n" << std::flush;
            return;
        }
        g_hits++;
        int dmin = g.n, dmax = 0;
        for (int i = 0; i < g.n; ++i) {
            int d = g.deg(i);
            dmin = std::min(dmin, d);
            dmax = std::max(dmax, d);
        }
        fs::create_directories(g_out_dir);
        std::string safe_tag = tag;
        for (char& c : safe_tag) {
            if (c == ' ' || c == '/' || c == ',' || c == '(' || c == ')' || c == ':' || c == '{' || c == '}' || c == '[' || c == ']') c = '_';
        }
        std::string path = g_out_dir + "/" + safe_tag + ".txt";
        std::ostringstream comment;
        comment << "C" << k << "-indsat candidate: " << tag
                << " n=" << g.n << " m=" << g.num_edges()
                << " deg=" << dmin << ".." << dmax
                << " full_check=PASS";
        g.save_edge_list(path, comment.str());
        std::lock_guard<std::mutex> lk(g_io_mtx);
        std::cout << "[HIT] C" << k << " " << tag
                  << " n=" << g.n << " m=" << g.num_edges()
                  << " deg=" << dmin << ".." << dmax
                  << " saved=" << path << "\n" << std::flush;
    } else if (r_fast.free && (r_fast.add_fail + r_fast.del_fail) > 0 && (r_fast.add_fail + r_fast.del_fail) <= 4) {
        int score = r_fast.add_fail + r_fast.del_fail;
        int dmin = g.n, dmax = 0;
        for (int i = 0; i < g.n; ++i) {
            int d = g.deg(i);
            dmin = std::min(dmin, d);
            dmax = std::max(dmax, d);
        }
        std::lock_guard<std::mutex> lk(g_io_mtx);
        if (score <= g_best_miss.score || score <= 2) {
            if (score < g_best_miss.score) {
                g_best_miss = {score, r_fast.add_fail, r_fast.del_fail, g.n, g.num_edges(), dmin, dmax, tag};
            }
            if (score <= 2) {
                std::cout << "[NEAR] C" << k << " " << tag
                          << " n=" << g.n << " m=" << g.num_edges()
                          << " deg=" << dmin << ".." << dmax
                          << " add_fail=" << r_fast.add_fail << "/" << r_fast.add_total
                          << " del_fail=" << r_fast.del_fail << "/" << r_fast.del_total << "\n" << std::flush;
            }
        }
    }
}

// ---------- Self Test ----------
int run_selftest() {
    std::cout << "=== Self-test ===\n";
    int ok = 0, fail = 0;
    auto expect = [&](const std::string& name, bool cond) {
        std::cout << (cond ? "[PASS] " : "[FAIL] ") << name << "\n";
        if (cond) ++ok; else ++fail;
    };

    {
        auto g = make_icosahedron<1>();
        auto r1 = check_vt(g, 4, false);
        auto r2 = check_full(g, 4, false);
        expect("Icosahedron C4 vt", r1.is_indsat());
        expect("Icosahedron C4 full", r2.is_indsat());
        g.add_edge(0, 11);
        expect("Icosahedron+edge C4 fails", !check_full(g, 4, true).is_indsat());
        g.remove_edge(0, 11);
        g.remove_edge(0, 1);
        expect("Icosahedron-edge C4 fails", !check_full(g, 4, true).is_indsat());
    }
    {
        auto g = make_torus<1>(5, 5);
        auto r1 = check_vt(g, 6, false);
        auto r2 = check_full(g, 6, false);
        expect("C5□C5 C6 vt", r1.is_indsat());
        expect("C5□C5 C6 full", r2.is_indsat());
        expect("C5□C5 C6 not bipartite", !is_bipartite(g));
    }
    {
        auto g = make_dodecahedron<1>();
        auto r1 = check_vt(g, 8, false);
        auto r2 = check_full(g, 8, false);
        expect("Dodecahedron C8 vt", r1.is_indsat());
        expect("Dodecahedron C8 full", r2.is_indsat());
        g.remove_edge(0, 1);
        expect("Dodecahedron-edge C8 fails", !check_full(g, 8, true).is_indsat());
    }
    for (int t : {2, 3, 4}) {
        int k = 2 * t + 1;
        auto g = make_line_k_ab<1>(t + 1, t + 1);
        auto r1 = check_vt(g, k, false);
        auto r2 = check_full(g, k, false);
        expect("L(K_" + std::to_string(t+1) + "," + std::to_string(t+1) + ") C" + std::to_string(k) + " vt", r1.is_indsat());
        expect("L(K_" + std::to_string(t+1) + "," + std::to_string(t+1) + ") C" + std::to_string(k) + " full", r2.is_indsat());
    }
    // Sanity check Choi's G_q for q = 3, 4, 5, 6 (C8, C10, C12, C14)
    for (int q : {3, 4, 5, 6}) {
        int k = 2 * q + 2;
        auto t0 = std::chrono::steady_clock::now();
        auto g = make_choi<1>(2 * q);
        auto rv = check_vt(g, k, false);
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        std::ostringstream oss;
        oss << "Choi G_" << q << " (n=" << g.n << ", m=" << g.num_edges() << ") C" << k
            << " vt free=" << rv.free << " add_fail=" << rv.add_fail << "/" << rv.add_total
            << " del_fail=" << rv.del_fail << "/" << rv.del_total
            << " (" << std::fixed << std::setprecision(2) << ms << " ms)";
        expect(oss.str(), rv.is_indsat());
        if (q <= 4) {
            auto t1 = std::chrono::steady_clock::now();
            auto rf = check_full(g, k, false);
            double msf = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t1).count();
            expect("Choi G_" + std::to_string(q) + " C" + std::to_string(k) + " full (" + std::to_string(msf) + " ms)", rf.is_indsat());
        }
    }
    std::cout << "Self-test result: " << ok << " passed, " << fail << " failed.\n";
    return fail == 0 ? 0 : 1;
}

// ---------- Benchmark ----------
void run_bench(int k) {
    std::cout << "=== Benchmark (C" << k << ") ===\n";
    auto g = make_choi<1>(k - 2); // q = k/2 - 1, m = 2q = k - 2
    int reps = 200;
    auto t0 = std::chrono::steady_clock::now();
    volatile int sink = 0;
    for (int i = 0; i < reps; ++i) {
        auto r = check_vt(g, k, false);
        sink += r.add_total + r.del_total;
    }
    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Choi G_" << (k/2 - 1) << " (n=" << g.n << "): check_vt(early_exit=false) = "
              << std::fixed << std::setprecision(3) << (ms / reps) << " ms/graph ("
              << (reps * 1000.0 / ms) << " graphs/sec/thread)\n";

    t0 = std::chrono::steady_clock::now();
    for (int i = 0; i < reps; ++i) {
        auto r = check_vt(g, k, true);
        sink += r.free;
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Choi G_" << (k/2 - 1) << " (n=" << g.n << "): check_vt(early_exit=true)  = "
              << std::fixed << std::setprecision(3) << (ms / reps) << " ms/graph\n";
    (void)sink;
}

// ---------- Enumerate subsets of fixed size ----------
template <typename Fn>
void for_each_subset_indices(int n, int r, int start, std::vector<int>& cur, Fn&& fn) {
    if ((int)cur.size() == r) {
        fn(cur);
        return;
    }
    int need = r - (int)cur.size();
    for (int i = start; i <= n - need; ++i) {
        cur.push_back(i);
        for_each_subset_indices(n, r, i + 1, cur, fn);
        cur.pop_back();
    }
}

// ---------- Circulants C_n(S) ----------
// Note: we can fix 1 in S whenever gcd(S, n) = 1? Wait: not all circulants have a unit in S,
// so sweeping all S of size r (r = 2, 3, 4) for n up to 64 is super fast and complete.
void sweep_circulants(int k, int nmin, int nmax, int rmin, int rmax) {
    std::cout << "[sweep] circulants C" << k << " n=" << nmin << ".." << nmax << " |S|=" << rmin << ".." << rmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    for (int n = nmin; n <= nmax; ++n) {
        if (n > 64) continue;
        int half = n / 2;
        for (int r = rmin; r <= rmax; ++r) {
            if (r > half) continue;
            // Generate all subsets of size r from {1..half}
            std::vector<std::vector<int>> subs;
            std::vector<int> cur;
            // Cap memory if huge (only materialize if C(half, r) <= 2e6)
            double est = 1.0;
            for (int i = 0; i < r; ++i) est = est * (half - i) / (i + 1);
            if (est > 2.5e6) {
                // Only include 1 in S (covers all circulants with a generator coprime to n up to automorphism)
                if (r >= 2) {
                    std::vector<int> cur2 = {1};
                    for_each_subset_indices(half, r, 2, cur2, [&](const std::vector<int>& s) {
                        subs.push_back(s);
                    });
                }
            } else {
                for_each_subset_indices(half, r, 1, cur, [&](const std::vector<int>& s) {
                    subs.push_back(s);
                });
            }

            size_t total = subs.size();
            #pragma omp parallel for schedule(dynamic, 256)
            for (size_t idx = 0; idx < total; ++idx) {
                const auto& s = subs[idx];
                // Quick gcd check for connectivity
                int gval = n;
                for (int d : s) gval = std::gcd(gval, d);
                if (gval != 1) { g_skipped++; continue; }

                auto g = make_circulant<1>(n, s);
                // Quick necessary filters: not bipartite, diam <= k-1
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) { g_skipped++; continue; }
                g_tested++;
                auto res = check_circulant(g, k, true);
                if (res.is_indsat()) {
                    auto rf = check_circulant(g, k, false);
                    std::ostringstream tag;
                    tag << "circ_C" << k << "_n" << n << "_S";
                    for (size_t i = 0; i < s.size(); ++i) tag << (i ? "-" : "") << s[i];
                    record_hit_or_miss(g, k, tag.str(), rf, true);
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] circulants C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- Generalized Petersen GP(n, r), I-graphs, Rose window ----------
void sweep_gp_igraph_rose(int k, int nmin, int nmax) {
    std::cout << "[sweep] GP/I-graph/RoseWindow C" << k << " n=" << nmin << ".." << nmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    // 1. GP(n, r): 2n vertices, cubic
    #pragma omp parallel for schedule(dynamic, 4)
    for (int n = nmin; n <= nmax; ++n) {
        if (2 * n > 64) continue;
        for (int r = 1; r < n / 2; ++r) {
            auto g = make_gp<1>(n, r);
            if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) { g_skipped++; continue; }
            // Check 2 vertex orbits (0 and n)
            std::vector<int> vreps = {0, n};
            std::vector<std::pair<int,int>> ereps = {{0, 1}, {0, n}, {n, n + r}};
            std::vector<std::pair<int,int>> nereps;
            for (int d = 2; d <= n / 2; ++d) nereps.push_back({0, d});
            for (int d = 1; d <= n / 2; ++d) nereps.push_back({0, n + d});
            for (int d = 1; d <= n / 2; ++d) if (d != r && d != n - r) nereps.push_back({n, n + d});
            g_tested++;
            auto res = check_orbits(g, k, vreps, ereps, nereps, true);
            if (res.is_indsat()) {
                std::ostringstream tag;
                tag << "GP_C" << k << "_" << n << "_" << r;
                record_hit_or_miss(g, k, tag.str(), res, true);
            }
        }
    }

    // 2. Rose window R_n(a, r): 2n vertices, 4-regular
    #pragma omp parallel for schedule(dynamic, 2)
    for (int n = nmin; n <= nmax; ++n) {
        if (2 * n > 64) continue;
        for (int a = 1; a <= n / 2; ++a) {
            for (int r = 1; r < n; ++r) {
                auto g = make_rose_window<1>(n, a, r);
                if (std::gcd(n, std::gcd(a, r)) != 1) { g_skipped++; continue; }
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) { g_skipped++; continue; }
                std::vector<int> vreps = {0, n};
                std::vector<std::pair<int,int>> ereps = {{0, 1}, {0, n}, {0, n + r}, {n, n + a}};
                std::vector<std::pair<int,int>> nereps;
                for (int d = 2; d <= n / 2; ++d) nereps.push_back({0, d});
                for (int d = 0; d < n; ++d) if (d != 0 && d != r) nereps.push_back({0, n + d});
                for (int d = 1; d <= n / 2; ++d) if (d != a && d != n - a) nereps.push_back({n, n + d});
                g_tested++;
                auto res = check_orbits(g, k, vreps, ereps, nereps, true);
                if (res.is_indsat()) {
                    std::ostringstream tag;
                    tag << "RW_C" << k << "_" << n << "_" << a << "_" << r;
                    record_hit_or_miss(g, k, tag.str(), res, true);
                }
            }
        }
    }

    // 3. I-graphs I(n, j, r): 2n vertices, 3-regular (only when gcd(n,j,r)=1 and j,r coprime to n not needed if connected)
    #pragma omp parallel for schedule(dynamic, 2)
    for (int n = nmin; n <= nmax; ++n) {
        if (2 * n > 64) continue;
        for (int j = 2; j <= n / 2; ++j) {
            if (std::gcd(n, j) == 1) continue; // isomorphic to GP(n, r')
            for (int r = j; r <= n / 2; ++r) {
                if (std::gcd(n, std::gcd(j, r)) != 1) continue;
                auto g = make_igraph<1>(n, j, r);
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) { g_skipped++; continue; }
                std::vector<int> vreps = {0, n};
                std::vector<std::pair<int,int>> ereps = {{0, j}, {0, n}, {n, n + r}};
                std::vector<std::pair<int,int>> nereps;
                for (int d = 1; d <= n / 2; ++d) if (d != j && d != n - j) nereps.push_back({0, d});
                for (int d = 1; d < n; ++d) nereps.push_back({0, n + d});
                for (int d = 1; d <= n / 2; ++d) if (d != r && d != n - r) nereps.push_back({n, n + d});
                g_tested++;
                auto res = check_orbits(g, k, vreps, ereps, nereps, true);
                if (res.is_indsat()) {
                    std::ostringstream tag;
                    tag << "IG_C" << k << "_" << n << "_" << j << "_" << r;
                    record_hit_or_miss(g, k, tag.str(), res, true);
                }
            }
        }
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] GP/I/RW C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- Cayley graphs on Z_a x Z_b ----------
void sweep_cayley_zaxzb(int k, int nmax, int dmin, int dmax) {
    std::cout << "[sweep] Cayley(Z_a x Z_b) C" << k << " n<=" << nmax << " deg=" << dmin << ".." << dmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    for (int a = 2; a * a <= nmax; ++a) {
        for (int b = a; a * b <= nmax; ++b) {
            int n = a * b;
            // List canonical inverse pairs {g, -g} in Z_a x Z_b \ {(0,0)}
            std::vector<std::pair<int,int>> pairs;
            std::vector<bool> is_inv;
            for (int x = 0; x < a; ++x) {
                for (int y = 0; y < b; ++y) {
                    if (x == 0 && y == 0) continue;
                    int nx = (a - x) % a, ny = (b - y) % b;
                    if (x > nx || (x == nx && y > ny)) continue;
                    pairs.push_back({x, y});
                    is_inv.push_back(x == nx && y == ny);
                }
            }
            int P = (int)pairs.size();
            // Build generator subsets whose total degree is in [dmin, dmax]
            // Typically pick 2 or 3 pairs (deg 3..6)
            std::vector<std::vector<int>> chosen_list;
            std::function<void(int, int, std::vector<int>&)> dfs = [&](int idx, int deg, std::vector<int>& cur) {
                if (deg >= dmin && deg <= dmax) {
                    chosen_list.push_back(cur);
                }
                if (deg >= dmax || idx >= P) return;
                if (chosen_list.size() > 1500000) return; // cap per (a,b)
                for (int i = idx; i < P; ++i) {
                    int add = is_inv[i] ? 1 : 2;
                    if (deg + add <= dmax) {
                        cur.push_back(i);
                        dfs(i + 1, deg + add, cur);
                        cur.pop_back();
                        if (chosen_list.size() > 1500000) return;
                    }
                }
            };
            std::vector<int> cur;
            dfs(0, 0, cur);

            size_t total = chosen_list.size();
            #pragma omp parallel for schedule(dynamic, 128)
            for (size_t idx = 0; idx < total; ++idx) {
                std::vector<std::pair<int,int>> gens;
                for (int p : chosen_list[idx]) gens.push_back(pairs[p]);
                auto g = make_cayley_zaxzb<1>(a, b, gens);
                // Must be connected (checked by diameter_le) and non-bipartite
                if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) { g_skipped++; continue; }
                g_tested++;
                auto res = check_vt(g, k, true);
                if (res.is_indsat()) {
                    auto rf = check_vt(g, k, false);
                    std::ostringstream tag;
                    tag << "Z" << a << "xZ" << b << "_C" << k << "_";
                    for (auto [gx, gy] : gens) tag << gx << "." << gy << "_";
                    record_hit_or_miss(g, k, tag.str(), rf, true);
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] Cayley(Z_a x Z_b) C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- Cayley graphs on Dihedral group D_n ----------
void sweep_cayley_dn(int k, int nmin, int nmax, int dmin, int dmax) {
    std::cout << "[sweep] Cayley(D_n) C" << k << " n=" << nmin << ".." << nmax << " (2n vtx) deg=" << dmin << ".." << dmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    for (int n = nmin; n <= nmax; ++n) {
        if (2 * n > 64) continue;
        // Rotations r^d: d in 1..n/2 (order 2 if 2d==n, else pair {r^d, r^{-d}})
        // Reflections sr^j: j in 0..n-1 (all order 2!). By automorphism of D_n we can fix sr^0 in sr_gens!
        //Wait: any generating set of D_n must contain at least one reflection (else disconnected).
        std::vector<std::tuple<std::vector<int>, std::vector<int>>> configs;
        auto add_configs = [&](const std::vector<int>& rgs, int rdeg) {
            int rem_min = std::max(1, dmin - rdeg);
            int rem_max = dmax - rdeg;
            if (rem_max < 1) return;
            for (int sr_cnt = rem_min; sr_cnt <= rem_max; ++sr_cnt) {
                if (sr_cnt == 1) {
                    if (!rgs.empty()) configs.push_back({rgs, {0}});
                } else if (sr_cnt == 2) {
                    for (int j = 1; j < n; ++j) configs.push_back({rgs, {0, j}});
                } else if (sr_cnt == 3) {
                    for (int j1 = 1; j1 < n; ++j1)
                        for (int j2 = j1 + 1; j2 < n; ++j2)
                            configs.push_back({rgs, {0, j1, j2}});
                } else if (sr_cnt == 4) {
                    for (int j1 = 1; j1 < n; ++j1)
                        for (int j2 = j1 + 1; j2 < n; ++j2)
                            for (int j3 = j2 + 1; j3 < n; ++j3)
                                configs.push_back({rgs, {0, j1, j2, j3}});
                }
            }
        };

        // 0 rotations
        add_configs({}, 0);
        // 1 rotation pair/involution
        for (int d = 1; d <= n / 2; ++d) {
            int deg = (2 * d == n) ? 1 : 2;
            add_configs({d}, deg);
        }
        // 2 rotation pairs/involutions (only if deg <= dmax)
        for (int d1 = 1; d1 <= n / 2; ++d1) {
            int deg1 = (2 * d1 == n) ? 1 : 2;
            for (int d2 = d1 + 1; d2 <= n / 2; ++d2) {
                int deg2 = (2 * d2 == n) ? 1 : 2;
                if (deg1 + deg2 + 1 <= dmax) add_configs({d1, d2}, deg1 + deg2);
            }
        }

        size_t total = configs.size();
        #pragma omp parallel for schedule(dynamic, 128)
        for (size_t idx = 0; idx < total; ++idx) {
            const auto& [rgs, srgs] = configs[idx];
            auto g = make_cayley_dn<1>(n, rgs, srgs);
            if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) { g_skipped++; continue; }
            g_tested++;
            auto res = check_vt(g, k, true);
            if (res.is_indsat()) {
                auto rf = check_vt(g, k, false);
                std::ostringstream tag;
                tag << "D" << n << "_C" << k << "_r";
                for (int d : rgs) tag << d << ".";
                tag << "_s";
                for (int j : srgs) tag << j << ".";
                record_hit_or_miss(g, k, tag.str(), rf, true);
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] Cayley(D_n) C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- Generalized Choi & Block-Ring graphs BR(m, s, intra, inter) ----------
void sweep_choi_variants(int k, int mmin, int mmax) {
    std::cout << "[sweep] Choi twists C" << k << " m=" << mmin << ".." << mmax << "\n";
    for (int m = mmin; m <= mmax; ++m) {
        if (4 * m > 64) continue;
        for (int tw = 0; tw < 8; ++tw) {
            auto g = make_choi<1>(m, tw);
            if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) continue;
            g_tested++;
            auto res = check_full(g, k, false);
            if (res.is_indsat() || (res.free && res.add_fail + res.del_fail <= 4)) {
                std::ostringstream tag;
                tag << "choi_C" << k << "_m" << m << "_tw" << tw;
                record_hit_or_miss(g, k, tag.str(), res, false);
            }
        }
    }
}

void sweep_block_ring(int k, int s, int mmin, int mmax, int dmin, int dmax) {
    std::cout << "[sweep] BlockRing BR(m, s=" << s << ") C" << k << " m=" << mmin << ".." << mmax
              << " deg=" << dmin << ".." << dmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    int n_intra_pairs = s * (s - 1) / 2;
    int n_inter_pairs = s * s;

    // Collect valid (intra_mask, inter_mask) pairs whose induced graph is regular (or bounded degree in [dmin, dmax])
    // For s=2: 2^1 * 2^4 = 32 pairs!
    // For s=3: 2^3 * 2^9 = 4096 pairs!
    // For s=4: 2^6 * 2^16 = 4M pairs — filter to regular graphs in [dmin, dmax] with symmetric/clean structure!
    struct Config {
        uint32_t intra;
        uint32_t inter;
    };
    std::vector<Config> configs;

    auto is_regular_in_range = [&](uint32_t intra, uint32_t inter, int& deg_out) -> bool {
        int deg[8] = {};
        int bit = 0;
        for (int u = 0; u < s; ++u) {
            for (int v = u + 1; v < s; ++v) {
                if ((intra >> bit) & 1U) { deg[u]++; deg[v]++; }
                ++bit;
            }
        }
        int in_deg[8] = {}, out_deg[8] = {};
        for (int u = 0; u < s; ++u) {
            for (int v = 0; v < s; ++v) {
                if ((inter >> (u * s + v)) & 1U) { out_deg[u]++; in_deg[v]++; }
            }
        }
        int d0 = deg[0] + out_deg[0] + in_deg[0];
        if (d0 < dmin || d0 > dmax) return false;
        for (int u = 0; u < s; ++u) {
            if (out_deg[u] == 0 && in_deg[u] == 0) return false; // isolated from ring!
            if (deg[u] + out_deg[u] + in_deg[u] != d0) return false;
        }
        deg_out = d0;
        return true;
    };

    if (s <= 3) {
        uint32_t max_intra = 1U << n_intra_pairs;
        uint32_t max_inter = 1U << n_inter_pairs;
        for (uint32_t intra = 0; intra < max_intra; ++intra) {
            for (uint32_t inter = 1; inter < max_inter; ++inter) {
                int d = 0;
                if (is_regular_in_range(intra, inter, d)) {
                    configs.push_back({intra, inter});
                }
            }
        }
    } else if (s == 4) {
        // Canonical list of all 11 non-isomorphic graphs on 4 vertices
        // Pair order: (0,1)=0, (0,2)=1, (0,3)=2, (1,2)=3, (1,3)=4, (2,3)=5
        // Plus all 2K2 pairings and K2 orientations for max coverage with any inter_mask!
        std::vector<uint32_t> canon_intra = {
            0b000000, // empty
            0b000001, // K2: (0,1)
            0b000010, // K2: (0,2)
            0b100001, // 2K2: (0,1),(2,3)
            0b010010, // 2K2: (0,2),(1,3)
            0b001100, // 2K2: (0,3),(1,2)
            0b000011, // P3: (0,1),(0,2)
            0b001011, // K3: (0,1),(0,2),(1,2)
            0b000111, // K1,3: (0,1),(0,2),(0,3)
            0b010011, // P4: (0,1),(0,2),(1,3)
            0b100101, // P4: (0,1),(0,3),(2,3)
            0b101101, // C4: (0,1),(0,3),(1,2),(2,3)
            0b011110, // C4: (0,2),(0,3),(1,2),(1,3)
            0b011101, // diamond: K4 - (2,3)
            0b101111, // paw: K3 + pendant (2,3)
            0b111111, // K4
        };
        std::sort(canon_intra.begin(), canon_intra.end());
        canon_intra.erase(std::unique(canon_intra.begin(), canon_intra.end()), canon_intra.end());
        // Actually iterate all 64 intra masks? Let's filter inter masks to have uniform out-degree <= 3 and uniform in-degree <= 3 first!
        //Wait: there are 2^16 = 65536 inter masks. Filtering to regular bipartite (out_deg[u] == c && in_deg[v] == c):
        // c=1: 24 masks; c=2: 90 masks; c=3: 24 masks! ONLY 138 regular bipartite inter-masks!
        // Including non-uniform (e.g. out_deg+in_deg constant with intra compensating): still small!
        std::vector<uint32_t> inter_cands;
        for (uint32_t inter = 1; inter < (1U << 16); ++inter) {
            int out_d[4] = {}, in_d[4] = {};
            int tot = 0;
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((inter >> (u * 4 + v)) & 1U) { out_d[u]++; in_d[v]++; tot++; }
            // Keep if every vertex has total inter-deg in [1, dmax] and max-min <= 1 (or regular bipartite)
            int mn = 99, mx = 0;
            bool ok = true;
            for (int u = 0; u < 4; ++u) {
                int td = out_d[u] + in_d[u];
                if (td == 0 || td > dmax) { ok = false; break; }
                mn = std::min(mn, td);
                mx = std::max(mx, td);
            }
            if (ok && mx - mn <= 1 && tot <= 2 * dmax) {
                // Check out_deg all equal & in_deg all equal (guaranteed regular for regular intra!)
                bool bireg = true;
                for (int u = 1; u < 4; ++u) {
                    if (out_d[u] != out_d[0] || in_d[u] != in_d[0]) bireg = false;
                }
                if (bireg || (tot <= 8)) inter_cands.push_back(inter);
            }
        }
        std::cout << "  (s=4: " << inter_cands.size() << " filtered inter masks)\n";
        for (uint32_t intra : canon_intra) {
            for (uint32_t inter : inter_cands) {
                int d = 0;
                if (is_regular_in_range(intra, inter, d)) {
                    configs.push_back({intra, inter});
                }
            }
        }
    }
    std::cout << "  (" << configs.size() << " regular (intra,inter) configs per m)\n";

    for (int m = mmin; m <= mmax; ++m) {
        if (m * s > 64) continue;
        size_t total = configs.size();
        #pragma omp parallel for schedule(dynamic, 64)
        for (size_t idx = 0; idx < total; ++idx) {
            auto [intra, inter] = configs[idx];
            auto g = make_block_ring<1>(m, s, intra, inter);
            if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) { g_skipped++; continue; }
            std::vector<int> vreps;
            std::vector<std::pair<int,int>> ereps, nereps;
            block_ring_reps(m, s, vreps, ereps, nereps, intra, inter);
            g_tested++;
            auto res = check_orbits(g, k, vreps, ereps, nereps, true);
            if (res.is_indsat()) {
                auto rf = check_orbits(g, k, vreps, ereps, nereps, false);
                std::ostringstream tag;
                tag << "BR_C" << k << "_m" << m << "_s" << s << "_H" << intra << "_F" << inter;
                record_hit_or_miss(g, k, tag.str(), rf, true);
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] BlockRing(s=" << s << ") C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- Products & Named Families ----------
void sweep_products_and_named(int k) {
    std::cout << "[sweep] Products & named families C" << k << "\n";
    auto test_vt = [&](Graph<1>& g, const std::string& tag) {
        if (g.n == 0 || g.n > 64) return;
        if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) return;
        g_tested++;
        auto r = check_vt(g, k, true);
        if (r.is_indsat()) {
            auto rf = check_vt(g, k, false);
            record_hit_or_miss(g, k, tag, rf, true);
        }
    };
    auto test_full = [&](Graph<1>& g, const std::string& tag) {
        if (g.n == 0 || g.n > 64) return;
        if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) return;
        g_tested++;
        auto r = check_full(g, k, true);
        if (r.is_indsat()) {
            auto rf = check_full(g, k, false);
            record_hit_or_miss(g, k, tag, rf, true);
        }
    };

    // C_a □ C_b
    for (int a = 3; a <= 12; ++a) {
        for (int b = a; a * b <= 64; ++b) {
            auto g = make_torus<1>(a, b);
            test_vt(g, "C" + std::to_string(a) + "boxC" + std::to_string(b));
        }
    }
    // C_a ⊠ C_b (strong product)
    for (int a = 3; a <= 10; ++a) {
        for (int b = a; a * b <= 64; ++b) {
            auto g = make_strong_product(make_cycle<1>(a), make_cycle<1>(b));
            test_vt(g, "C" + std::to_string(a) + "strongC" + std::to_string(b));
        }
    }
    // C_a × C_b (tensor product)
    for (int a = 3; a <= 10; ++a) {
        for (int b = a; a * b <= 64; ++b) {
            auto g = make_tensor_product(make_cycle<1>(a), make_cycle<1>(b));
            test_vt(g, "C" + std::to_string(a) + "tensorC" + std::to_string(b));
        }
    }
    // C_a □ K_b
    for (int a = 3; a <= 20; ++a) {
        for (int b = 2; b <= 6 && a * b <= 64; ++b) {
            auto g = make_cartesian_product(make_cycle<1>(a), make_complete<1>(b));
            test_vt(g, "C" + std::to_string(a) + "boxK" + std::to_string(b));
        }
    }
    // C_a □ P_b
    for (int a = 3; a <= 20; ++a) {
        for (int b = 2; b <= 6 && a * b <= 64; ++b) {
            auto g = make_cartesian_product(make_cycle<1>(a), make_path<1>(b));
            test_full(g, "C" + std::to_string(a) + "boxP" + std::to_string(b));
        }
    }
    // L(K_{a,b})
    for (int a = 2; a <= 8; ++a) {
        for (int b = a; a * b <= 64; ++b) {
            auto g = make_line_k_ab<1>(a, b);
            test_vt(g, "LK_" + std::to_string(a) + "_" + std::to_string(b));
        }
    }
    // L(K_r) and Kneser KG(r,2)
    for (int r = 4; r <= 11; ++r) {
        auto g1 = make_line_k_r<1>(r);
        test_vt(g1, "LKr_" + std::to_string(r));
        auto g2 = make_kneser_2<1>(r);
        test_vt(g2, "KG_" + std::to_string(r) + "_2");
    }
    // Johnson J(v,3)
    for (int v = 5; v <= 8; ++v) {
        auto g = make_johnson_3<1>(v);
        test_vt(g, "J_" + std::to_string(v) + "_3");
    }
    // Paley P(q)
    for (int q : {5, 13, 17, 29, 37, 41, 53, 61}) {
        auto g = make_paley<1>(q);
        test_vt(g, "Paley_" + std::to_string(q));
    }
    // Flower snarks J_m
    for (int m = 3; m <= 15; m += 2) {
        auto g = make_flower_snark<1>(m);
        test_full(g, "FlowerSnark_" + std::to_string(m));
    }
    // Cycle powers C_n^r
    for (int n = 5; n <= 64; ++n) {
        for (int r = 2; r <= 5 && 2 * r < n; ++r) {
            auto g = make_cycle_power<1>(n, r);
            test_vt(g, "C" + std::to_string(n) + "_pow" + std::to_string(r));
        }
    }
}

// ---------- Metacirculants / Bicirculants ----------
void sweep_bicirculants(int k, int nmin, int nmax, int dmin, int dmax) {
    std::cout << "[sweep] Bicirculants/Metacirculants C" << k << " n=" << nmin << ".." << nmax << " deg=" << dmin << ".." << dmax << "\n";
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tested0 = g_tested.load();
    uint64_t hits0 = g_hits.load();

    for (int n = nmin; n <= nmax; ++n) {
        if (2 * n > 64) continue;
        // Pick s0 of size 1 (deg 2, or 1 if n even & d=n/2), alpha with alpha^2 == +-1 mod n, s01 of size 1..3
        std::vector<int> alphas;
        for (int a = 1; a < n; ++a) {
            if (std::gcd(a, n) == 1) {
                int a2 = (a * a) % n;
                if (a2 == 1 || a2 == n - 1) alphas.push_back(a);
            }
        }
        // Build (alpha, s0, s01)
        struct BCfg { int alpha; std::vector<int> s0; std::vector<int> s01; };
        std::vector<BCfg> cfgs;
        for (int alpha : alphas) {
            for (int d0 = 1; d0 <= n / 2; ++d0) {
                int deg0 = (2 * d0 == n) ? 1 : 2;
                int rem_min = std::max(1, dmin - deg0);
                int rem_max = dmax - deg0;
                if (rem_max < 1) continue;
                for (int c = rem_min; c <= rem_max; ++c) {
                    if (c == 1) {
                        cfgs.push_back({alpha, {d0}, {0}});
                    } else if (c == 2) {
                        for (int b = 1; b < n; ++b) cfgs.push_back({alpha, {d0}, {0, b}});
                    } else if (c == 3 && n <= 22) {
                        for (int b1 = 1; b1 < n; ++b1)
                            for (int b2 = b1 + 1; b2 < n; ++b2)
                                cfgs.push_back({alpha, {d0}, {0, b1, b2}});
                    }
                }
            }
        }
        size_t total = cfgs.size();
        #pragma omp parallel for schedule(dynamic, 128)
        for (size_t idx = 0; idx < total; ++idx) {
            const auto& c = cfgs[idx];
            auto g = make_metacirculant_m2<1>(n, c.alpha, c.s0, c.s01);
            if (!diameter_le(g, k - 1, 0) || is_bipartite(g)) { g_skipped++; continue; }
            std::vector<int> vreps = {0, n};
            std::vector<std::pair<int,int>> ereps, nereps;
            for (int v = 1; v < g.n; ++v) {
                if (g.has_edge(0, v)) ereps.push_back({0, v});
                else nereps.push_back({0, v});
            }
            for (int d = 1; d <= n / 2; ++d) {
                if (g.has_edge(n, n + d)) ereps.push_back({n, n + d});
                else nereps.push_back({n, n + d});
            }
            g_tested++;
            auto res = check_orbits(g, k, vreps, ereps, nereps, true);
            if (res.is_indsat()) {
                auto rf = check_orbits(g, k, vreps, ereps, nereps, false);
                std::ostringstream tag;
                tag << "meta2_C" << k << "_n" << n << "_a" << c.alpha << "_s0_" << c.s0[0] << "_s01_";
                for (int b : c.s01) tag << b << ".";
                record_hit_or_miss(g, k, tag.str(), rf, true);
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] Bicirculants C" << k << " tested=" << (g_tested - tested0)
              << " hits=" << (g_hits - hits0) << " time=" << std::fixed << std::setprecision(2) << sec << "s\n";
}

int main(int argc, char** argv) {
    std::string mode = "selftest";
    int k = 12;
    int nmin = 6, nmax = 40;
    int rmin = 2, rmax = 3;
    int dmin = 3, dmax = 5;
    int s = 3;
    int mmin = 3, mmax = 15;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--k" && i + 1 < argc) k = std::atoi(argv[++i]);
        else if (a == "--t" && i + 1 < argc) k = 2 * std::atoi(argv[++i]);
        else if (a == "--nmin" && i + 1 < argc) nmin = std::atoi(argv[++i]);
        else if (a == "--nmax" && i + 1 < argc) nmax = std::atoi(argv[++i]);
        else if (a == "--rmin" && i + 1 < argc) rmin = std::atoi(argv[++i]);
        else if (a == "--rmax" && i + 1 < argc) rmax = std::atoi(argv[++i]);
        else if (a == "--degmin" && i + 1 < argc) dmin = std::atoi(argv[++i]);
        else if (a == "--degmax" && i + 1 < argc) dmax = std::atoi(argv[++i]);
        else if (a == "--s" && i + 1 < argc) s = std::atoi(argv[++i]);
        else if (a == "--mmin" && i + 1 < argc) mmin = std::atoi(argv[++i]);
        else if (a == "--mmax" && i + 1 < argc) mmax = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) g_out_dir = argv[++i];
    }

#ifdef _OPENMP
    std::cout << "OpenMP threads: " << omp_get_max_threads() << "\n";
#endif

    if (mode == "selftest") return run_selftest();
    if (mode == "bench") { run_bench(k); return 0; }
    if (mode == "circulant") sweep_circulants(k, nmin, nmax, rmin, rmax);
    else if (mode == "gp") sweep_gp_igraph_rose(k, nmin, nmax);
    else if (mode == "torus") sweep_cayley_zaxzb(k, nmax, dmin, dmax);
    else if (mode == "dn") sweep_cayley_dn(k, nmin, nmax, dmin, dmax);
    else if (mode == "choi") sweep_choi_variants(k, mmin, mmax);
    else if (mode == "blockring") sweep_block_ring(k, s, mmin, mmax, dmin, dmax);
    else if (mode == "products") sweep_products_and_named(k);
    else if (mode == "bicirc") sweep_bicirculants(k, nmin, nmax, dmin, dmax);
    else if (mode == "all") {
        sweep_products_and_named(k);
        sweep_choi_variants(k, mmin, mmax);
        sweep_gp_igraph_rose(k, std::max(5, nmin / 2), nmax / 2);
        sweep_circulants(k, nmin, nmax, rmin, rmax);
        sweep_cayley_zaxzb(k, nmax, dmin, dmax);
        sweep_cayley_dn(k, std::max(3, nmin / 2), nmax / 2, dmin, dmax);
        sweep_bicirculants(k, std::max(4, nmin / 2), nmax / 2, dmin, dmax);
        sweep_block_ring(k, 2, std::max(3, nmin / 2), nmax / 2, dmin, dmax);
        sweep_block_ring(k, 3, std::max(3, nmin / 3), nmax / 3, dmin, dmax);
        sweep_block_ring(k, 4, std::max(3, nmin / 4), nmax / 4, dmin, dmax);
    } else {
        std::cerr << "Unknown mode: " << mode << "\n";
        return 1;
    }

    std::cout << "TOTAL tested=" << g_tested << " skipped=" << g_skipped << " hits=" << g_hits << "\n";
    return 0;
}
