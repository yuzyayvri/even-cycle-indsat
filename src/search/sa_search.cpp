#include "bitset_graph.hpp"
#include "families.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace indsat;
namespace fs = std::filesystem;

static std::mutex g_mtx;
static std::atomic<bool> g_stop{false};
static std::atomic<int> g_global_best{1000000000};
static std::string g_out_dir = "data/candidates";

// Soft + exact energy for C_k-induced-saturation.
// Hard constraints: free == 0, add_fail == 0, del_fail == 0.
struct Energy {
    int total = 0;
    int free_bad = 0;
    int add_fail = 0;
    int del_fail = 0;
    int add_tot = 0;
    int del_tot = 0;
    int dist_bad = 0;
    bool is_hit() const { return free_bad == 0 && add_fail == 0 && del_fail == 0; }
};

// Count how many induced C_k's pass through vertex u (capped at `cap`).
template <int W>
inline int count_ck_through_vertex_capped(const Graph<W>& g, int u, int k, const Bitset<W>& allowed_in, int cap) {
    Bitset<W> nbr = g.adj[u] & allowed_in;
    std::array<int, Graph<W>::MAX_N> list{};
    int cnt = 0;
    nbr.for_each([&](int v) { list[cnt++] = v; });
    if (cnt < 2) return 0;

    Bitset<W> allowed = allowed_in.andnot(g.adj[u]);
    allowed.reset(u);
    if (allowed.count() < k - 3) return 0;

    int found = 0;
    for (int i = 0; i < cnt && found < cap; ++i) {
        int v1 = list[i];
        for (int j = i + 1; j < cnt && found < cap; ++j) {
            int v2 = list[j];
            if (g.adj[v1].test(v2)) continue;
            if (has_induced_path(g, v1, v2, k - 2, allowed)) {
                ++found;
            }
        }
    }
    return found;
}

template <int W>
Energy eval_graph_full(Graph<W>& g, int k, int w_free, int w_del, int w_add, int free_cap = 20) {
    Energy e;
    if (is_bipartite(g)) {
        e.total = 1000000;
        e.free_bad = 100;
        return e;
    }
    // Count free violations (capped to stay fast)
    for (int u = 0; u <= g.n - k && e.free_bad < free_cap; ++u) {
        e.free_bad += count_ck_through_vertex_capped(g, u, k, Bitset<W>::gt_mask(u, g.n), free_cap - e.free_bad);
    }
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) {
                e.del_tot++;
                if (!del_edge_creates_ck(g, u, v, k)) e.del_fail++;
            } else {
                e.add_tot++;
                if (!add_edge_creates_ck(g, u, v, k)) e.add_fail++;
            }
        }
    }
    e.total = w_free * e.free_bad + w_del * e.del_fail + w_add * e.add_fail;
    return e;
}

// Orbit-reduced evaluation for Z_r-rotationally symmetric graphs (n = r * b).
// Vertex v = c * b + i (0 <= c < r, 0 <= i < b). Rotation: (c, i) -> ((c+1)%r, i).
struct ZROrbits {
    int r = 1, b = 1, n = 1;
    // Each edge orbit is represented by (i, j, dc) meaning (c, i) -- ((c+dc)%r, j) for all c.
    // Canonical: either (i == j && 1 <= dc <= r/2) or (i < j && 0 <= dc < r).
    struct Orbit { int i, j, dc; };
    std::vector<Orbit> orbits;
    std::vector<int> v_reps;

    ZROrbits(int r_, int b_) : r(r_), b(b_), n(r_ * b_) {
        for (int i = 0; i < b; ++i) {
            v_reps.push_back(i); // c = 0
            for (int dc = 1; dc <= r / 2; ++dc) {
                orbits.push_back({i, i, dc});
            }
            for (int j = i + 1; j < b; ++j) {
                for (int dc = 0; dc < r; ++dc) {
                    orbits.push_back({i, j, dc});
                }
            }
        }
    }

    template <int W>
    void toggle_orbit(Graph<W>& g, int oid) const {
        const auto& o = orbits[oid];
        for (int c = 0; c < r; ++c) {
            int u = c * b + o.i;
            int v = ((c + o.dc) % r) * b + o.j;
            if (o.i == o.j && r % 2 == 0 && o.dc == r / 2 && c >= r / 2) continue;
            g.toggle_edge(u, v);
        }
    }

    template <int W>
    void set_orbit(Graph<W>& g, int oid, bool on) const {
        const auto& o = orbits[oid];
        for (int c = 0; c < r; ++c) {
            int u = c * b + o.i;
            int v = ((c + o.dc) % r) * b + o.j;
            if (on) g.add_edge(u, v);
            else g.remove_edge(u, v);
        }
    }

    template <int W>
    Energy eval(Graph<W>& g, int k, int w_free, int w_del, int w_add) const {
        Energy e;
        if (is_bipartite(g)) {
            e.total = 1000000;
            e.free_bad = 100;
            return e;
        }
        // Check free on v_reps (c = 0, all i)
        for (int u : v_reps) {
            e.free_bad += count_ck_through_vertex_capped(g, u, k, g.all_mask(), 20);
        }
        // Check each orbit representative (c = 0)
        for (const auto& o : orbits) {
            int u = o.i;
            int v = o.dc * b + o.j;
            if (g.has_edge(u, v)) {
                e.del_tot++;
                if (!del_edge_creates_ck(g, u, v, k)) e.del_fail++;
            } else {
                e.add_tot++;
                if (!add_edge_creates_ck(g, u, v, k)) e.add_fail++;
            }
        }
        e.total = w_free * e.free_bad + w_del * e.del_fail + w_add * e.add_fail;
        return e;
    }
};

template <int W>
Graph<W> make_random_regular(int n, int d, std::mt19937_64& rng) {
    // Pairing model with retries
    for (int attempt = 0; attempt < 200; ++attempt) {
        std::vector<int> stubs;
        stubs.reserve(n * d);
        for (int u = 0; u < n; ++u)
            for (int j = 0; j < d; ++j)
                stubs.push_back(u);
        std::shuffle(stubs.begin(), stubs.end(), rng);
        Graph<W> g(n);
        bool ok = true;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) { ok = false; break; }
            g.add_edge(u, v);
        }
        if (ok) return g;
    }
    // Fallback: circulant-like d-regular
    std::vector<int> s;
    for (int j = 1; j <= d / 2; ++j) s.push_back(j);
    Graph<W> g = make_circulant<W>(n, s);
    if (d % 2 == 1) {
        for (int i = 0; i < n / 2; ++i) g.add_edge(i, i + n / 2);
    }
    return g;
}

template <int W>
void save_hit(Graph<W>& g, int k, const std::string& tag, const Energy& e, bool verify_full = true) {
    CheckResult rf = verify_full ? check_full(g, k, false) : CheckResult{e.free_bad == 0, e.add_fail, e.add_tot, e.del_fail, e.del_tot};
    if (!rf.is_indsat()) return;
    g_stop.store(true);
    fs::create_directories(g_out_dir);
    std::string path = g_out_dir + "/" + tag + ".txt";
    int dmin = g.n, dmax = 0;
    for (int i = 0; i < g.n; ++i) { int d = g.deg(i); dmin = std::min(dmin, d); dmax = std::max(dmax, d); }
    std::ostringstream c;
    c << "SA HIT C" << k << " " << tag << " n=" << g.n << " m=" << g.num_edges() << " deg=" << dmin << ".." << dmax << " full_check=PASS";
    g.save_edge_list(path, c.str());
    std::lock_guard<std::mutex> lk(g_mtx);
    std::cout << "[HIT] C" << k << " " << tag << " n=" << g.n << " m=" << g.num_edges()
              << " deg=" << dmin << ".." << dmax << " saved=" << path << "\n" << std::flush;
}

int main(int argc, char** argv) {
    std::string mode = "krot"; // krot | reg | free
    int k = 12;
    int n = 24;
    int r = 6; // for krot: r | n
    int d = 3; // for reg
    int steps = 20000;
    int restarts = 12;
    int threads = 12;
    double t_start = 4.0, t_end = 0.25;
    int w_free = 10, w_del = 4, w_add = 1;
    std::string seed_file;
    uint64_t base_seed = 123456789ULL;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--k" && i + 1 < argc) k = std::atoi(argv[++i]);
        else if (a == "--n" && i + 1 < argc) n = std::atoi(argv[++i]);
        else if (a == "--r" && i + 1 < argc) r = std::atoi(argv[++i]);
        else if (a == "--d" && i + 1 < argc) d = std::atoi(argv[++i]);
        else if (a == "--steps" && i + 1 < argc) steps = std::atoi(argv[++i]);
        else if (a == "--restarts" && i + 1 < argc) restarts = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--tstart" && i + 1 < argc) t_start = std::atof(argv[++i]);
        else if (a == "--tend" && i + 1 < argc) t_end = std::atof(argv[++i]);
        else if (a == "--wfree" && i + 1 < argc) w_free = std::atoi(argv[++i]);
        else if (a == "--wdel" && i + 1 < argc) w_del = std::atoi(argv[++i]);
        else if (a == "--wadd" && i + 1 < argc) w_add = std::atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) base_seed = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--load" && i + 1 < argc) seed_file = argv[++i];
        else if (a == "--out" && i + 1 < argc) g_out_dir = argv[++i];
    }

#ifdef _OPENMP
    omp_set_num_threads(threads);
#endif
    std::cout << "SA mode=" << mode << " k=" << k << " n=" << n
              << (mode == "krot" ? " r=" + std::to_string(r) : "")
              << (mode == "reg" ? " d=" + std::to_string(d) : "")
              << " steps=" << steps << " restarts=" << restarts << " threads=" << threads << "\n";

    auto t0 = std::chrono::steady_clock::now();

    #pragma omp parallel for schedule(dynamic, 1)
    for (int run = 0; run < restarts; ++run) {
        if (g_stop.load()) continue;
        std::mt19937_64 rng(base_seed + (uint64_t)run * 0x9e3779b97f4a7c15ULL);
        std::uniform_real_distribution<double> uni(0.0, 1.0);

        if (mode == "krot") {
            if (n % r != 0) continue;
            int b = n / r;
            ZROrbits orb(r, b);
            int norb = (int)orb.orbits.size();
            Graph<1> g(n);
            std::vector<uint8_t> active(norb, 0);
            // Random initial orbit density ~ d/n (favor sparse: ~ 4..6/(n-1))
            double p0 = std::min(0.4, std::max(0.08, (double)d / std::max(1, n - 1)));
            for (int oid = 0; oid < norb; ++oid) {
                if (uni(rng) < p0) {
                    active[oid] = 1;
                    orb.set_orbit(g, oid, true);
                }
            }
            Energy cur = orb.eval(g, k, w_free, w_del, w_add);
            Energy best = cur;
            Graph<1> best_g = g;

            std::uniform_int_distribution<int> o_dist(0, norb - 1);
            for (int step = 0; step < steps && !g_stop.load(); ++step) {
                double frac = (double)step / std::max(1, steps - 1);
                double temp = t_start * std::pow(t_end / t_start, frac);
                // 80% single orbit toggle, 20% swap one on and one off (preserves edge count).
                int o1 = o_dist(rng);
                int o2 = -1;
                if (uni(rng) < 0.25) {
                    o2 = o_dist(rng);
                    if (o2 == o1 || active[o1] == active[o2]) o2 = -1;
                }
                orb.toggle_orbit(g, o1);
                if (o2 >= 0) orb.toggle_orbit(g, o2);
                Energy nxt = orb.eval(g, k, w_free, w_del, w_add);
                int diff = nxt.total - cur.total;
                if (diff <= 0 || uni(rng) < std::exp(-(double)diff / temp)) {
                    cur = nxt;
                    active[o1] ^= 1;
                    if (o2 >= 0) active[o2] ^= 1;
                    if (cur.total < best.total) {
                        best = cur;
                        best_g = g;
                        int prev = g_global_best.load();
                        if (best.total < prev) {
                            g_global_best.store(best.total);
                            std::lock_guard<std::mutex> lk(g_mtx);
                            std::cout << "[BEST] run=" << run << " step=" << step
                                      << " E=" << best.total
                                      << " (free=" << best.free_bad
                                      << " del=" << best.del_fail << "/" << best.del_tot
                                      << " add=" << best.add_fail << "/" << best.add_tot
                                      << " m=" << best_g.num_edges() << ")\n" << std::flush;
                        }
                        if (best.is_hit()) {
                            std::string tag = "sa_krot_C" + std::to_string(k) + "_n" + std::to_string(n) + "_r" + std::to_string(r) + "_run" + std::to_string(run);
                            save_hit(best_g, k, tag, best, true);
                        }
                    }
                } else {
                    if (o2 >= 0) orb.toggle_orbit(g, o2);
                    orb.toggle_orbit(g, o1);
                }
            }
            if (!best.is_hit() && best.free_bad == 0 && (best.del_fail + best.add_fail) <= 4) {
                (void)best_g;
            }
        } else if (mode == "reg") {
            Graph<1> g = make_random_regular<1>(n, d, rng);
            if (!seed_file.empty()) Graph<1>::load_edge_list(seed_file, g);
            // Maintain edge list for fast 2-switch moves
            std::vector<std::pair<int,int>> edges;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (g.has_edge(u, v)) edges.push_back({u, v});
            int m = (int)edges.size();
            if (m < 2) continue;
            Energy cur = eval_graph_full(g, k, w_free, w_del, w_add);
            Energy best = cur;
            Graph<1> best_g = g;
            std::uniform_int_distribution<int> e_dist(0, m - 1);

            for (int step = 0; step < steps && !g_stop.load(); ++step) {
                double frac = (double)step / std::max(1, steps - 1);
                double temp = t_start * std::pow(t_end / t_start, frac);
                // Pick 2-switch: (u,v) and (x,y) all distinct, replace by (u,x),(v,y) or (u,y),(v,x)
                int i1 = e_dist(rng), i2 = e_dist(rng);
                if (i1 == i2) continue;
                auto [u, v] = edges[i1];
                auto [x, y] = edges[i2];
                if (u == x || u == y || v == x || v == y) continue;
                if (rng() & 1) std::swap(x, y);
                if (g.has_edge(u, x) || g.has_edge(v, y)) continue;

                g.remove_edge(u, v);
                g.remove_edge(x, y);
                g.add_edge(u, x);
                g.add_edge(v, y);

                Energy nxt = eval_graph_full(g, k, w_free, w_del, w_add);
                int diff = nxt.total - cur.total;
                if (diff <= 0 || uni(rng) < std::exp(-(double)diff / temp)) {
                    cur = nxt;
                    edges[i1] = {std::min(u, x), std::max(u, x)};
                    edges[i2] = {std::min(v, y), std::max(v, y)};
                    if (cur.total < best.total) {
                        best = cur;
                        best_g = g;
                        int prev = g_global_best.load();
                        if (best.total < prev) {
                            g_global_best.store(best.total);
                            std::lock_guard<std::mutex> lk(g_mtx);
                            std::cout << "[BEST] run=" << run << " step=" << step
                                      << " E=" << best.total
                                      << " (free=" << best.free_bad
                                      << " del=" << best.del_fail << "/" << best.del_tot
                                      << " add=" << best.add_fail << "/" << best.add_tot << ")\n" << std::flush;
                        }
                        if (best.is_hit()) {
                            std::string tag = "sa_reg" + std::to_string(d) + "_C" + std::to_string(k) + "_n" + std::to_string(n) + "_run" + std::to_string(run);
                            save_hit(best_g, k, tag, best, true);
                        }
                    }
                } else {
                    g.remove_edge(u, x);
                    g.remove_edge(v, y);
                    g.add_edge(u, v);
                    g.add_edge(x, y);
                }
            }
        } else if (mode == "free") {
            Graph<1> g(n);
            if (!seed_file.empty()) {
                Graph<1>::load_edge_list(seed_file, g);
            } else {
                double p0 = std::min(0.45, std::max(0.12, (double)d / std::max(1, n - 1)));
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (uni(rng) < p0) g.add_edge(u, v);
            }
            Energy cur = eval_graph_full(g, k, w_free, w_del, w_add);
            Energy best = cur;
            Graph<1> best_g = g;
            std::uniform_int_distribution<int> v_dist(0, n - 1);

            for (int step = 0; step < steps && !g_stop.load(); ++step) {
                double frac = (double)step / std::max(1, steps - 1);
                double temp = t_start * std::pow(t_end / t_start, frac);
                int u = v_dist(rng), v = v_dist(rng);
                if (u == v) continue;
                g.toggle_edge(u, v);
                Energy nxt = eval_graph_full(g, k, w_free, w_del, w_add);
                int diff = nxt.total - cur.total;
                if (diff <= 0 || uni(rng) < std::exp(-(double)diff / temp)) {
                    cur = nxt;
                    if (cur.total < best.total) {
                        best = cur;
                        best_g = g;
                        int prev = g_global_best.load();
                        if (best.total < prev) {
                            g_global_best.store(best.total);
                            std::lock_guard<std::mutex> lk(g_mtx);
                            std::cout << "[BEST] run=" << run << " step=" << step
                                      << " E=" << best.total
                                      << " (free=" << best.free_bad
                                      << " del=" << best.del_fail << "/" << best.del_tot
                                      << " add=" << best.add_fail << "/" << best.add_tot
                                      << " m=" << best_g.num_edges() << ")\n" << std::flush;
                        }
                        if (best.is_hit()) {
                            std::string tag = "sa_free_C" + std::to_string(k) + "_n" + std::to_string(n) + "_run" + std::to_string(run);
                            save_hit(best_g, k, tag, best, true);
                        }
                    }
                } else {
                    g.toggle_edge(u, v);
                }
            }
        }
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Done in " << std::fixed << std::setprecision(2) << sec << "s. best_E=" << g_global_best.load()
              << " hit=" << g_stop.load() << "\n";
    return 0;
}
