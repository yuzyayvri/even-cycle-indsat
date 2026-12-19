#include "bitset_graph.hpp"
#include "families.hpp"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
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

static std::mutex g_mtx;

template <int W>
void save_cand(const Graph<W>& g, const std::string& name, const std::string& comment) {
    fs::create_directories("data/candidates");
    std::string path = "data/candidates/" + name + ".txt";
    g.save_edge_list(path, comment);
}

// ---------- (a) 4-regular circulants C_n({+-1, +-s}) ----------
template <int W>
void test_circ_batch(int nmin, int nmax, int kmin, int kmax, bool gaussian_only, std::ostream& log) {
    for (int n = nmin; n <= nmax; ++n) {
        if (n > W * 64) continue;
        std::vector<int> s_list;
        for (int s = 2; s <= n / 2; ++s) {
            if (2 * s == n) continue; // deg 3
            if (gaussian_only && ((1LL * s * s + 1) % n != 0)) continue;
            s_list.push_back(s);
        }
        if (s_list.empty()) continue;

        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t idx = 0; idx < s_list.size(); ++idx) {
            int s = s_list[idx];
            auto g = make_circulant<W>(n, {1, s});
            if (is_bipartite(g)) continue;
            bool is_gauss = ((1LL * s * s + 1) % n == 0);
            // Fast diameter computation once for all k
            int diam = 0;
            {
                Bitset<W> vis; vis.set(0);
                Bitset<W> front = vis;
                while (vis.count() < n) {
                    Bitset<W> next;
                    front.for_each([&](int u) { next |= g.adj[u]; });
                    front = next.andnot(vis);
                    if (front.none()) { diam = 999; break; }
                    vis |= front;
                    diam++;
                }
            }
            if (diam > kmax - 1) continue;

            for (int k = std::max(kmin, diam + 1); k <= kmax; k += 2) {
                if (k % 2 != 0) ++k;
                if (k > kmax) break;
                // Skip super-slow cases only if n is large and k >= 30? Wait: check all Gaussian!
                if (!gaussian_only && n > 90 && k > 26) continue;
                auto res = check_circulant(g, k, true);
                if (res.is_indsat()) {
                    // Verify symmetry reduction by full check when n <= 64
                    bool ok = true;
                    if (n <= 64) ok = check_full(g, k, true).is_indsat();
                    if (ok) {
                        std::lock_guard<std::mutex> lk(g_mtx);
                        std::string tag = (is_gauss ? "gauss_" : "circ4_") + std::string("C") + std::to_string(k) + "_n" + std::to_string(n) + "_s" + std::to_string(s);
                        std::cout << "[HIT] " << (is_gauss ? "GAUSS" : "CIRC4")
                                  << " C" << k << " n=" << n << " s=" << s
                                  << " s^2+1=" << (1LL*s*s+1) << " (mod n=" << ((1LL*s*s+1)%n) << ")"
                                  << " diam=" << diam << "\n" << std::flush;
                        log << (is_gauss ? "GAUSS" : "CIRC4") << "," << k << "," << n << "," << s << "," << diam << "\n";
                        if (k >= 10 || is_gauss) {
                            save_cand(g, tag, "C" + std::to_string(k) + " circulant C_" + std::to_string(n) + "(1," + std::to_string(s) + ") 4-reg");
                        }
                    }
                }
            }
        }
    }
}

void mode_circ4(int nmax, int kmin, int kmax, bool gaussian_only) {
    std::cout << "=== (a) 4-reg circulants C_n(1, s) n<=" << nmax << " k=" << kmin << ".." << kmax
              << (gaussian_only ? " [GAUSSIAN ONLY]" : " [ALL s]") << " ===\n";
    auto t0 = std::chrono::steady_clock::now();
    std::ofstream log(gaussian_only ? "data/candidates/gauss_hits.csv" : "data/candidates/circ4_hits.csv");
    log << "type,k,n,s,diam\n";
    test_circ_batch<1>(5, std::min(64, nmax), kmin, kmax, gaussian_only, log);
    if (nmax > 64) test_circ_batch<2>(65, std::min(128, nmax), kmin, kmax, gaussian_only, log);
    if (nmax > 128) test_circ_batch<4>(129, std::min(256, nmax), kmin, kmax, gaussian_only, log);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] circ4 in " << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- (b) 5-regular n = 6(t-1) family + cousins ----------
void mode_z2z3d(int dmax, int kmax) {
    std::cout << "=== (b) Z2 x Z_{3d} & D_{3d} (s0={1}, s01={0,d,2d}), 5-reg, d=2.." << dmax << " ===\n";
    auto t0 = std::chrono::steady_clock::now();
    for (int d = 2; d <= dmax; ++d) {
        int n = 3 * d;
        int total_v = 2 * n;
        if (total_v > 256) continue;
        auto run_one = [&]<int W>() {
            auto gz = make_bicirculant<W>(n, {1}, {1}, {0, d, 2 * d});
            auto gd = make_cayley_dn<W>(n, {1}, {0, d, 2 * d});
            // Compare simple invariants
            auto check_hits = [&](Graph<W>& g, const std::string& label) {
                if (is_bipartite(g)) return std::vector<int>{};
                std::vector<int> hits;
                for (int k = 4; k <= kmax; k += 2) {
                    if (!diameter_le(g, k - 1, 0)) continue;
                    if (check_vt(g, k, true).is_indsat()) {
                        hits.push_back(k);
                        if (k <= 32 && d <= 15) {
                            save_cand(g, label + "_d" + std::to_string(d) + "_C" + std::to_string(k),
                                      label + " n=" + std::to_string(total_v) + " 5-reg C" + std::to_string(k));
                        }
                    }
                }
                return hits;
            };
            auto hz = check_hits(gz, "Z2xZ3d");
            auto hd = check_hits(gd, "D3d");
            if (!hz.empty() || !hd.empty()) {
                std::cout << "  d=" << std::setw(2) << d << " (n=" << std::setw(3) << total_v << "): Z2xZ3d={";
                for (size_t i = 0; i < hz.size(); ++i) std::cout << (i?",":"") << hz[i];
                std::cout << "}  D3d={";
                for (size_t i = 0; i < hd.size(); ++i) std::cout << (i?",":"") << hd[i];
                std::cout << "}\n" << std::flush;
            }
        };
        if (total_v <= 64) run_one.template operator()<1>();
        else if (total_v <= 128) run_one.template operator()<2>();
        else run_one.template operator()<4>();
    }

    // Also test cousins: Z2 x Z_n with s0={1}, s1={1}, s01={0, b, c} (5-reg) for n=6..36, k=6..26
    std::cout << "\n=== (b2) Cousins: Z2 x Z_n (s0={1}, s1={1}, s01={0, b, c}), 5-reg, n=6..32 ===\n";
    for (int n = 6; n <= 32; ++n) {
        std::vector<std::pair<int,int>> bcs;
        for (int b = 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                bcs.push_back({b, c});
        #pragma omp parallel for schedule(dynamic, 32)
        for (size_t idx = 0; idx < bcs.size(); ++idx) {
            auto [b, c] = bcs[idx];
            auto g = make_bicirculant<1>(n, {1}, {1}, {0, b, c});
            if (is_bipartite(g)) continue;
            for (int k = 8; k <= 24; k += 2) {
                if (!diameter_le(g, k - 1, 0)) continue;
                // Wait: for n=3*d, b=d, c=2d we already logged above; check for ANY other hit, especially C_{4s+2} or smaller n!
                if (n % 3 == 0 && b == n / 3 && c == 2 * n / 3) continue;
                // Check only if b+c == n (symmetric) OR all? Checking all for n <= 32 is fast!
                // Note: make_bicirculant with s0=s1={1} is vertex-transitive iff s01 is symmetric or layer-swap works (here (0,j)->(1,j) isn't always auto if s01 != -s01, so use 2 orbits {0, n}!)
                std::vector<int> vreps = {0, n};
                std::vector<std::pair<int,int>> ereps, nereps;
                for (int v = 1; v < 2 * n; ++v) {
                    if (g.has_edge(0, v)) ereps.push_back({0, v});
                    else nereps.push_back({0, v});
                }
                for (int d = 1; d <= n / 2; ++d) {
                    if (g.has_edge(n, n + d)) ereps.push_back({n, n + d});
                    else nereps.push_back({n, n + d});
                }
                if (check_orbits(g, k, vreps, ereps, nereps, true).is_indsat()) {
                    if (check_full(g, k, true).is_indsat()) {
                        std::lock_guard<std::mutex> lk(g_mtx);
                        std::cout << "[COUSIN HIT] C" << k << " Z2xZ" << n
                                  << " (v=" << 2*n << ") s01={0," << b << "," << c << "}\n" << std::flush;
                    }
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] z2z3d+cousins in " << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- (c) 3-regular GP(n, r) and I(n, j, r) ----------
void mode_gp(int nmax, int kmax) {
    std::cout << "=== (c1) GP(n, r) (cubic, 2n vtx) n=5.." << nmax << " k=4.." << kmax << " ===\n";
    auto t0 = std::chrono::steady_clock::now();
    auto sweep_range = [&]<int W>(int lo, int hi) {
        #pragma omp parallel for schedule(dynamic, 1)
        for (int n = lo; n <= hi; ++n) {
            if (2 * n > W * 64) continue;
            for (int r = 1; r < n / 2; ++r) {
                auto g = make_gp<W>(n, r);
                if (is_bipartite(g)) continue;
                int diam = 0;
                {
                    Bitset<W> vis; vis.set(0);
                    Bitset<W> front = vis;
                    while (vis.count() < 2 * n) {
                        Bitset<W> next;
                        front.for_each([&](int u) { next |= g.adj[u]; });
                        front = next.andnot(vis);
                        if (front.none()) { diam = 999; break; }
                        vis |= front;
                        diam++;
                    }
                }
                if (diam > kmax - 1) continue;
                std::vector<int> vreps = {0, n};
                std::vector<std::pair<int,int>> ereps = {{0, 1}, {0, n}, {n, n + r}};
                std::vector<std::pair<int,int>> nereps;
                for (int d = 2; d <= n / 2; ++d) nereps.push_back({0, d});
                for (int d = 1; d <= n / 2; ++d) nereps.push_back({0, n + d});
                for (int d = 1; d <= n / 2; ++d) if (d != r && d != n - r) nereps.push_back({n, n + d});
                for (int k = std::max(4, diam + 1); k <= kmax; ++k) {
                    if (k % 2 != 0) continue;
                    auto res = check_orbits(g, k, vreps, ereps, nereps, true);
                    if (res.is_indsat()) {
                        std::lock_guard<std::mutex> lk(g_mtx);
                        std::cout << "[HIT] GP(" << n << "," << r << ") n=" << 2*n << " C" << k << " diam=" << diam << "\n" << std::flush;
                        save_cand(g, "GP_" + std::to_string(n) + "_" + std::to_string(r) + "_C" + std::to_string(k),
                                  "GP(" + std::to_string(n) + "," + std::to_string(r) + ") cubic C" + std::to_string(k));
                    }
                }
            }
        }
    };
    sweep_range.template operator()<1>(5, std::min(32, nmax));
    if (nmax > 32) sweep_range.template operator()<2>(33, std::min(64, nmax));
    if (nmax > 64) sweep_range.template operator()<4>(65, std::min(128, nmax));
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] GP in " << std::fixed << std::setprecision(2) << sec << "s\n";
}

void mode_igraph(int nmax, int kmax) {
    std::cout << "=== (c2) I-graphs I(n, j, r) (cubic, 2n vtx) n=5.." << nmax << " k=4.." << kmax << " ===\n";
    auto t0 = std::chrono::steady_clock::now();
    auto sweep_range = [&]<int W>(int lo, int hi) {
        #pragma omp parallel for schedule(dynamic, 1)
        for (int n = lo; n <= hi; ++n) {
            if (2 * n > W * 64) continue;
            for (int j = 2; j <= n / 2; ++j) {
                if (std::gcd(n, j) == 1) continue;
                for (int r = j; r <= n / 2; ++r) {
                    if (std::gcd(n, std::gcd(j, r)) != 1) continue;
                    auto g = make_igraph<W>(n, j, r);
                    if (is_bipartite(g)) continue;
                    std::vector<int> vreps = {0, n};
                    std::vector<std::pair<int,int>> ereps = {{0, j}, {0, n}, {n, n + r}};
                    std::vector<std::pair<int,int>> nereps;
                    for (int d = 1; d <= n / 2; ++d) if (d != j && d != n - j) nereps.push_back({0, d});
                    for (int d = 1; d < n; ++d) nereps.push_back({0, n + d});
                    for (int d = 1; d <= n / 2; ++d) if (d != r && d != n - r) nereps.push_back({n, n + d});
                    for (int k = 4; k <= kmax; k += 2) {
                        if (!diameter_le(g, k - 1, 0)) continue;
                        if (check_orbits(g, k, vreps, ereps, nereps, true).is_indsat()) {
                            std::lock_guard<std::mutex> lk(g_mtx);
                            std::cout << "[HIT] IG(" << n << "," << j << "," << r << ") n=" << 2*n << " C" << k << "\n" << std::flush;
                            save_cand(g, "IG_" + std::to_string(n) + "_" + std::to_string(j) + "_" + std::to_string(r) + "_C" + std::to_string(k),
                                      "I(" + std::to_string(n) + "," + std::to_string(j) + "," + std::to_string(r) + ") cubic C" + std::to_string(k));
                        }
                    }
                }
            }
        }
    };
    sweep_range.template operator()<1>(5, std::min(32, nmax));
    if (nmax > 32) sweep_range.template operator()<2>(33, std::min(64, nmax));
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] I-graphs in " << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- (d) 4-regular Rose Window R_n(a, r) ----------
void mode_rose(int nmax, int kmax) {
    std::cout << "=== (d) Rose Window R_n(a, r) (4-reg, 2n vtx) n=5.." << nmax << " k=4.." << kmax << " ===\n";
    auto t0 = std::chrono::steady_clock::now();
    auto sweep_range = [&]<int W>(int lo, int hi) {
        #pragma omp parallel for schedule(dynamic, 1)
        for (int n = lo; n <= hi; ++n) {
            if (2 * n > W * 64) continue;
            for (int a = 1; a <= n / 2; ++a) {
                for (int r = 1; r < n; ++r) {
                    if (std::gcd(n, std::gcd(a, r)) != 1) continue;
                    auto g = make_rose_window<W>(n, a, r);
                    if (is_bipartite(g)) continue;
                    std::vector<int> vreps = {0, n};
                    std::vector<std::pair<int,int>> ereps = {{0, 1}, {0, n}, {0, n + r}, {n, n + a}};
                    std::vector<std::pair<int,int>> nereps;
                    for (int d = 2; d <= n / 2; ++d) nereps.push_back({0, d});
                    for (int d = 0; d < n; ++d) if (d != 0 && d != r) nereps.push_back({0, n + d});
                    for (int d = 1; d <= n / 2; ++d) if (d != a && d != n - a) nereps.push_back({n, n + d});
                    for (int k = 8; k <= kmax; k += 2) { // skip C4,C6 noise unless wanted
                        if (n > 35 && k > 26) continue;
                        if (!diameter_le(g, k - 1, 0)) continue;
                        if (check_orbits(g, k, vreps, ereps, nereps, true).is_indsat()) {
                            std::lock_guard<std::mutex> lk(g_mtx);
                            std::cout << "[HIT] RW(" << n << "," << a << "," << r << ") n=" << 2*n << " C" << k << "\n" << std::flush;
                            save_cand(g, "RW_" + std::to_string(n) + "_" + std::to_string(a) + "_" + std::to_string(r) + "_C" + std::to_string(k),
                                      "RW(" + std::to_string(n) + "," + std::to_string(a) + "," + std::to_string(r) + ") 4-reg C" + std::to_string(k));
                        }
                    }
                }
            }
        }
    };
    sweep_range.template operator()<1>(5, std::min(32, nmax));
    if (nmax > 32) sweep_range.template operator()<2>(33, std::min(64, nmax));
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[done] Rose Window in " << std::fixed << std::setprecision(2) << sec << "s\n";
}

// ---------- (e) Generalized Choi seam twists (all 24 perms of 4 vertices!) ----------
void mode_choi_twists(int kmax) {
    std::cout << "=== (e) Choi G_m with ALL 24 S_4 seam permutations, C8..C" << kmax << " ===\n";
    std::vector<int> perm = {0, 1, 2, 3};
    std::vector<std::vector<int>> perms;
    do { perms.push_back(perm); } while (std::next_permutation(perm.begin(), perm.end()));
    // intra = 2K2: (0,1)=bit0, (2,3)=bit5 -> 0b100001
    // inter = i^{ab} -- (i+1)^{bc}: (a,b) in {0,1}^2 -> u=2a+b, v=2b+d
    uint32_t intra = (1U << 0) | (1U << 5);
    uint32_t inter = 0;
    for (int a = 0; a < 2; ++a)
        for (int b = 0; b < 2; ++b)
            for (int d = 0; d < 2; ++d)
                inter |= 1U << ((2 * a + b) * 4 + (2 * b + d));

    for (int k = 8; k <= kmax; k += 2) {
        int m_hi = k / 2 + 2; // specifically test beating m_min(k)!
        for (int m = 4; m <= m_hi; ++m) {
            if (4 * m > 128) continue;
            for (int pid = 0; pid < 24; ++pid) {
                auto g = make_block_ring<2>(m, 4, intra, inter, pid, perms[pid]);
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) continue;
                if (check_full(g, k, true).is_indsat()) {
                    // Check if it beats standard G_m!
                    auto gs = make_choi<2>(m, 0);
                    bool std_ok = check_full(gs, k, true).is_indsat();
                    if (!std_ok) {
                        std::cout << "[TWIST BEAT!] C" << k << " m=" << m << " (n=" << 4*m << ") perm=[";
                        for (int x : perms[pid]) std::cout << x;
                        std::cout << "]\n" << std::flush;
                        save_cand(g, "choi_tw_C" + std::to_string(k) + "_m" + std::to_string(m) + "_p" + std::to_string(pid),
                                  "Twisted Choi C" + std::to_string(k) + " m=" + std::to_string(m) + " perm=" + std::to_string(pid));
                    }
                }
            }
        }
    }
    std::cout << "[done] Choi S_4 seam twists\n";
}

int main(int argc, char** argv) {
    std::string mode = "gauss";
    int nmax = 200;
    int kmin = 4, kmax = 40;
    int dmax = 30;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--nmax" && i + 1 < argc) nmax = std::atoi(argv[++i]);
        else if (a == "--kmin" && i + 1 < argc) kmin = std::atoi(argv[++i]);
        else if (a == "--kmax" && i + 1 < argc) kmax = std::atoi(argv[++i]);
        else if (a == "--dmax" && i + 1 < argc) dmax = std::atoi(argv[++i]);
    }
    if (mode == "gauss") mode_circ4(nmax, kmin, kmax, true);
    else if (mode == "circ4") mode_circ4(nmax, kmin, kmax, false);
    else if (mode == "z2z3d") mode_z2z3d(dmax, kmax);
    else if (mode == "gp") mode_gp(nmax, kmax);
    else if (mode == "igraph") mode_igraph(nmax, kmax);
    else if (mode == "rose") mode_rose(nmax, kmax);
    else if (mode == "twists") mode_choi_twists(kmax);
    else { std::cerr << "Unknown mode: " << mode << "\n"; return 1; }
    return 0;
}
