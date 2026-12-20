#include "bitset_graph.hpp"
#include "families.hpp"

#include <chrono>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <vector>
#include <omp.h>

using namespace indsat;
static std::mutex g_mtx;

int main() {
    std::cout << "=== 1. Z2 x Z_{3d} (s0=s1={1}, s01={0,d,2d}), n=6d, 5-reg ===\n";
    std::cout << "(Note: isomorphic to D_{3d} r={1}, s={0,d,2d} via (0,j)->r^j, (1,j)->sr^{-j})\n";
    for (int d = 2; d <= 17; ++d) {
        int n = 3 * d;
        int total_v = 2 * n;
        auto run_d = [&]<int W>() {
            auto g = make_bicirculant<W>(n, {1}, {1}, {0, d, 2 * d});
            bool bip = is_bipartite(g);
            // Distance profile from 0
            std::vector<int> prof;
            Bitset<W> vis; vis.set(0); Bitset<W> front = vis;
            while (front.any()) {
                prof.push_back(front.count());
                Bitset<W> nxt;
                front.for_each([&](int u) { nxt |= g.adj[u]; });
                front = nxt.andnot(vis);
                vis |= front;
            }
            int diam = (int)prof.size() - 1;
            std::cout << "d=" << std::setw(2) << d << " (n=" << std::setw(3) << total_v << ", diam=" << diam << ", bip=" << bip << "): ";
            if (bip) { std::cout << "bipartite\n"; return; }
            for (int k : {2 * d - 2, 2 * d, 2 * d + 2, 2 * d + 4}) {
                if (k < 4 || k > 36) continue;
                if (diam > k - 1) { std::cout << "C" << k << ":diam "; continue; }
                auto r = check_vt(g, k, false);
                if (r.is_indsat()) {
                    std::cout << "C" << k << ":PASS ";
                    if (total_v <= 128 && k == 2 * d + 2) {
                        g.save_edge_list("data/candidates/z2z3d_d" + std::to_string(d) + "_C" + std::to_string(k) + ".txt",
                                         "Z2xZ" + std::to_string(n) + " d=" + std::to_string(d) + " 5-reg C" + std::to_string(k));
                    }
                } else {
                    std::cout << "C" << k << ":(f=" << r.free << ",a=" << r.add_fail << ",d=" << r.del_fail << ") ";
                }
            }
            std::cout << "\n" << std::flush;
        };
        if (total_v <= 64) run_d.template operator()<1>();
        else if (total_v <= 128) run_d.template operator()<2>();
    }

    // 2. Check Z2 x Z_{2d} with s0={1}, s1={a}, s01={0, d} (4-regular) for odd d, k=4..32.
    std::cout << "\n=== 2. Z2 x Z_{2d} (s0={1}, s1={a}, s01={0,d}), n=4d, 4-reg ===\n";
    for (int d = 3; d <= 15; ++d) {
        int n = 2 * d;
        for (int a = 1; a < n / 2; ++a) {
            if (std::gcd(a, n) != 1) continue;
            auto g = make_bicirculant<1>(n, {1}, {a}, {0, d});
            if (is_bipartite(g)) continue;
            std::vector<int> vreps = {0, n};
            std::vector<std::pair<int,int>> ereps, nereps;
            for (int v = 1; v < 2 * n; ++v) {
                if (g.has_edge(0, v)) ereps.push_back({0, v});
                else nereps.push_back({0, v});
            }
            for (int dd = 1; dd <= n / 2; ++dd) {
                if (g.has_edge(n, n + dd)) ereps.push_back({n, n + dd});
                else nereps.push_back({n, n + dd});
            }
            for (int k = 4; k <= 30; k += 2) {
                if (!diameter_le(g, k - 1, 0)) continue;
                if (check_orbits(g, k, vreps, ereps, nereps, true).is_indsat()) {
                    if (check_full(g, k, true).is_indsat()) {
                        std::cout << "  HIT 4-reg Z2xZ" << n << " s1={" << a << "} s01={0," << d << "} C" << k << " (v=" << 2*n << ")\n";
                        g.save_edge_list("data/candidates/z2z" + std::to_string(n) + "_a" + std::to_string(a) + "_C" + std::to_string(k) + ".txt",
                                         "4-reg Z2xZ" + std::to_string(n) + " s0={1} s1={" + std::to_string(a) + "} s01={0," + std::to_string(d) + "} C" + std::to_string(k));
                    }
                }
            }
        }
    }

    // 3. Check Z2 x Z_{n} with s0={1}, s1={1}, s01={0, b, c} (5-reg) for n=6..28, k=8..24
    std::cout << "\n=== 3. Cousins: Z2 x Z_n (s0=s1={1}, s01={0,b,c}), 5-reg, n=6..26 ===\n";
    for (int n = 6; n <= 26; ++n) {
        std::vector<std::pair<int,int>> bcs;
        for (int b = 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                bcs.push_back({b, c});
        #pragma omp parallel for schedule(dynamic, 32)
        for (size_t idx = 0; idx < bcs.size(); ++idx) {
            auto [b, c] = bcs[idx];
            if (n % 3 == 0 && b == n / 3 && c == 2 * n / 3) continue;
            auto g = make_bicirculant<1>(n, {1}, {1}, {0, b, c});
            if (is_bipartite(g)) continue;
            std::vector<int> vreps = {0, n};
            std::vector<std::pair<int,int>> ereps, nereps;
            for (int v = 1; v < 2 * n; ++v) {
                if (g.has_edge(0, v)) ereps.push_back({0, v});
                else nereps.push_back({0, v});
            }
            for (int dd = 1; dd <= n / 2; ++dd) {
                if (g.has_edge(n, n + dd)) ereps.push_back({n, n + dd});
                else nereps.push_back({n, n + dd});
            }
            for (int k = 8; k <= 24; k += 2) {
                if (!diameter_le(g, k - 1, 0)) continue;
                if (check_orbits(g, k, vreps, ereps, nereps, true).is_indsat()) {
                    if (check_full(g, k, true).is_indsat()) {
                        std::lock_guard<std::mutex> lk(g_mtx);
                        std::cout << "  [COUSIN] C" << k << " Z2xZ" << n << " (v=" << 2*n << ") s01={0," << b << "," << c << "}\n" << std::flush;
                    }
                }
            }
        }
    }
    return 0;
}
