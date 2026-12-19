#include "bitset_graph.hpp"
#include "families.hpp"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace indsat;

int main(int argc, char** argv) {
    (void)argc; (void)argv;
    std::filesystem::create_directories("data/candidates");

    // 1. Exact Choi G_m (k, m) grid for k = 4..26 (even), m = 3..28 (n = 4m <= 112)
    std::cout << "=== 1. Choi G_m (n=4m, 5-reg) exact (k, m) hit table ===\n";
    std::cout << "k\\m ";
    for (int m = 3; m <= 26; ++m) std::cout << std::setw(3) << m;
    std::cout << "\n";

    for (int k = 4; k <= 24; k += 2) {
        std::cout << std::setw(2) << k << "  ";
        for (int m = 3; m <= 26; ++m) {
            if (4 * m > 128) { std::cout << "  ."; continue; }
            auto g = make_choi<2>(m, 0);
            bool hit = false;
            if (!is_bipartite(g) && diameter_le(g, k - 1, 0)) {
                // Note: standard Choi G_m is vertex-transitive!
                auto r = check_vt(g, k, true);
                if (r.is_indsat()) hit = true;
            }
            if (hit) {
                std::cout << "  #";
                // Save smallest m for each k >= 10
                if (m <= 14 && k >= 10) {
                    std::string p = "data/candidates/choi_min_C" + std::to_string(k) + "_m" + std::to_string(m) + ".txt";
                    if (!std::filesystem::exists(p)) {
                        g.save_edge_list(p, "Choi G_m C" + std::to_string(k) + " m=" + std::to_string(m) + " n=" + std::to_string(4*m));
                    }
                }
            } else {
                std::cout << "  .";
            }
            std::cout << std::flush;
        }
        std::cout << "\n";
    }

    // 2. Generalized Z_2 x Z_{r*d} with s0={1}, s01={0, d, 2d, ..., (r-1)d}
    std::cout << "\n=== 2. Bicirculant Z2 x Z_{r*d} (s0={1}, s01=d*Z_r), deg = r+2 ===\n";
    for (int r : {2, 3, 4}) {
        std::cout << "--- r=" << r << " (deg=" << (r+2) << ") ---\n";
        for (int k = 4; k <= 24; k += 2) {
            std::vector<int> hits_d;
            for (int d = 2; 2 * r * d <= 128 && d <= 20; ++d) {
                int n = r * d;
                std::vector<int> s01;
                for (int j = 0; j < r; ++j) s01.push_back(j * d);
                auto g = make_bicirculant<2>(n, {1}, {1}, s01);
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) continue;
                auto res = check_vt(g, k, true);
                if (res.is_indsat()) {
                    hits_d.push_back(d);
                    if (hits_d.size() <= 2) {
                        std::string p = "data/candidates/z2z" + std::to_string(n) + "_r" + std::to_string(r) + "_d" + std::to_string(d) + "_C" + std::to_string(k) + ".txt";
                        g.save_edge_list(p, "Z2xZ" + std::to_string(n) + " s0={1} s01=d*Z_" + std::to_string(r) + " C" + std::to_string(k));
                    }
                }
            }
            if (!hits_d.empty()) {
                std::cout << "  C" << k << ": d={";
                for (size_t i = 0; i < hits_d.size(); ++i) std::cout << (i ? "," : "") << hits_d[i] << "(n=" << 2*r*hits_d[i] << ")";
                std::cout << "}\n";
            }
        }
    }

    // 3. Also test D_{r*d} with r_gen={1}, sr_gens={0, d, 2d, ..., (r-1)d}
    std::cout << "\n=== 3. Dihedral D_{r*d} (r={1}, s=d*Z_r), deg = r+2 ===\n";
    for (int r : {2, 3, 4}) {
        std::cout << "--- r=" << r << " (deg=" << (r+2) << ") ---\n";
        for (int k = 4; k <= 24; k += 2) {
            std::vector<int> hits_d;
            for (int d = 2; 2 * r * d <= 128 && d <= 20; ++d) {
                int n = r * d;
                std::vector<int> sr;
                for (int j = 0; j < r; ++j) sr.push_back(j * d);
                auto g = make_cayley_dn<2>(n, {1}, sr);
                if (is_bipartite(g) || !diameter_le(g, k - 1, 0)) continue;
                auto res = check_vt(g, k, true);
                if (res.is_indsat()) {
                    hits_d.push_back(d);
                    if (hits_d.size() <= 2) {
                        std::string p = "data/candidates/D" + std::to_string(n) + "_r" + std::to_string(r) + "_d" + std::to_string(d) + "_C" + std::to_string(k) + ".txt";
                        g.save_edge_list(p, "D_" + std::to_string(n) + " r={1} s=d*Z_" + std::to_string(r) + " C" + std::to_string(k));
                    }
                }
            }
            if (!hits_d.empty()) {
                std::cout << "  C" << k << ": d={";
                for (size_t i = 0; i < hits_d.size(); ++i) std::cout << (i ? "," : "") << hits_d[i] << "(n=" << 2*r*hits_d[i] << ")";
                std::cout << "}\n";
            }
        }
    }

    // 4. Gaussian integer circulants C_n(1, s) where s^2 == -1 mod n (4-regular!), n <= 120
    std::cout << "\n=== 4. Gaussian circulants C_n(1, s) with s^2 == -1 mod n (4-reg, n<=120) ===\n";
    for (int n = 5; n <= 120; ++n) {
        int s = -1;
        for (int x = 2; x <= n / 2; ++x) {
            if ((x * x + 1) % n == 0) { s = x; break; }
        }
        if (s < 0) continue;
        auto g = make_circulant<2>(n, {1, s});
        if (is_bipartite(g)) continue;
        std::vector<int> ks;
        for (int k = 4; k <= 36; k += 2) {
            if (!diameter_le(g, k - 1, 0)) continue;
            // Limit runtime for very large k on large n
            if (n > 65 && k > 28) continue;
            if (check_circulant(g, k, true).is_indsat()) ks.push_back(k);
        }
        if (!ks.empty()) {
            std::cout << "  n=" << n << " s=" << s << ": C_{";
            for (size_t i = 0; i < ks.size(); ++i) std::cout << (i ? "," : "") << ks[i];
            std::cout << "}\n";
        }
    }

    // 5. Generalized Petersen GP(n, r) for n = 5..50, k = 4..26 (cubic!)
    std::cout << "\n=== 5. GP(n, r) (cubic, 2n vtx) hits for k=4..26, n=5..40 ===\n";
    for (int n = 5; n <= 40; ++n) {
        for (int r = 1; r < n / 2; ++r) {
            auto g = make_gp<2>(n, r);
            if (is_bipartite(g)) continue;
            std::vector<int> vreps = {0, n};
            std::vector<std::pair<int,int>> ereps = {{0, 1}, {0, n}, {n, n + r}};
            std::vector<std::pair<int,int>> nereps;
            for (int d = 2; d <= n / 2; ++d) nereps.push_back({0, d});
            for (int d = 1; d <= n / 2; ++d) nereps.push_back({0, n + d});
            for (int d = 1; d <= n / 2; ++d) if (d != r && d != n - r) nereps.push_back({n, n + d});
            for (int k = 4; k <= 24; k += 2) {
                if (!diameter_le(g, k - 1, 0)) continue;
                if (n > 28 && k > 20) continue;
                auto res = check_orbits(g, k, vreps, ereps, nereps, true);
                if (res.is_indsat()) {
                    std::cout << "  HIT GP(" << n << "," << r << ") n=" << 2*n << " C" << k << "\n";
                    std::string p = "data/candidates/GP_" + std::to_string(n) + "_" + std::to_string(r) + "_C" + std::to_string(k) + ".txt";
                    g.save_edge_list(p, "GP(" + std::to_string(n) + "," + std::to_string(r) + ") C" + std::to_string(k));
                }
            }
        }
    }

    return 0;
}
