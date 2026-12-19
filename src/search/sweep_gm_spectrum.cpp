#include "bitset_graph.hpp"
#include "families.hpp"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace indsat;

// Fast exact orbit-reduced check for Choi's G_m (m >= 3, n = 4m, 5-regular).
// Automorphisms: rho_r(i^{ab}) = (i+r)^{ab}, rho_eps(i^{ab}) = i^{a^eps_i, b^eps_{i+1}}.
// Under rho_r and rho_eps:
//   - 1 vertex orbit: 0^{00}
//   - 2 edge orbits: (0^{00}, 0^{01}) [intra], (0^{00}, 1^{00}) [inter]
//   - Non-edge orbits from 0^{00}:
//       block 0: 0^{10}, 0^{11}
//       block 1: 1^{10} (and 1^{11} is in same orbit via eps_2 for m >= 3)
//       block d (2 <= d <= m/2): d^{00} (for m >= 4, all 4 vertices in block d are in 1 orbit!)
//   (To be 100% immune to edge cases at m=3,4, we check all non-edges from 0^{00} to blocks 0..m/2 for m <= 6!)
template <int W>
CheckResult check_gm_exact(Graph<W>& g, int m, int k, bool early_exit = false) {
    CheckResult r;
    r.free = !has_induced_ck_through_vertex(g, 0, k, g.all_mask());
    if (!r.free && early_exit) return r;

    // 2 edge orbits
    int e_list[2][2] = {{0, 1}, {0, 4}};
    for (int i = 0; i < 2; ++i) {
        r.del_total++;
        if (!del_edge_creates_ck(g, e_list[i][0], e_list[i][1], k)) {
            r.del_fail++;
            if (early_exit) return r;
        }
    }

    // Non-edge orbits from 0 = 0^{00}
    if (m <= 6) {
        for (int v = 1; v < g.n; ++v) {
            if (!g.has_edge(0, v)) {
                r.add_total++;
                if (!add_edge_creates_ck(g, 0, v, k)) {
                    r.add_fail++;
                    if (early_exit) return r;
                }
            }
        }
    } else {
        // Block 0: 0^{10}=2, 0^{11}=3
        // Block 1: 1^{10}=6, 1^{11}=7 (check 6; 7 equiv via eps_2)
        // Block d (2 <= d <= m/2): d^{00} = 4*d
        std::vector<int> ne_v = {2, 3, 6};
        for (int d = 2; d <= m / 2; ++d) {
            ne_v.push_back(4 * d);
        }
        for (int v : ne_v) {
            r.add_total++;
            if (!add_edge_creates_ck(g, 0, v, k)) {
                r.add_fail++;
                if (early_exit) return r;
            }
        }
    }
    return r;
}

template <int W>
void run_cell(int k, int m, CheckResult& out_r, bool check_all_props) {
    auto g = make_choi<W>(m, 0);
    // Quick diam check only for add-sat info; we still check exact free/del/add!
    out_r = check_gm_exact(g, m, k, !check_all_props);
}

int main(int argc, char** argv) {
    int kmin = 4, kmax = 36;
    int extra_m = 2; // test m up to 2k + extra_m
    bool full_props = true; // record free, add_fail, del_fail independently
    std::string csv_path = "data/candidates/gm_spectrum.csv";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--kmin" && i + 1 < argc) kmin = std::atoi(argv[++i]);
        else if (a == "--kmax" && i + 1 < argc) kmax = std::atoi(argv[++i]);
        else if (a == "--extra" && i + 1 < argc) extra_m = std::atoi(argv[++i]);
        else if (a == "--csv" && i + 1 < argc) csv_path = argv[++i];
        else if (a == "--fast") full_props = false;
    }

    std::filesystem::create_directories("data/candidates");
    std::ofstream csv(csv_path);
    csv << "k,t,m,n,free,add_fail,add_total,del_fail,del_total,status\n";

    std::cout << "=== Exhaustive G_m (Choi block-ring, n=4m, 5-reg) spectrum ===\n";
    std::cout << "k=" << kmin << ".." << kmax << " (step 2), m=3..2k+" << extra_m << "\n\n";

    auto t_global = std::chrono::steady_clock::now();

    for (int k = kmin; k <= kmax; k += 2) {
        int t = k / 2;
        int m_hi = 2 * k + extra_m;
        if (4 * m_hi > 512) m_hi = 128;

        struct Row { int m; CheckResult r; };
        std::vector<Row> rows(m_hi - 3 + 1);
        for (int i = 0; i < (int)rows.size(); ++i) rows[i].m = 3 + i;

        auto t0 = std::chrono::steady_clock::now();
        // Skip extremely deep DFS for huge m & huge k only if impossible?
        // Actually free check on k=36, m=72 is still fast? Let's run with OpenMP!
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < rows.size(); ++i) {
            int m = rows[i].m;
            if (4 * m <= 64) {
                run_cell<1>(k, m, rows[i].r, full_props && k <= 24);
            } else if (4 * m <= 128) {
                run_cell<2>(k, m, rows[i].r, full_props && k <= 24);
            } else if (4 * m <= 256) {
                run_cell<4>(k, m, rows[i].r, full_props && k <= 20);
            } else {
                run_cell<8>(k, m, rows[i].r, false);
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

        int m_min = -1, m_max = -1;
        std::vector<int> fails_inside;
        for (const auto& row : rows) {
            int m = row.m;
            const auto& r = row.r;
            std::string status;
            if (r.is_indsat()) {
                status = "PASS";
                if (m_min < 0) m_min = m;
                m_max = m;
            } else if (full_props && k <= 24) {
                if (!r.free) status += "FREE_";
                if (r.add_fail > 0) status += "ADD_";
                if (r.del_fail > 0) status += "DEL_";
                if (status.empty()) status = "FAIL";
                else status.pop_back();
            } else {
                if (!r.free) status = "FAIL_FREE";
                else if (r.del_fail > 0) status = "FAIL_DEL";
                else status = "FAIL_ADD";
            }
            csv << k << "," << t << "," << m << "," << (4 * m) << ","
                << (r.free ? 1 : 0) << "," << r.add_fail << "," << r.add_total << ","
                << r.del_fail << "," << r.del_total << "," << status << "\n";
        }
        if (m_min > 0) {
            for (const auto& row : rows) {
                if (row.m > m_min && row.m < m_max && !row.r.is_indsat()) {
                    fails_inside.push_back(row.m);
                }
            }
        }

        // Save smallest witness for k >= 10 if not already present
        if (m_min > 0 && k >= 10 && 4 * m_min <= 256) {
            std::string p = "data/candidates/gm_min_C" + std::to_string(k) + "_m" + std::to_string(m_min) + ".txt";
            if (!std::filesystem::exists(p)) {
                auto g = make_choi<4>(m_min, 0);
                g.save_edge_list(p, "G_m min C" + std::to_string(k) + " m=" + std::to_string(m_min) + " n=" + std::to_string(4*m_min) + " 5-regular");
            }
        }

        std::cout << "C" << std::setw(2) << k << " (t=" << std::setw(2) << t << "): ";
        if (m_min > 0) {
            std::cout << "m_min=" << std::setw(2) << m_min << " (n=" << std::setw(3) << (4*m_min) << ")"
                      << ", m_max=" << std::setw(2) << m_max << " (n=" << std::setw(3) << (4*m_max) << ")"
                      << ", gaps={";
            for (size_t i = 0; i < fails_inside.size(); ++i) std::cout << (i ? "," : "") << fails_inside[i];
            std::cout << "}";
        } else {
            std::cout << "NONE";
        }
        std::cout << "  [" << std::fixed << std::setprecision(2) << sec << "s]\n" << std::flush;
    }

    double tot_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count();
    std::cout << "\nSaved CSV to " << csv_path << " (total " << std::fixed << std::setprecision(2) << tot_sec << "s)\n";
    return 0;
}
