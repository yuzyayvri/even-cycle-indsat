#pragma once

#include "bitset_graph.hpp"
#include <cmath>
#include <string>
#include <tuple>
#include <vector>

namespace indsat {

// ---- Known benchmarks ----

// Icosahedron: 12 vertices, 30 edges, 5-regular, vertex-transitive (known C4-indsat)
template <int W>
Graph<W> make_icosahedron() {
    Graph<W> g(12);
    // Top cap: 0 connected to 1..5
    for (int i = 0; i < 5; ++i) g.add_edge(0, 1 + i);
    // Bottom cap: 11 connected to 6..10
    for (int i = 0; i < 5; ++i) g.add_edge(11, 6 + i);
    // Upper ring 1..5, lower ring 6..10
    for (int i = 0; i < 5; ++i) {
        g.add_edge(1 + i, 1 + (i + 1) % 5);
        g.add_edge(6 + i, 6 + (i + 1) % 5);
        g.add_edge(1 + i, 6 + i);
        g.add_edge(1 + i, 6 + (i + 1) % 5);
    }
    return g;
}

// Dodecahedron: 20 vertices, 30 edges, 3-regular, vertex-transitive (known C8-indsat)
// Equivalently GP(10, 2)
template <int W>
Graph<W> make_gp(int n, int k) {
    Graph<W> g(2 * n);
    for (int i = 0; i < n; ++i) {
        g.add_edge(i, (i + 1) % n);
        g.add_edge(i, n + i);
        g.add_edge(n + i, n + (i + k) % n);
    }
    return g;
}

template <int W>
Graph<W> make_dodecahedron() {
    return make_gp<W>(10, 2);
}

// C_a □ C_b (Cartesian product of two cycles), vertex-transitive (Cayley graph of Z_a x Z_b)
template <int W>
Graph<W> make_torus(int a, int b) {
    Graph<W> g(a * b);
    auto idx = [b](int x, int y) { return x * b + y; };
    for (int x = 0; x < a; ++x) {
        for (int y = 0; y < b; ++y) {
            g.add_edge(idx(x, y), idx((x + 1) % a, y));
            g.add_edge(idx(x, y), idx(x, (y + 1) % b));
        }
    }
    return g;
}

// Line graph L(G)
template <int W>
Graph<W> make_line_graph(const std::vector<std::pair<int,int>>& edges) {
    int m = (int)edges.size();
    Graph<W> lg(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (edges[i].first == edges[j].first ||
                edges[i].first == edges[j].second ||
                edges[i].second == edges[j].first ||
                edges[i].second == edges[j].second) {
                lg.add_edge(i, j);
            }
        }
    }
    return lg;
}

// Line graph L(K_{a, b}) (C_{2t+1}-indsat for a = b = t+1).
template <int W>
Graph<W> make_line_k_ab(int a, int b) {
    std::vector<std::pair<int,int>> edges;
    edges.reserve(a * b);
    for (int i = 0; i < a; ++i)
        for (int j = 0; j < b; ++j)
            edges.push_back({i, a + j});
    return make_line_graph<W>(edges);
}

// L(K_r) (triangular / Johnson graph J(r,2))
template <int W>
Graph<W> make_line_k_r(int r) {
    std::vector<std::pair<int,int>> edges;
    for (int i = 0; i < r; ++i)
        for (int j = i + 1; j < r; ++j)
            edges.push_back({i, j});
    return make_line_graph<W>(edges);
}

// Circulant C_n(S) where S is subset of {1, ..., n/2}
template <int W>
Graph<W> make_circulant(int n, const std::vector<int>& S) {
    Graph<W> g(n);
    for (int d : S) {
        if (d <= 0 || d > n / 2) continue;
        for (int i = 0; i < n; ++i) {
            g.add_edge(i, (i + d) % n);
        }
    }
    return g;
}

// Cayley graph on Z_a x Z_b with symmetric generator set (pairs (dx, dy))
template <int W>
Graph<W> make_cayley_zaxzb(int a, int b, const std::vector<std::pair<int,int>>& gens) {
    Graph<W> g(a * b);
    auto idx = [b](int x, int y) { return x * b + y; };
    for (auto [dx, dy] : gens) {
        int ndx = ((dx % a) + a) % a;
        int ndy = ((dy % b) + b) % b;
        if (ndx == 0 && ndy == 0) continue;
        for (int x = 0; x < a; ++x) {
            for (int y = 0; y < b; ++y) {
                g.add_edge(idx(x, y), idx((x + ndx) % a, (y + ndy) % b));
            }
        }
    }
    return g;
}

// Cayley graph on dihedral group D_n (order 2n)
// Elements: 0..n-1 are r^i, n..2n-1 are s*r^i (with s*r^i*s = r^{-i}, s^2 = 1).
// Multiplication:
//   r^i * r^j = r^{i+j}
//   r^i * (s*r^j) = s*r^{j-i}
//   (s*r^i) * r^j = s*r^{i+j}
//   (s*r^i) * (s*r^j) = r^{j-i}
// Right-Cayley graph: g connects to g*h for h in gens.
template <int W>
Graph<W> make_cayley_dn(int n, const std::vector<int>& r_gens, const std::vector<int>& sr_gens) {
    Graph<W> g(2 * n);
    for (int d : r_gens) {
        int nd = ((d % n) + n) % n;
        if (nd == 0) continue;
        for (int i = 0; i < n; ++i) {
            g.add_edge(i, (i + nd) % n);
            g.add_edge(n + i, n + (i + nd) % n);
        }
    }
    for (int j : sr_gens) {
        int nj = ((j % n) + n) % n;
        for (int i = 0; i < n; ++i) {
            // r^i * (s*r^nj) = s*r^{nj - i}
            g.add_edge(i, n + (nj - i + n) % n);
            // (s*r^i) * (s*r^nj) = r^{nj - i}
            g.add_edge(n + i, (nj - i + n) % n);
        }
    }
    return g;
}

// I-graph I(n, j, k): 2n vertices, outer ring step j, inner ring step k, spokes i <-> n+i
template <int W>
Graph<W> make_igraph(int n, int j, int k) {
    Graph<W> g(2 * n);
    for (int i = 0; i < n; ++i) {
        g.add_edge(i, (i + j) % n);
        g.add_edge(i, n + i);
        g.add_edge(n + i, n + (i + k) % n);
    }
    return g;
}

// Rose window graph R_n(a, r): 2n vertices
// Outer ring: i -- i+1
// Inner ring: (n+i) -- (n+i+a)
// Spokes: i -- (n+i) and i -- (n+i+r)
template <int W>
Graph<W> make_rose_window(int n, int a, int r) {
    Graph<W> g(2 * n);
    for (int i = 0; i < n; ++i) {
        g.add_edge(i, (i + 1) % n);
        g.add_edge(n + i, n + (i + a) % n);
        g.add_edge(i, n + i);
        g.add_edge(i, n + (i + r) % n);
    }
    return g;
}

// Metacirculant M(m, n, alpha, S_0, S_1, ..., S_{m/2})
// Vertices: (i, j) for 0 <= i < m, 0 <= j < n (idx = i*n + j).
// Automorphism rho: (i, j) -> (i, j+1 mod n)
// Automorphism sigma: (i, j) -> (i+1 mod m, alpha*j mod n)
// Edges: (i, j) ~ (i+r, j + alpha^i * s) for s in S_r.
// Here we construct simple 2-layer / m-layer circulant lifts cleanly.
template <int W>
Graph<W> make_bicirculant(int n, const std::vector<int>& s0, const std::vector<int>& s1, const std::vector<int>& s01) {
    Graph<W> g(2 * n);
    for (int d : s0) {
        int nd = ((d % n) + n) % n;
        if (nd == 0) continue;
        for (int i = 0; i < n; ++i) g.add_edge(i, (i + nd) % n);
    }
    for (int d : s1) {
        int nd = ((d % n) + n) % n;
        if (nd == 0) continue;
        for (int i = 0; i < n; ++i) g.add_edge(n + i, n + (i + nd) % n);
    }
    for (int d : s01) {
        int nd = ((d % n) + n) % n;
        for (int i = 0; i < n; ++i) g.add_edge(i, n + (i + nd) % n);
    }
    return g;
}

// Twisted bicirculant (alpha-metacirculant with m=2):
// (0, j) ~ (0, j+d) for d in s0
// (1, j) ~ (1, j + alpha*d) for d in s0 (or arbitrary s1)
// (0, j) ~ (1, j+d) for d in s01
// If alpha^2 == +-1 (mod n) and s1 = alpha*s0, the graph is vertex-transitive.
template <int W>
Graph<W> make_metacirculant_m2(int n, int alpha, const std::vector<int>& s0, const std::vector<int>& s01) {
    Graph<W> g(2 * n);
    for (int d : s0) {
        int nd = ((d % n) + n) % n;
        if (nd == 0) continue;
        int nd2 = (int)((1LL * alpha * nd) % n);
        for (int i = 0; i < n; ++i) {
            g.add_edge(i, (i + nd) % n);
            g.add_edge(n + i, n + (i + nd2) % n);
        }
    }
    for (int d : s01) {
        int nd = ((d % n) + n) % n;
        for (int i = 0; i < n; ++i) {
            g.add_edge(i, n + (i + nd) % n);
        }
    }
    return g;
}

// Cartesian product G □ H
template <int W>
Graph<W> make_cartesian_product(const Graph<W>& a, const Graph<W>& b) {
    Graph<W> g(a.n * b.n);
    for (int x1 = 0; x1 < a.n; ++x1) {
        for (int y1 = 0; y1 < b.n; ++y1) {
            int u = x1 * b.n + y1;
            for (int x2 = x1 + 1; x2 < a.n; ++x2) {
                if (a.has_edge(x1, x2)) g.add_edge(u, x2 * b.n + y1);
            }
            for (int y2 = y1 + 1; y2 < b.n; ++y2) {
                if (b.has_edge(y1, y2)) g.add_edge(u, x1 * b.n + y2);
            }
        }
    }
    return g;
}

// Strong product G boxtimes H
template <int W>
Graph<W> make_strong_product(const Graph<W>& a, const Graph<W>& b) {
    Graph<W> g(a.n * b.n);
    for (int x1 = 0; x1 < a.n; ++x1) {
        for (int y1 = 0; y1 < b.n; ++y1) {
            int u = x1 * b.n + y1;
            for (int x2 = 0; x2 < a.n; ++x2) {
                for (int y2 = 0; y2 < b.n; ++y2) {
                    int v = x2 * b.n + y2;
                    if (v <= u) continue;
                    bool ax = (x1 == x2) || a.has_edge(x1, x2);
                    bool ay = (y1 == y2) || b.has_edge(y1, y2);
                    if (ax && ay) g.add_edge(u, v);
                }
            }
        }
    }
    return g;
}

// Tensor (direct) product G × H
template <int W>
Graph<W> make_tensor_product(const Graph<W>& a, const Graph<W>& b) {
    Graph<W> g(a.n * b.n);
    for (int x1 = 0; x1 < a.n; ++x1) {
        for (int y1 = 0; y1 < b.n; ++y1) {
            int u = x1 * b.n + y1;
            for (int x2 = 0; x2 < a.n; ++x2) {
                if (!a.has_edge(x1, x2)) continue;
                for (int y2 = 0; y2 < b.n; ++y2) {
                    if (!b.has_edge(y1, y2)) continue;
                    int v = x2 * b.n + y2;
                    if (v > u) g.add_edge(u, v);
                }
            }
        }
    }
    return g;
}

// Simple cycle C_n
template <int W>
Graph<W> make_cycle(int n) {
    Graph<W> g(n);
    for (int i = 0; i < n; ++i) g.add_edge(i, (i + 1) % n);
    return g;
}

// Complete graph K_n
template <int W>
Graph<W> make_complete(int n) {
    Graph<W> g(n);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            g.add_edge(i, j);
    return g;
}

// Antiprism A_n (2n vertices, 4-regular, vertex-transitive)
// Equivalent to circulant C_{2n}(1, 2).
template <int W>
Graph<W> make_antiprism(int n) {
    return make_circulant<W>(2 * n, {1, 2});
}

// Möbius ladder M_{2n}: circulant C_{2n}(1, n)
template <int W>
Graph<W> make_mobius_ladder(int n) {
    return make_circulant<W>(2 * n, {1, n});
}

// Cayley graph on Z_n^2 with optional diagonals (e.g. king's torus, triangular torus)
// Also Z_n x Z_2m (generalized prisms/antiprisms)

// Kneser graph KG(v, 2) (complement of L(K_v)), vertex-transitive.
template <int W>
Graph<W> make_kneser_2(int v) {
    std::vector<std::pair<int,int>> pairs;
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j)
            pairs.push_back({i, j});
    int m = (int)pairs.size();
    Graph<W> g(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (pairs[i].first != pairs[j].first && pairs[i].first != pairs[j].second &&
                pairs[i].second != pairs[j].first && pairs[i].second != pairs[j].second) {
                g.add_edge(i, j);
            }
        }
    }
    return g;
}

// Johnson graph J(v, 3) (for v <= 8 => <= 56v, v=9 => 84v)
template <int W>
Graph<W> make_johnson_3(int v) {
    std::vector<int> masks;
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j)
            for (int k = j + 1; k < v; ++k)
                masks.push_back((1 << i) | (1 << j) | (1 << k));
    int m = (int)masks.size();
    Graph<W> g(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (std::popcount((unsigned)(masks[i] & masks[j])) == 2) g.add_edge(i, j);
        }
    }
    return g;
}

// Paley graph P(q) for prime q ≡ 1 mod 4
template <int W>
Graph<W> make_paley(int q) {
    std::vector<bool> qr(q, false);
    for (int i = 1; i < q; ++i) qr[(i * i) % q] = true;
    Graph<W> g(q);
    for (int i = 0; i < q; ++i)
        for (int j = i + 1; j < q; ++j)
            if (qr[(j - i + q) % q]) g.add_edge(i, j);
    return g;
}

// Hypercube Q_d (bipartite, so never C_{2t}-indsat, included for completeness/products)
template <int W>
Graph<W> make_hypercube(int d) {
    int n = 1 << d;
    Graph<W> g(n);
    for (int i = 0; i < n; ++i)
        for (int b = 0; b < d; ++b)
            g.add_edge(i, i ^ (1 << b));
    return g;
}

// Truncated / polyhedral Cayley-like graph: C_a □ P_b
template <int W>
Graph<W> make_path(int n) {
    Graph<W> g(n);
    for (int i = 0; i < n - 1; ++i) g.add_edge(i, i + 1);
    return g;
}

// Complement of G
template <int W>
Graph<W> make_complement(const Graph<W>& g) {
    Graph<W> c(g.n);
    for (int i = 0; i < g.n; ++i)
        for (int j = i + 1; j < g.n; ++j)
            if (!g.has_edge(i, j)) c.add_edge(i, j);
    return c;
}

// Power of cycle C_n^r
template <int W>
Graph<W> make_cycle_power(int n, int r) {
    std::vector<int> s;
    for (int d = 1; d <= r; ++d) s.push_back(d);
    return make_circulant<W>(n, s);
}

// Placeholder for Cayley graphs on small non-abelian groups (A_4, S_4, A_5, SL(2,p)).
// Generalized Choi graph G_q (arXiv:2608.24202):
// m blocks of size 4, vertices (i, a, b) -> i*4 + a*2 + b.
// Standard Choi has m = 2q, intra-block matching (a,0)-(a,1), inter-block (i,a,b)-(i+1,c,d) iff b == c.
template <int W>
Graph<W> make_choi(int m, int twist_perm = 0) {
    // twist_perm: 0=identity, 1=swap a, 2=swap b, 3=flip both a,b, 4=swap a<->b
    Graph<W> g(4 * m);
    auto vtx = [m](int i, int a, int b) {
        int ii = ((i % m) + m) % m;
        return ii * 4 + (a << 1) + b;
    };
    auto apply_twist = [twist_perm](int a, int b) -> std::pair<int,int> {
        switch (twist_perm) {
            case 1: return {a ^ 1, b};
            case 2: return {a, b ^ 1};
            case 3: return {a ^ 1, b ^ 1};
            case 4: return {b, a};
            case 5: return {b ^ 1, a};
            case 6: return {b, a ^ 1};
            case 7: return {b ^ 1, a ^ 1};
            default: return {a, b};
        }
    };
    for (int i = 0; i < m; ++i) {
        // Intra-block matching: (a,0) -- (a,1)
        g.add_edge(vtx(i, 0, 0), vtx(i, 0, 1));
        g.add_edge(vtx(i, 1, 0), vtx(i, 1, 1));
        // Inter-block: i^{ab} -- (i+1)^{cd} iff b == c (with twist at seam i = m-1)
        for (int a = 0; a < 2; ++a) {
            for (int b = 0; b < 2; ++b) {
                for (int d = 0; d < 2; ++d) {
                    int c = b;
                    int tc = c, td = d;
                    if (i == m - 1 && twist_perm != 0) {
                        std::tie(tc, td) = apply_twist(c, d);
                    }
                    g.add_edge(vtx(i, a, b), vtx(i + 1, tc, td));
                }
            }
        }
    }
    return g;
}

// Generic block-ring graph BR(m, s, intra_mask, inter_mask):
// m blocks of size s (0 <= i < m, 0 <= u < s, vertex = i*s + u).
// intra_mask: edges u < v inside each block (bit index mapped by unordered pair order).
// inter_mask: directed edges (u in B_i, v in B_{i+1}), bit = u*s + v.
// Supports s up to 5 (for s=4: 6 intra bits, 16 inter bits; for s=3: 3 intra bits, 9 inter bits; for s=2: 1 intra, 4 inter).
template <int W>
Graph<W> make_block_ring(int m, int s, uint32_t intra_mask, uint32_t inter_mask, int seam_perm_idx = -1, const std::vector<int>& seam_perm = {}) {
    Graph<W> g(m * s);
    for (int i = 0; i < m; ++i) {
        int base = i * s;
        int bit = 0;
        for (int u = 0; u < s; ++u) {
            for (int v = u + 1; v < s; ++v) {
                if ((intra_mask >> bit) & 1U) g.add_edge(base + u, base + v);
                ++bit;
            }
        }
        int next_base = ((i + 1) % m) * s;
        bool use_seam = (i == m - 1 && seam_perm_idx >= 0 && (int)seam_perm.size() == s);
        for (int u = 0; u < s; ++u) {
            for (int v = 0; v < s; ++v) {
                if ((inter_mask >> (u * s + v)) & 1U) {
                    int tv = use_seam ? seam_perm[v] : v;
                    g.add_edge(base + u, next_base + tv);
                }
            }
        }
    }
    return g;
}

// Helper to get exact orbit representatives under block-rotation i -> i+1 (mod m)
inline void block_ring_reps(int m, int s,
                            std::vector<int>& v_reps,
                            std::vector<std::pair<int,int>>& e_reps,
                            std::vector<std::pair<int,int>>& ne_reps,
                            uint32_t intra_mask, uint32_t inter_mask) {
    v_reps.clear();
    e_reps.clear();
    ne_reps.clear();
    for (int u = 0; u < s; ++u) v_reps.push_back(u);
    int bit = 0;
    for (int u = 0; u < s; ++u) {
        for (int v = u + 1; v < s; ++v) {
            if ((intra_mask >> bit) & 1U) e_reps.push_back({u, v});
            else ne_reps.push_back({u, v});
            ++bit;
        }
    }
    for (int d = 1; d <= m / 2; ++d) {
        // If m is even and d == m/2, (0,u)-(d,v) and (0,v)-(d,u) share an orbit under shift by m/2.
        bool half_step = (m % 2 == 0 && d == m / 2);
        for (int u = 0; u < s; ++u) {
            for (int v = 0; v < s; ++v) {
                if (half_step && v < u) continue;
                bool is_edge = (d == 1) && (((inter_mask >> (u * s + v)) & 1U) != 0);
                // Careful if m == 2 (then d=1 is also half_step): handle cleanly
                if (m == 2 && d == 1) {
                    is_edge = (((inter_mask >> (u * s + v)) & 1U) != 0) ||
                              (((inter_mask >> (v * s + u)) & 1U) != 0);
                }
                if (is_edge) e_reps.push_back({u, d * s + v});
                else ne_reps.push_back({u, d * s + v});
            }
        }
    }
}

// Generalized Sierpinski / Flower snark J_n (n odd >= 5, 4n vertices, cubic)
template <int W>
Graph<W> make_flower_snark(int m) {
    // 4m vertices: a_i (0..m-1), b_i (m..2m-1), c_i (2m..3m-1), d_i (3m..4m-1)
    Graph<W> g(4 * m);
    for (int i = 0; i < m; ++i) {
        g.add_edge(i, m + i);
        g.add_edge(i, 2 * m + i);
        g.add_edge(i, 3 * m + i);
        g.add_edge(m + i, m + (i + 1) % m);
        if (i < m - 1) {
            g.add_edge(2 * m + i, 2 * m + i + 1);
            g.add_edge(3 * m + i, 3 * m + i + 1);
        } else {
            g.add_edge(2 * m + m - 1, 3 * m + 0);
            g.add_edge(3 * m + m - 1, 2 * m + 0);
        }
    }
    return g;
}

} // namespace indsat
