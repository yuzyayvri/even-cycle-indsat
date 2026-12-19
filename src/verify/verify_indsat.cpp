#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace indsat {

static constexpr int MAX_N_LIMIT = 512;
static constexpr int MAX_K_LIMIT = 64;

// ============================================================================
// Multi-word fixed-size bitset
// ============================================================================
template <std::size_t W>
struct Bitset {
    static constexpr int MAX_BITS = static_cast<int>(W * 64);
    std::array<uint64_t, W> w{};

    constexpr Bitset() = default;

    static constexpr Bitset single(int b) noexcept {
        Bitset r;
        if constexpr (W == 1) {
            r.w[0] = uint64_t{1} << b;
        } else {
            r.w[b >> 6] = uint64_t{1} << (b & 63);
        }
        return r;
    }

    constexpr void set(int b) noexcept {
        if constexpr (W == 1) {
            w[0] |= uint64_t{1} << b;
        } else {
            w[b >> 6] |= uint64_t{1} << (b & 63);
        }
    }

    constexpr void clear(int b) noexcept {
        if constexpr (W == 1) {
            w[0] &= ~(uint64_t{1} << b);
        } else {
            w[b >> 6] &= ~(uint64_t{1} << (b & 63));
        }
    }

    constexpr bool test(int b) const noexcept {
        if constexpr (W == 1) {
            return (w[0] >> b) & 1u;
        } else {
            return (w[b >> 6] >> (b & 63)) & 1u;
        }
    }

    constexpr bool empty() const noexcept {
        if constexpr (W == 1) {
            return w[0] == 0;
        } else {
            uint64_t acc = 0;
            for (std::size_t i = 0; i < W; ++i) acc |= w[i];
            return acc == 0;
        }
    }

    constexpr bool any() const noexcept { return !empty(); }

    constexpr int count() const noexcept {
        int c = 0;
        for (std::size_t i = 0; i < W; ++i) c += std::popcount(w[i]);
        return c;
    }

    constexpr int first() const noexcept {
        for (std::size_t i = 0; i < W; ++i) {
            if (w[i]) return static_cast<int>((i << 6) + std::countr_zero(w[i]));
        }
        return -1;
    }

    constexpr Bitset& operator|=(const Bitset& o) noexcept {
        for (std::size_t i = 0; i < W; ++i) w[i] |= o.w[i];
        return *this;
    }
    constexpr Bitset& operator&=(const Bitset& o) noexcept {
        for (std::size_t i = 0; i < W; ++i) w[i] &= o.w[i];
        return *this;
    }
    constexpr Bitset operator|(const Bitset& o) const noexcept {
        Bitset r;
        for (std::size_t i = 0; i < W; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    constexpr Bitset operator&(const Bitset& o) const noexcept {
        Bitset r;
        for (std::size_t i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    constexpr Bitset andnot(const Bitset& o) const noexcept {
        // (*this) & ~o
        Bitset r;
        for (std::size_t i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    constexpr bool intersects(const Bitset& o) const noexcept {
        if constexpr (W == 1) {
            return (w[0] & o.w[0]) != 0;
        } else {
            uint64_t acc = 0;
            for (std::size_t i = 0; i < W; ++i) acc |= (w[i] & o.w[i]);
            return acc != 0;
        }
    }

    template <typename Fn>
    void for_each(Fn&& fn) const {
        for (std::size_t i = 0; i < W; ++i) {
            uint64_t x = w[i];
            while (x) {
                int b = std::countr_zero(x);
                fn(static_cast<int>((i << 6) + b));
                x &= x - 1;
            }
        }
    }
};

// ============================================================================
// Graph representation (validated simple undirected graph)
// ============================================================================
struct Graph {
    int n = 0;
    int m = 0;
    std::vector<std::pair<int, int>> edges; // canonical u < v, sorted
    std::vector<std::vector<uint8_t>> mat;  // n x n symmetric, 0 diagonal
    std::vector<std::vector<int>> nbrs;     // sorted adjacency lists
    std::string source_info;

    void finalize_from_edges(int num_v, std::vector<std::pair<int, int>> raw_edges) {
        if (num_v < 0 || num_v > MAX_N_LIMIT) {
            throw std::runtime_error("Vertex count n=" + std::to_string(num_v) +
                                     " out of supported range [0, " +
                                     std::to_string(MAX_N_LIMIT) + "]");
        }
        n = num_v;
        mat.assign(n, std::vector<uint8_t>(n, 0));
        nbrs.assign(n, {});
        edges.clear();
        edges.reserve(raw_edges.size());
        for (auto [u, v] : raw_edges) {
            if (u < 0 || u >= n || v < 0 || v >= n) {
                throw std::runtime_error("Vertex index out of bounds: (" +
                                         std::to_string(u) + ", " + std::to_string(v) +
                                         ") for n=" + std::to_string(n));
            }
            if (u == v) {
                throw std::runtime_error("Self-loop detected at vertex " + std::to_string(u));
            }
            if (u > v) std::swap(u, v);
            if (mat[u][v]) {
                throw std::runtime_error("Duplicate edge detected: (" +
                                         std::to_string(u) + ", " + std::to_string(v) + ")");
            }
            mat[u][v] = mat[v][u] = 1;
            edges.emplace_back(u, v);
        }
        std::sort(edges.begin(), edges.end());
        m = static_cast<int>(edges.size());
        for (auto [u, v] : edges) {
            nbrs[u].push_back(v);
            nbrs[v].push_back(u);
        }
    }

    bool has_edge(int u, int v) const noexcept { return mat[u][v] != 0; }
};

// ============================================================================
// Parsing: edgelist, graph6, adjacency matrix
// ============================================================================
enum class InputFormat { Auto, EdgeList, Graph6, AdjMatrix };
enum class Indexing { Auto, Zero, One };

static std::string trim(std::string_view s) {
    while (!s.empty() && (s.front() == ' ' || s.front() == '\t' || s.front() == '\r' || s.front() == '\n'))
        s.remove_prefix(1);
    while (!s.empty() && (s.back() == ' ' || s.back() == '\t' || s.back() == '\r' || s.back() == '\n'))
        s.remove_suffix(1);
    return std::string(s);
}

static Graph parse_graph6(const std::string& raw_line) {
    std::string s = trim(raw_line);
    if (s.rfind(">>graph6<<", 0) == 0) {
        s = s.substr(10);
    }
    if (s.empty()) throw std::runtime_error("Empty graph6 string");
    for (unsigned char c : s) {
        if (c < 63 || c > 126) {
            throw std::runtime_error("Invalid character in graph6 string (ASCII " +
                                     std::to_string(static_cast<int>(c)) + ")");
        }
    }
    std::size_t idx = 0;
    int n = 0;
    int c0 = static_cast<unsigned char>(s[idx++]) - 63;
    if (c0 < 63) {
        n = c0;
    } else {
        if (idx + 3 > s.size()) throw std::runtime_error("Truncated graph6 header");
        int c1 = static_cast<unsigned char>(s[idx]) - 63;
        if (c1 < 63) {
            n = (c1 << 12) | ((static_cast<unsigned char>(s[idx + 1]) - 63) << 6) |
                (static_cast<unsigned char>(s[idx + 2]) - 63);
            idx += 3;
        } else {
            idx++;
            if (idx + 6 > s.size()) throw std::runtime_error("Truncated 64-bit graph6 header");
            uint64_t big = 0;
            for (int i = 0; i < 6; ++i) {
                big = (big << 6) | static_cast<uint64_t>(static_cast<unsigned char>(s[idx++]) - 63);
            }
            if (big > static_cast<uint64_t>(MAX_N_LIMIT)) {
                throw std::runtime_error("Graph6 n=" + std::to_string(big) + " exceeds MAX_N_LIMIT");
            }
            n = static_cast<int>(big);
        }
    }
    if (n > MAX_N_LIMIT) {
        throw std::runtime_error("Graph6 n=" + std::to_string(n) + " exceeds MAX_N_LIMIT");
    }
    uint64_t need_bits = static_cast<uint64_t>(n) * (n - 1) / 2;
    uint64_t need_bytes = (need_bits + 5) / 6;
    if (idx + need_bytes != s.size()) {
        throw std::runtime_error("Graph6 length mismatch: expected " + std::to_string(need_bytes) +
                                 " payload bytes for n=" + std::to_string(n) + ", got " +
                                 std::to_string(s.size() - idx));
    }
    std::vector<std::pair<int, int>> edges;
    uint64_t bitpos = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            uint64_t byte_idx = idx + (bitpos / 6);
            int shift = 5 - static_cast<int>(bitpos % 6);
            int val = static_cast<unsigned char>(s[byte_idx]) - 63;
            if ((val >> shift) & 1) {
                edges.emplace_back(i, j);
            }
            ++bitpos;
        }
    }
    // Check padding bits are 0
    while (bitpos < need_bytes * 6) {
        uint64_t byte_idx = idx + (bitpos / 6);
        int shift = 5 - static_cast<int>(bitpos % 6);
        int val = static_cast<unsigned char>(s[byte_idx]) - 63;
        if ((val >> shift) & 1) {
            throw std::runtime_error("Non-zero padding bit in graph6 string");
        }
        ++bitpos;
    }
    Graph g;
    g.finalize_from_edges(n, std::move(edges));
    g.source_info = "graph6";
    return g;
}

static Graph parse_edgelist(const std::vector<std::string>& lines, Indexing indexing) {
    if (lines.empty()) throw std::runtime_error("Empty edge list input");
    std::istringstream hdr(lines[0]);
    int n = -1, m = -1;
    std::string extra;
    if (!(hdr >> n >> m) || (hdr >> extra)) {
        throw std::runtime_error("Invalid edge list header (expected 'n m'): " + lines[0]);
    }
    if (n < 0 || n > MAX_N_LIMIT || m < 0) {
        throw std::runtime_error("Invalid n or m in edge list header: n=" + std::to_string(n) +
                                 " m=" + std::to_string(m));
    }
    std::vector<std::pair<int, int>> raw;
    raw.reserve(static_cast<std::size_t>(m));
    int min_v = std::numeric_limits<int>::max();
    int max_v = std::numeric_limits<int>::min();
    for (std::size_t i = 1; i < lines.size(); ++i) {
        std::istringstream ls(lines[i]);
        int u = 0, v = 0;
        if (!(ls >> u >> v) || (ls >> extra)) {
            throw std::runtime_error("Invalid edge line " + std::to_string(i + 1) + ": " + lines[i]);
        }
        min_v = std::min(min_v, std::min(u, v));
        max_v = std::max(max_v, std::max(u, v));
        raw.emplace_back(u, v);
    }
    if (static_cast<int>(raw.size()) != m) {
        throw std::runtime_error("Edge count mismatch: header claims m=" + std::to_string(m) +
                                 ", found " + std::to_string(raw.size()) + " edges");
    }
    bool shift_one = false;
    if (!raw.empty()) {
        if (indexing == Indexing::One) {
            shift_one = true;
        } else if (indexing == Indexing::Zero) {
            shift_one = false;
        } else {
            if (min_v == 0) {
                shift_one = false;
            } else if (min_v >= 1 && max_v == n) {
                shift_one = true;
                std::cerr << "[info] Auto-detected 1-indexed edge list; shifting vertices by -1.\n";
            } else {
                shift_one = false;
            }
        }
    }
    if (shift_one) {
        for (auto& [u, v] : raw) {
            --u;
            --v;
        }
    }
    Graph g;
    g.finalize_from_edges(n, std::move(raw));
    g.source_info = "edgelist";
    return g;
}

static Graph parse_adj_matrix(const std::vector<std::string>& lines) {
    if (lines.empty()) throw std::runtime_error("Empty adjacency matrix input");
    std::size_t start = 0;
    int n = -1;
    // Check if first line is a single integer header n matching remaining row count
    {
        std::istringstream ls(lines[0]);
        std::string tok, extra;
        if ((ls >> tok) && !(ls >> extra)) {
            bool all_digits = !tok.empty() && tok.size() <= 6 &&
                              std::all_of(tok.begin(), tok.end(), [](unsigned char c) {
                                  return c >= '0' && c <= '9';
                              });
            if (all_digits && lines.size() > 1) {
                int parsed_n = std::stoi(tok);
                if (parsed_n == static_cast<int>(lines.size()) - 1) {
                    n = parsed_n;
                    start = 1;
                }
            }
        }
    }
    std::vector<std::vector<int>> rows;
    for (std::size_t i = start; i < lines.size(); ++i) {
        const std::string& line = lines[i];
        std::vector<int> row;
        bool has_space = line.find_first_of(" \t") != std::string::npos;
        if (has_space) {
            std::istringstream ls(line);
            int val = 0;
            while (ls >> val) {
                if (val != 0 && val != 1) {
                    throw std::runtime_error("Non-binary entry in adjacency matrix: " + std::to_string(val));
                }
                row.push_back(val);
            }
            if (!ls.eof()) {
                throw std::runtime_error("Invalid token in adjacency matrix line: " + line);
            }
        } else {
            for (char c : line) {
                if (c != '0' && c != '1') {
                    throw std::runtime_error(std::string("Non-binary char in adjacency matrix: ") + c);
                }
                row.push_back(c - '0');
            }
        }
        rows.push_back(std::move(row));
    }
    if (n < 0) n = static_cast<int>(rows.size());
    if (static_cast<int>(rows.size()) != n) {
        throw std::runtime_error("Adjacency matrix row count mismatch: expected " +
                                 std::to_string(n) + ", got " + std::to_string(rows.size()));
    }
    for (int i = 0; i < n; ++i) {
        if (static_cast<int>(rows[i].size()) != n) {
            throw std::runtime_error("Adjacency matrix row " + std::to_string(i) +
                                     " has length " + std::to_string(rows[i].size()) +
                                     ", expected " + std::to_string(n));
        }
    }
    std::vector<std::pair<int, int>> edges;
    for (int i = 0; i < n; ++i) {
        if (rows[i][i] != 0) {
            throw std::runtime_error("Self-loop (non-zero diagonal) at vertex " + std::to_string(i));
        }
        for (int j = i + 1; j < n; ++j) {
            if (rows[i][j] != rows[j][i]) {
                throw std::runtime_error("Adjacency matrix is not symmetric at (" +
                                         std::to_string(i) + ", " + std::to_string(j) + ")");
            }
            if (rows[i][j]) edges.emplace_back(i, j);
        }
    }
    Graph g;
    g.finalize_from_edges(n, std::move(edges));
    g.source_info = "adjmatrix";
    return g;
}

static bool looks_like_adj_matrix(const std::vector<std::string>& lines) {
    if (lines.empty()) return false;
    // Pattern 1: single integer n followed by n lines of 0/1
    {
        std::istringstream ls(lines[0]);
        std::string tok, extra;
        if ((ls >> tok) && !(ls >> extra) && !tok.empty() && tok.size() <= 6 &&
            std::all_of(tok.begin(), tok.end(), [](unsigned char c) { return c >= '0' && c <= '9'; })) {
            if (lines.size() >= 2) {
                int n = std::stoi(tok);
                if (n >= 1 && static_cast<int>(lines.size()) - 1 == n) {
                    bool ok = true;
                    for (char c : lines[1]) {
                        if (c != '0' && c != '1' && c != ' ' && c != '\t') {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) return true;
                }
            }
        }
    }
    // Pattern 2: n lines each of 0/1 with n tokens
    std::size_t n = lines.size();
    bool all_binary = true;
    for (const auto& line : lines) {
        for (char c : line) {
            if (c != '0' && c != '1' && c != ' ' && c != '\t') {
                all_binary = false;
                break;
            }
        }
        if (!all_binary) break;
    }
    if (all_binary) {
        const auto& l0 = lines[0];
        bool has_space = l0.find_first_of(" \t") != std::string::npos;
        if (has_space) {
            std::istringstream ls(l0);
            std::size_t cnt = 0;
            int val = 0;
            while (ls >> val) ++cnt;
            if (cnt == n) return true;
        } else if (l0.size() == n) {
            return true;
        }
    }
    return false;
}

static Graph read_graph(std::istream& in, InputFormat fmt, Indexing indexing) {
    std::vector<std::string> lines;
    std::string line;
    while (std::getline(in, line)) {
        std::string t = trim(line);
        if (t.empty()) continue;
        if (t[0] == '#') continue;
        lines.push_back(std::move(t));
    }
    if (lines.empty()) throw std::runtime_error("Empty graph input");

    if (fmt == InputFormat::Graph6) {
        if (lines.size() != 1) throw std::runtime_error("Expected single line for graph6 input");
        return parse_graph6(lines[0]);
    }
    if (fmt == InputFormat::EdgeList) {
        return parse_edgelist(lines, indexing);
    }
    if (fmt == InputFormat::AdjMatrix) {
        return parse_adj_matrix(lines);
    }
    // Auto-detect
    if (lines.size() == 1) {
        if (lines[0].rfind(">>graph6<<", 0) == 0) return parse_graph6(lines[0]);
        std::istringstream ls(lines[0]);
        int n = -1, m = -1;
        std::string extra;
        if ((ls >> n >> m) && !(ls >> extra) && n >= 0 && m == 0) {
            return parse_edgelist(lines, indexing);
        }
        return parse_graph6(lines[0]);
    }
    if (looks_like_adj_matrix(lines)) {
        return parse_adj_matrix(lines);
    }
    return parse_edgelist(lines, indexing);
}

// ============================================================================
// Exact witness checker (O(k^2), completely independent of search logic)
// ============================================================================
static bool is_induced_cycle_in_modified(const Graph& g, int k, const std::vector<int>& cyc,
                                         int flip_u, int flip_v) {
    if (static_cast<int>(cyc.size()) != k || k < 3) return false;
    for (int i = 0; i < k; ++i) {
        int v = cyc[i];
        if (v < 0 || v >= g.n) return false;
        for (int j = i + 1; j < k; ++j) {
            if (cyc[j] == v) return false;
        }
    }
    for (int i = 0; i < k; ++i) {
        int a = cyc[i];
        for (int j = i + 1; j < k; ++j) {
            int b = cyc[j];
            bool adj = g.has_edge(a, b);
            if (flip_u >= 0 && ((a == flip_u && b == flip_v) || (a == flip_v && b == flip_u))) {
                adj = !adj;
            }
            bool want = (j == i + 1) || (i == 0 && j == k - 1);
            if (adj != want) return false;
        }
    }
    return true;
}

static bool is_induced_cycle_in_G(const Graph& g, int k, const std::vector<int>& cyc) {
    return is_induced_cycle_in_modified(g, k, cyc, -1, -1);
}

static bool cycle_contains_edge(const std::vector<int>& cyc, int u, int v) {
    int k = static_cast<int>(cyc.size());
    for (int i = 0; i < k; ++i) {
        int a = cyc[i];
        int b = cyc[(i + 1) % k];
        if ((a == u && b == v) || (a == v && b == u)) return true;
    }
    return false;
}

static bool cycle_contains_both(const std::vector<int>& cyc, int u, int v) {
    bool has_u = false, has_v = false;
    for (int x : cyc) {
        if (x == u) has_u = true;
        if (x == v) has_v = true;
    }
    return has_u && has_v;
}

// Canonicalize cycle starting at smallest vertex, with second < last
static std::vector<int> canonical_cycle(const std::vector<int>& cyc) {
    int k = static_cast<int>(cyc.size());
    if (k == 0) return {};
    int min_pos = 0;
    for (int i = 1; i < k; ++i) {
        if (cyc[i] < cyc[min_pos]) min_pos = i;
    }
    int next_v = cyc[(min_pos + 1) % k];
    int prev_v = cyc[(min_pos + k - 1) % k];
    std::vector<int> out;
    out.reserve(k);
    if (next_v < prev_v) {
        for (int i = 0; i < k; ++i) out.push_back(cyc[(min_pos + i) % k]);
    } else {
        for (int i = 0; i < k; ++i) out.push_back(cyc[(min_pos + k - i) % k]);
    }
    return out;
}

// ============================================================================
// Fast bitset verifier engine (templated on word count W)
// ============================================================================
template <std::size_t W>
class FastSolver {
    using BS = Bitset<W>;

    int n = 0;
    int k = 0;
    std::vector<BS> adj;
    std::vector<BS> gt; // gt[v] = {x : v < x < n}
    std::array<int, MAX_K_LIMIT + 1> path{};
    std::array<int, MAX_K_LIMIT + 1> p1_buf{};
    std::array<int, MAX_K_LIMIT + 1> p2_buf{};

    BS expand(const BS& s) const noexcept {
        BS r{};
        s.for_each([&](int x) { r |= adj[x]; });
        return r;
    }

    // Core primitive:
    // Find induced path p[0..L] of L >= 2 edges with:
    //   p[0] = start, p[L] in ends, p[1..L-1] in open.
    // Preconditions:
    //   start not in open, start not in ends,
    //   open and ends disjoint,
    //   adj[start] and ends disjoint.
    // If first_min >= 0, also require p[1] >= first_min.
    bool dfs_path_to_set(int step, int L, int u, const BS& cur_open, const BS& cur_ends,
                         std::array<int, MAX_K_LIMIT + 1>& out_path) {
        int rem = L - step;
        if (rem == 1) {
            BS c = adj[u] & cur_ends;
            if (c.any()) {
                out_path[L] = c.first();
                return true;
            }
            return false;
        }
        if (rem == 2) {
            BS next_ends = cur_ends.andnot(adj[u]);
            if (next_ends.empty()) return false;
            BS cands = adj[u] & cur_open;
            if (cands.empty()) return false;
            bool found = false;
            cands.for_each([&](int w) {
                if (found) return;
                BS e = adj[w] & next_ends;
                if (e.any()) {
                    out_path[step + 1] = w;
                    out_path[L] = e.first();
                    found = true;
                }
            });
            return found;
        }
        // rem >= 3
        BS next_open = cur_open.andnot(adj[u]);
        BS next_ends = cur_ends.andnot(adj[u]);
        if (next_ends.empty() || next_open.empty()) return false;
        if (next_open.count() < rem - 2) return false;

        // Backward reachability layers:
        // r[0] = next_ends (candidates for out_path[L])
        // r[d] = N(r[d-1]) & next_open (candidates for out_path[L-d]), for d = 1..rem-2
        BS r_cur = next_ends;
        for (int d = 1; d <= rem - 2; ++d) {
            r_cur = expand(r_cur) & next_open;
            if (r_cur.empty()) return false;
        }
        // out_path[step+1] must be in (adj[u] & cur_open) AND adjacent to r_cur (= r[rem-2])
        BS cands = expand(r_cur) & (adj[u] & cur_open);
        if (cands.empty()) return false;

        bool found = false;
        cands.for_each([&](int w) {
            if (found) return;
            out_path[step + 1] = w;
            if (dfs_path_to_set(step + 1, L, w, next_open, next_ends, out_path)) {
                found = true;
            }
        });
        return found;
    }

    bool find_path_to_set(int start, const BS& ends, int L, const BS& open,
                          std::array<int, MAX_K_LIMIT + 1>& out_path, int first_min = -1) {
        if (L < 2) return false;
        if (ends.empty() || open.empty()) return false;
        out_path[0] = start;
        BS cands = adj[start] & open;
        if (first_min >= 0) {
            if (first_min >= n) return false;
            cands &= (gt[first_min] | BS::single(first_min));
        }
        if (cands.empty()) return false;
        if (L == 2) {
            bool found = false;
            cands.for_each([&](int w) {
                if (found) return;
                BS e = adj[w] & ends;
                if (e.any()) {
                    out_path[1] = w;
                    out_path[2] = e.first();
                    found = true;
                }
            });
            return found;
        }
        BS next_open = open.andnot(adj[start]);
        if (next_open.count() < L - 2) return false;
        // Backward reachability filter for p[1]
        BS r_cur = ends;
        for (int d = 1; d <= L - 2; ++d) {
            r_cur = expand(r_cur) & next_open;
            if (r_cur.empty()) return false;
        }
        cands &= expand(r_cur);
        if (cands.empty()) return false;
        bool found = false;
        cands.for_each([&](int w) {
            if (found) return;
            out_path[1] = w;
            if (dfs_path_to_set(1, L, w, next_open, ends, out_path)) {
                found = true;
            }
        });
        return found;
    }

    bool find_induced_path(int s, int t, int L, const BS& interior,
                           std::array<int, MAX_K_LIMIT + 1>& out_path, int first_min = -1) {
        BS ends = BS::single(t);
        return find_path_to_set(s, ends, L, interior, out_path, first_min);
    }

    // For del-sat: enumerate induced paths p1[0..a] from u to v in G - uv
    // (length a >= 2), tracking closed neighborhood of interior vertices {p1[1..a-1]}.
    // When p1 is completed, search for internally disjoint induced path p2[0..k-a]
    // from u to v with no cross edges to {p1[1..a-1]}.
    bool dfs_del_p1(int step, int a, int b, int u, int v, int cur,
                    const BS& cur_open, const BS& cur_ends, const BS& allowed_p2,
                    std::vector<int>& out_cyc) {
        int rem = a - step;
        if (rem == 1) {
            if (!cur_ends.test(v)) return false;
            if (!adj[cur].test(v)) return false;
            // p1[0..a] complete: u, p1[1..a-1], v.
            // Need p2[0..b] in allowed_p2 (note allowed_p2 already excludes p1[1..a-1] and their nbrs).
            // WAIT: when step == a-1, cur = p1[a-1], so allowed_p2 must also exclude cur and adj[cur]!
            BS p2_int = allowed_p2.andnot(adj[cur]);
            p2_int.clear(cur);
            p2_int.clear(u);
            p2_int.clear(v);
            int first_min = (a == b) ? (p1_buf[1] + 1) : -1;
            if (find_induced_path(u, v, b, p2_int, p2_buf, first_min)) {
                out_cyc.clear();
                out_cyc.reserve(k);
                out_cyc.push_back(u);
                for (int i = 1; i < a; ++i) out_cyc.push_back(p1_buf[i]);
                out_cyc.push_back(v);
                for (int i = b - 1; i >= 1; --i) out_cyc.push_back(p2_buf[i]);
                return true;
            }
            return false;
        }
        // rem >= 2
        BS next_open = cur_open.andnot(adj[cur]);
        BS next_ends = cur_ends.andnot(adj[cur]);
        if (next_ends.empty() || next_open.empty()) return false;
        if (next_open.count() < rem - 1) return false;

        // Update allowed_p2 by excluding cur and N(cur) (cur = p1[step], step >= 1)
        BS next_p2 = allowed_p2.andnot(adj[cur]);
        next_p2.clear(cur);
        // Quick pruning: p2 needs b-1 interior vertices in next_p2
        if (next_p2.count() < b - 1) return false;

        // Backward reachability for p1 from {v} through next_open
        BS cands{};
        if (rem == 2) {
            cands = adj[cur] & cur_open & expand(next_ends);
        } else {
            BS r2 = next_ends;
            for (int d = 1; d <= rem - 2; ++d) {
                r2 = expand(r2) & next_open;
                if (r2.empty()) return false;
            }
            cands = adj[cur] & cur_open & expand(r2);
        }
        if (cands.empty()) return false;

        bool found = false;
        cands.for_each([&](int w) {
            if (found) return;
            p1_buf[step + 1] = w;
            if (dfs_del_p1(step + 1, a, b, u, v, w, next_open, next_ends, next_p2, out_cyc)) {
                found = true;
            }
        });
        return found;
    }

public:
    explicit FastSolver(const Graph& g, int target_k) : n(g.n), k(target_k), adj(g.n), gt(g.n) {
        for (int u = 0; u < n; ++u) {
            for (int v : g.nbrs[u]) adj[u].set(v);
            for (int x = u + 1; x < n; ++x) gt[u].set(x);
        }
    }

    bool find_free_violation(std::vector<int>& out_cyc) {
        if (k < 3 || k > n) return false;
        if (k == 3) {
            for (int u = 0; u < n; ++u) {
                BS nu = adj[u] & gt[u];
                bool found = false;
                nu.for_each([&](int v) {
                    if (found) return;
                    BS common = adj[u] & adj[v] & gt[v];
                    if (common.any()) {
                        out_cyc = {u, v, common.first()};
                        found = true;
                    }
                });
                if (found) return true;
            }
            return false;
        }
        // k >= 4: pick min vertex s, first neighbor v1 > s, last neighbor v_{k-1} > v1
        for (int s = 0; s < n; ++s) {
            BS base_open = gt[s].andnot(adj[s]);
            BS s_nbrs = adj[s] & gt[s];
            if (s_nbrs.count() < 2) continue;
            bool found = false;
            s_nbrs.for_each([&](int v1) {
                if (found) return;
                // ends = N(s) & {x > v1} & ~N(v1)
                BS ends = (s_nbrs & gt[v1]).andnot(adj[v1]);
                if (ends.empty()) return;
                if (find_path_to_set(v1, ends, k - 2, base_open, path)) {
                    out_cyc.clear();
                    out_cyc.reserve(k);
                    out_cyc.push_back(s);
                    for (int i = 0; i <= k - 2; ++i) out_cyc.push_back(path[i]);
                    found = true;
                }
            });
            if (found) return true;
        }
        return false;
    }

    // For non-edge (u, v): find induced P_k (k-1 edges) from u to v in G
    bool check_add_sat_pair(int u, int v, std::vector<int>& out_cyc) {
        if (k < 3 || k > n) return false;
        BS interior{};
        for (int x = 0; x < n; ++x) interior.set(x);
        interior.clear(u);
        interior.clear(v);
        if (find_induced_path(u, v, k - 1, interior, path)) {
            out_cyc.clear();
            out_cyc.reserve(k);
            for (int i = 0; i <= k - 1; ++i) out_cyc.push_back(path[i]);
            return true;
        }
        return false;
    }

    // For edge (u, v): find induced C_k in G - uv containing both u and v
    bool check_del_sat_pair(int u, int v, std::vector<int>& out_cyc) {
        if (k < 4 || k > n) return false;
        BS all_int{};
        for (int x = 0; x < n; ++x) all_int.set(x);
        all_int.clear(u);
        all_int.clear(v);

        int max_a = k / 2;
        for (int a = 2; a <= max_a; ++a) {
            int b = k - a;
            if (a == 2) {
                BS common = adj[u] & adj[v];
                if (common.empty()) continue;
                bool found = false;
                common.for_each([&](int p1) {
                    if (found) return;
                    BS p2_int = all_int.andnot(adj[p1]);
                    p2_int.clear(p1);
                    int first_min = (a == b) ? (p1 + 1) : -1;
                    if (find_induced_path(u, v, b, p2_int, p2_buf, first_min)) {
                        out_cyc.clear();
                        out_cyc.reserve(k);
                        out_cyc.push_back(u);
                        out_cyc.push_back(p1);
                        out_cyc.push_back(v);
                        for (int i = b - 1; i >= 1; --i) out_cyc.push_back(p2_buf[i]);
                        found = true;
                    }
                });
                if (found) return true;
            } else {
                // a >= 3: choose p1[1] in N(u) \ ({v} U N(v))
                BS p1_first = (adj[u] & all_int).andnot(adj[v]);
                if (p1_first.empty()) continue;
                BS p1_open = all_int.andnot(adj[u]);
                BS p1_ends = BS::single(v);
                p1_buf[0] = u;
                bool found = false;
                p1_first.for_each([&](int p1) {
                    if (found) return;
                    p1_buf[1] = p1;
                    BS next_p2 = all_int.andnot(adj[p1]);
                    next_p2.clear(p1);
                    if (next_p2.count() < b - 1) return;
                    if (dfs_del_p1(1, a, b, u, v, p1, p1_open, p1_ends, next_p2, out_cyc)) {
                        found = true;
                    }
                });
                if (found) return true;
            }
        }
        return false;
    }
};

// ============================================================================
// Independent Brute/Reference Verifier (plain adjacency matrix DFS, zero bitsets,
// zero reachability pruning, zero path splitting)
// ============================================================================
class BruteSolver {
    const Graph& g;
    int k;
    std::vector<std::vector<uint8_t>> mat;
    std::vector<int> path;
    std::vector<uint8_t> used;

    bool dfs_cycle_from(int depth, int start, int cur, int min_v, bool require_second_lt_last,
                        int must_include, std::vector<int>& out_cyc) {
        if (depth == k) {
            if (!mat[cur][start]) return false;
            if (require_second_lt_last && !(path[1] < path[k - 1])) return false;
            if (must_include >= 0) {
                bool seen = false;
                for (int i = 0; i < k; ++i) {
                    if (path[i] == must_include) {
                        seen = true;
                        break;
                    }
                }
                if (!seen) return false;
            }
            out_cyc.assign(path.begin(), path.begin() + k);
            return true;
        }
        for (int nxt = min_v; nxt < g.n; ++nxt) {
            if (used[nxt]) continue;
            if (!mat[cur][nxt]) continue;
            // Chord check against path[0..depth-2]
            bool chord = false;
            for (int i = 0; i < depth - 1; ++i) {
                if (i == 0 && depth == k - 1) continue; // closing edge allowed
                if (mat[path[i]][nxt]) {
                    chord = true;
                    break;
                }
            }
            if (chord) continue;
            // If closing step (depth == k - 1), nxt MUST be adjacent to start
            if (depth == k - 1 && !mat[start][nxt]) continue;
            // If non-closing step, nxt must NOT be adjacent to start (already checked above for depth >= 2)
            used[nxt] = 1;
            path[depth] = nxt;
            if (dfs_cycle_from(depth + 1, start, nxt, min_v, require_second_lt_last, must_include, out_cyc)) {
                return true;
            }
            used[nxt] = 0;
        }
        return false;
    }

public:
    BruteSolver(const Graph& graph, int target_k)
        : g(graph), k(target_k), mat(graph.mat), path(target_k), used(graph.n, 0) {}

    bool find_free_violation(std::vector<int>& out_cyc) {
        if (k < 3 || k > g.n) return false;
        std::fill(used.begin(), used.end(), 0);
        for (int s = 0; s < g.n; ++s) {
            used[s] = 1;
            path[0] = s;
            if (dfs_cycle_from(1, s, s, s + 1, true, -1, out_cyc)) return true;
            used[s] = 0;
        }
        return false;
    }

    // In G + uv, check for induced C_k using edge uv (plain DFS starting u -> v)
    bool check_add_sat_pair(int u, int v, std::vector<int>& out_cyc) {
        if (k < 3 || k > g.n) return false;
        mat[u][v] = mat[v][u] = 1;
        std::fill(used.begin(), used.end(), 0);
        used[u] = 1;
        used[v] = 1;
        path[0] = u;
        path[1] = v;
        bool ok = dfs_cycle_from(2, u, v, 0, false, -1, out_cyc);
        mat[u][v] = mat[v][u] = 0;
        return ok;
    }

    // In G - uv, check for induced C_k containing both u and v (plain DFS starting at u)
    bool check_del_sat_pair(int u, int v, std::vector<int>& out_cyc) {
        if (k < 4 || k > g.n) return false;
        mat[u][v] = mat[v][u] = 0;
        std::fill(used.begin(), used.end(), 0);
        used[u] = 1;
        path[0] = u;
        bool ok = dfs_cycle_from(1, u, u, 0, false, v, out_cyc);
        mat[u][v] = mat[v][u] = 1;
        return ok;
    }
};

// ============================================================================
// Verification result & invariants
// ============================================================================
struct WitnessEntry {
    char kind; // 'A' or 'D'
    int u, v;
    std::vector<int> cyc;
};

struct VerifyResult {
    bool free_ok = true;
    std::vector<int> free_witness;

    bool sat_checked = false;
    int add_total = 0;
    int add_pass = 0;
    std::vector<std::pair<int, int>> add_fails;

    int del_total = 0;
    int del_pass = 0;
    std::vector<std::pair<int, int>> del_fails;

    std::vector<WitnessEntry> witnesses; // populated when collect_witnesses=true
    double elapsed_ms = 0.0;

    bool passed() const noexcept {
        return free_ok && sat_checked && add_pass == add_total && del_pass == del_total;
    }
};

template <std::size_t W>
static VerifyResult run_fast_verify_impl(const Graph& g, int k, bool check_sat_if_not_free,
                                         bool collect_witnesses) {
    auto t0 = std::chrono::steady_clock::now();
    VerifyResult res;
    FastSolver<W> solver(g, k);

    std::vector<int> cyc;
    if (solver.find_free_violation(cyc)) {
        res.free_ok = false;
        res.free_witness = canonical_cycle(cyc);
        if (!is_induced_cycle_in_G(g, k, res.free_witness)) {
            throw std::runtime_error("INTERNAL ERROR: fast solver produced invalid free witness!");
        }
        if (!check_sat_if_not_free) {
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            return res;
        }
    }

    res.sat_checked = true;
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) {
                ++res.del_total;
                if (solver.check_del_sat_pair(u, v, cyc)) {
                    // Internal sanity check on witness!
                    if (!is_induced_cycle_in_modified(g, k, cyc, u, v) || !cycle_contains_both(cyc, u, v)) {
                        throw std::runtime_error("INTERNAL ERROR: fast solver produced invalid del-sat witness for (" +
                                                 std::to_string(u) + "," + std::to_string(v) + ")");
                    }
                    ++res.del_pass;
                    if (collect_witnesses) {
                        res.witnesses.push_back({'D', u, v, canonical_cycle(cyc)});
                    }
                } else {
                    res.del_fails.emplace_back(u, v);
                }
            } else {
                ++res.add_total;
                if (solver.check_add_sat_pair(u, v, cyc)) {
                    if (!is_induced_cycle_in_modified(g, k, cyc, u, v) || !cycle_contains_edge(cyc, u, v)) {
                        throw std::runtime_error("INTERNAL ERROR: fast solver produced invalid add-sat witness for (" +
                                                 std::to_string(u) + "," + std::to_string(v) + ")");
                    }
                    ++res.add_pass;
                    if (collect_witnesses) {
                        res.witnesses.push_back({'A', u, v, canonical_cycle(cyc)});
                    }
                } else {
                    res.add_fails.emplace_back(u, v);
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return res;
}

static VerifyResult run_fast_verify(const Graph& g, int k, bool check_sat_if_not_free,
                                    bool collect_witnesses) {
    if (g.n <= 64) return run_fast_verify_impl<1>(g, k, check_sat_if_not_free, collect_witnesses);
    if (g.n <= 128) return run_fast_verify_impl<2>(g, k, check_sat_if_not_free, collect_witnesses);
    if (g.n <= 256) return run_fast_verify_impl<4>(g, k, check_sat_if_not_free, collect_witnesses);
    return run_fast_verify_impl<8>(g, k, check_sat_if_not_free, collect_witnesses);
}

static VerifyResult run_brute_verify(const Graph& g, int k, bool check_sat_if_not_free,
                                     bool collect_witnesses) {
    auto t0 = std::chrono::steady_clock::now();
    VerifyResult res;
    BruteSolver solver(g, k);

    std::vector<int> cyc;
    if (solver.find_free_violation(cyc)) {
        res.free_ok = false;
        res.free_witness = canonical_cycle(cyc);
        if (!is_induced_cycle_in_G(g, k, res.free_witness)) {
            throw std::runtime_error("INTERNAL ERROR: brute solver produced invalid free witness!");
        }
        if (!check_sat_if_not_free) {
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            return res;
        }
    }

    res.sat_checked = true;
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) {
                ++res.del_total;
                if (solver.check_del_sat_pair(u, v, cyc)) {
                    if (!is_induced_cycle_in_modified(g, k, cyc, u, v) || !cycle_contains_both(cyc, u, v)) {
                        throw std::runtime_error("INTERNAL ERROR: brute solver produced invalid del-sat witness!");
                    }
                    ++res.del_pass;
                    if (collect_witnesses) {
                        res.witnesses.push_back({'D', u, v, canonical_cycle(cyc)});
                    }
                } else {
                    res.del_fails.emplace_back(u, v);
                }
            } else {
                ++res.add_total;
                if (solver.check_add_sat_pair(u, v, cyc)) {
                    if (!is_induced_cycle_in_modified(g, k, cyc, u, v) || !cycle_contains_edge(cyc, u, v)) {
                        throw std::runtime_error("INTERNAL ERROR: brute solver produced invalid add-sat witness!");
                    }
                    ++res.add_pass;
                    if (collect_witnesses) {
                        res.witnesses.push_back({'A', u, v, canonical_cycle(cyc)});
                    }
                } else {
                    res.add_fails.emplace_back(u, v);
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return res;
}

// ============================================================================
// Graph invariants
// ============================================================================
struct Invariants {
    int n = 0;
    int m = 0;
    int min_deg = 0;
    int max_deg = 0;
    double avg_deg = 0.0;
    std::map<int, int> deg_dist;
    int components = 0;
    bool bipartite = true;
    int girth = -1;     // -1 means acyclic (infinity)
    int diameter = -1;  // -1 means disconnected (infinity)
    int radius = -1;
};

static Invariants compute_invariants(const Graph& g) {
    Invariants inv;
    inv.n = g.n;
    inv.m = g.m;
    if (g.n == 0) return inv;

    inv.min_deg = std::numeric_limits<int>::max();
    inv.max_deg = 0;
    for (int u = 0; u < g.n; ++u) {
        int d = static_cast<int>(g.nbrs[u].size());
        inv.min_deg = std::min(inv.min_deg, d);
        inv.max_deg = std::max(inv.max_deg, d);
        inv.deg_dist[d]++;
    }
    inv.avg_deg = (2.0 * g.m) / g.n;

    // Components & bipartiteness
    std::vector<int> color(g.n, -1);
    for (int s = 0; s < g.n; ++s) {
        if (color[s] != -1) continue;
        ++inv.components;
        std::queue<int> q;
        color[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int v : g.nbrs[u]) {
                if (color[v] == -1) {
                    color[v] = color[u] ^ 1;
                    q.push(v);
                } else if (color[v] == color[u]) {
                    inv.bipartite = false;
                }
            }
        }
    }

    // Girth & Diameter/Radius via BFS from each vertex
    int best_girth = std::numeric_limits<int>::max();
    int max_ecc = 0;
    int min_ecc = std::numeric_limits<int>::max();
    std::vector<int> dist(g.n), parent(g.n);
    for (int s = 0; s < g.n; ++s) {
        std::fill(dist.begin(), dist.end(), -1);
        std::fill(parent.begin(), parent.end(), -1);
        std::queue<int> q;
        dist[s] = 0;
        q.push(s);
        int ecc = 0;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            ecc = std::max(ecc, dist[u]);
            for (int v : g.nbrs[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    q.push(v);
                } else if (parent[u] != v) {
                    best_girth = std::min(best_girth, dist[u] + dist[v] + 1);
                }
            }
        }
        max_ecc = std::max(max_ecc, ecc);
        min_ecc = std::min(min_ecc, ecc);
    }
    inv.girth = (best_girth == std::numeric_limits<int>::max()) ? -1 : best_girth;
    if (inv.components == 1) {
        inv.diameter = max_ecc;
        inv.radius = min_ecc;
    } else {
        inv.diameter = -1;
        inv.radius = -1;
    }
    return inv;
}

// ============================================================================
// Certificate emission and checking
// ============================================================================
static uint64_t fnv1a_graph_k(const Graph& g, int k) {
    uint64_t h = 14695981039346656037ULL;
    auto mix = [&](uint64_t v) {
        for (int i = 0; i < 8; ++i) {
            h ^= (v >> (8 * i)) & 0xFFu;
            h *= 1099511628211ULL;
        }
    };
    mix(static_cast<uint64_t>(g.n));
    mix(static_cast<uint64_t>(g.m));
    mix(static_cast<uint64_t>(k));
    for (auto [u, v] : g.edges) {
        mix(static_cast<uint64_t>(u));
        mix(static_cast<uint64_t>(v));
    }
    return h;
}

static void write_certificate(const std::string& path, const Graph& g, int k, const VerifyResult& res) {
    std::ofstream out(path);
    if (!out) throw std::runtime_error("Failed to open certificate file for writing: " + path);
    out << "# verify_indsat certificate v1\n";
    out << "# graph_hash_fnv1a64 " << std::hex << fnv1a_graph_k(g, k) << std::dec << "\n";
    out << "# free_ok " << (res.free_ok ? 1 : 0) << " add " << res.add_pass << "/" << res.add_total
        << " del " << res.del_pass << "/" << res.del_total << "\n";
    out << "V " << g.n << "\n";
    out << "E " << g.m << "\n";
    out << "K " << k << "\n";
    for (auto [u, v] : g.edges) {
        out << u << " " << v << "\n";
    }
    for (const auto& w : res.witnesses) {
        out << w.kind << " " << w.u << " " << w.v;
        for (int x : w.cyc) out << " " << x;
        out << "\n";
    }
    out << "END\n";
}

struct CertCheckResult {
    bool valid = false;
    std::string error;
    int n = 0;
    int m = 0;
    int k = 0;
    int add_checked = 0;
    int del_checked = 0;
    bool free_checked = false;
    bool free_ok = false;
};

static CertCheckResult check_certificate(const std::string& cert_path, const Graph* expected_graph,
                                         int expected_k, bool skip_free) {
    CertCheckResult out;
    std::ifstream in(cert_path);
    if (!in) {
        out.error = "Cannot open certificate file: " + cert_path;
        return out;
    }
    std::string line;
    int V = -1, E = -1, K = -1;
    std::vector<std::pair<int, int>> edges;
    bool reading_edges = false;
    bool saw_end = false;
    Graph g;
    bool graph_built = false;
    std::vector<std::vector<uint8_t>> seen;

    auto ensure_graph_built = [&]() {
        if (!graph_built) {
            if (V < 0 || E < 0 || K < 3) {
                throw std::runtime_error("Missing V/E/K header before witness lines");
            }
            if (static_cast<int>(edges.size()) != E) {
                throw std::runtime_error("Certificate edge count mismatch: expected " +
                                         std::to_string(E) + ", got " + std::to_string(edges.size()));
            }
            g.finalize_from_edges(V, edges);
            seen.assign(V, std::vector<uint8_t>(V, 0));
            graph_built = true;
            if (expected_graph) {
                if (expected_graph->n != g.n || expected_graph->m != g.m ||
                    expected_graph->edges != g.edges) {
                    throw std::runtime_error("Certificate graph does not match input graph");
                }
            }
            if (expected_k > 0 && K != expected_k) {
                throw std::runtime_error("Certificate k=" + std::to_string(K) +
                                         " does not match requested k=" + std::to_string(expected_k));
            }
        }
    };

    try {
        while (std::getline(in, line)) {
            std::string t = trim(line);
            if (t.empty() || t[0] == '#') continue;
            if (t == "END") {
                saw_end = true;
                break;
            }
            if (t.rfind("V ", 0) == 0) {
                V = std::stoi(t.substr(2));
            } else if (t.rfind("E ", 0) == 0) {
                E = std::stoi(t.substr(2));
            } else if (t.rfind("K ", 0) == 0) {
                K = std::stoi(t.substr(2));
                if (K < 3 || K > MAX_K_LIMIT) {
                    throw std::runtime_error("Invalid K in certificate: " + std::to_string(K));
                }
                reading_edges = true;
            } else if (t[0] == 'A' || t[0] == 'D') {
                reading_edges = false;
                ensure_graph_built();
                std::istringstream ls(t);
                char kind = 0;
                int u = -1, v = -1;
                if (!(ls >> kind >> u >> v)) {
                    throw std::runtime_error("Malformed witness line: " + t);
                }
                if (u < 0 || u >= V || v < 0 || v >= V || u >= v) {
                    throw std::runtime_error("Invalid pair ordering in witness line: " + t);
                }
                if (seen[u][v]) {
                    throw std::runtime_error("Duplicate witness for pair (" + std::to_string(u) +
                                             ", " + std::to_string(v) + ")");
                }
                std::vector<int> cyc;
                int x = 0;
                while (ls >> x) cyc.push_back(x);
                if (!ls.eof()) {
                    throw std::runtime_error("Non-integer vertex in witness line: " + t);
                }
                if (static_cast<int>(cyc.size()) != K) {
                    throw std::runtime_error("Witness length " + std::to_string(cyc.size()) +
                                             " != K=" + std::to_string(K) + " for pair (" +
                                             std::to_string(u) + ", " + std::to_string(v) + ")");
                }
                if (kind == 'A') {
                    if (g.has_edge(u, v)) {
                        throw std::runtime_error("Add-sat witness given for existing edge (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    if (!is_induced_cycle_in_modified(g, K, cyc, u, v)) {
                        throw std::runtime_error("Add-sat witness is NOT an induced C_k in G+uv for (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    if (!cycle_contains_edge(cyc, u, v)) {
                        throw std::runtime_error("Add-sat witness does not use edge (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    ++out.add_checked;
                } else {
                    if (!g.has_edge(u, v)) {
                        throw std::runtime_error("Del-sat witness given for non-edge (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    if (!is_induced_cycle_in_modified(g, K, cyc, u, v)) {
                        throw std::runtime_error("Del-sat witness is NOT an induced C_k in G-uv for (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    if (!cycle_contains_both(cyc, u, v)) {
                        throw std::runtime_error("Del-sat witness does not contain both vertices (" +
                                                 std::to_string(u) + ", " + std::to_string(v) + ")");
                    }
                    ++out.del_checked;
                }
                seen[u][v] = 1;
            } else if (reading_edges) {
                std::istringstream ls(t);
                int u = -1, v = -1;
                std::string extra;
                if (!(ls >> u >> v) || (ls >> extra)) {
                    throw std::runtime_error("Invalid edge line in certificate: " + t);
                }
                edges.emplace_back(u, v);
            } else {
                throw std::runtime_error("Unexpected line in certificate: " + t);
            }
        }
        ensure_graph_built();
        if (!saw_end) {
            throw std::runtime_error("Certificate missing END marker");
        }
        int total_pairs = V * (V - 1) / 2;
        if (out.del_checked != g.m) {
            throw std::runtime_error("Incomplete del-sat coverage: " + std::to_string(out.del_checked) +
                                     " / " + std::to_string(g.m));
        }
        if (out.add_checked != total_pairs - g.m) {
            throw std::runtime_error("Incomplete add-sat coverage: " + std::to_string(out.add_checked) +
                                     " / " + std::to_string(total_pairs - g.m));
        }
        out.n = g.n;
        out.m = g.m;
        out.k = K;
        if (!skip_free) {
            out.free_checked = true;
            std::vector<int> fcyc;
            bool viol = false;
            if (g.n <= 64) {
                FastSolver<1> s(g, K);
                viol = s.find_free_violation(fcyc);
            } else if (g.n <= 128) {
                FastSolver<2> s(g, K);
                viol = s.find_free_violation(fcyc);
            } else if (g.n <= 256) {
                FastSolver<4> s(g, K);
                viol = s.find_free_violation(fcyc);
            } else {
                FastSolver<8> s(g, K);
                viol = s.find_free_violation(fcyc);
            }
            out.free_ok = !viol;
            if (viol) {
                out.error = "Graph in certificate is NOT C_" + std::to_string(K) + "-free!";
                return out;
            }
        }
        out.valid = true;
    } catch (const std::exception& e) {
        out.error = e.what();
        out.valid = false;
    }
    return out;
}

// ============================================================================
// Formatting helpers
// ============================================================================
static std::string fmt_cycle(const std::vector<int>& cyc) {
    std::ostringstream os;
    os << "[";
    for (std::size_t i = 0; i < cyc.size(); ++i) {
        if (i) os << ", ";
        os << cyc[i];
    }
    os << "]";
    return os.str();
}

static void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog << " [OPTIONS] [graph_file]\n"
              << "\n"
              << "Verify whether a simple undirected graph G is C_k-induced-saturated.\n"
              << "\n"
              << "Required (unless using --check-cert):\n"
              << "  --k <int>                Target cycle length k (>= 3)\n"
              << "  --t <int>                Alternative: sets k = 2*t\n"
              << "\n"
              << "Input options:\n"
              << "  [graph_file]             Input graph path (or '-' / omitted for stdin)\n"
              << "  --format <mode>          auto | edgelist | g6 | adj (default: auto)\n"
              << "  --zero-indexed           Force 0-indexed edge list\n"
              << "  --one-indexed            Force 1-indexed edge list\n"
              << "\n"
              << "Verification modes:\n"
              << "  (default)                Fast multi-word bitset DFS verifier\n"
              << "  --brute                  Independent plain adjacency-matrix DFS verifier\n"
              << "  --crosscheck             Run BOTH fast and brute verifiers; fail on any mismatch\n"
              << "  --all                    Still check add-sat/del-sat even if Property 1 fails\n"
              << "  --invariants             Print graph invariants & saturation pass counts\n"
              << "  --cert <file>            Emit witness certificate (on full pass)\n"
              << "  --partial-cert           Allow --cert even if some pairs fail\n"
              << "  --check-cert <file>      Verify a witness certificate (and Property 1 Free)\n"
              << "  --cert-skip-free         With --check-cert, only check A/D pair witnesses\n"
              << "  --show-witnesses         Print passing witnesses (up to --max-fail)\n"
              << "  --max-fail <int>         Max failing pairs/witnesses printed (default: 20)\n"
              << "  --quiet                  Summary line only\n"
              << "  --json                   Emit machine-readable JSON on stdout\n"
              << "  --help                   Show this help\n"
              << "\n"
              << "Exit codes: 0 = PASS, 1 = FAIL, 2 = ERROR\n";
}

} // namespace indsat

int main(int argc, char** argv) {
    using namespace indsat;

    int k = -1;
    std::string graph_path;
    InputFormat fmt = InputFormat::Auto;
    Indexing indexing = Indexing::Auto;
    bool use_brute = false;
    bool crosscheck = false;
    bool check_all = false;
    bool show_invariants = false;
    std::string cert_out;
    bool partial_cert = false;
    std::string cert_check;
    bool cert_skip_free = false;
    bool show_witnesses = false;
    int max_fail = 20;
    bool quiet = false;
    bool json = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need_arg = [&](const char* flag) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Error: missing argument for " << flag << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (a == "--help" || a == "-h") {
            print_usage(argv[0]);
            return 0;
        } else if (a == "--k") {
            k = std::stoi(need_arg("--k"));
        } else if (a == "--t") {
            int t = std::stoi(need_arg("--t"));
            k = 2 * t;
        } else if (a == "--format") {
            std::string f = need_arg("--format");
            if (f == "auto") fmt = InputFormat::Auto;
            else if (f == "edgelist") fmt = InputFormat::EdgeList;
            else if (f == "g6" || f == "graph6") fmt = InputFormat::Graph6;
            else if (f == "adj" || f == "adjmatrix") fmt = InputFormat::AdjMatrix;
            else {
                std::cerr << "Error: unknown format '" << f << "'\n";
                return 2;
            }
        } else if (a == "--zero-indexed") {
            indexing = Indexing::Zero;
        } else if (a == "--one-indexed") {
            indexing = Indexing::One;
        } else if (a == "--brute") {
            use_brute = true;
        } else if (a == "--crosscheck") {
            crosscheck = true;
        } else if (a == "--all") {
            check_all = true;
        } else if (a == "--invariants") {
            show_invariants = true;
        } else if (a == "--cert") {
            cert_out = need_arg("--cert");
        } else if (a == "--partial-cert") {
            partial_cert = true;
        } else if (a == "--check-cert") {
            cert_check = need_arg("--check-cert");
        } else if (a == "--cert-skip-free") {
            cert_skip_free = true;
        } else if (a == "--show-witnesses") {
            show_witnesses = true;
        } else if (a == "--max-fail") {
            max_fail = std::stoi(need_arg("--max-fail"));
        } else if (a == "--quiet") {
            quiet = true;
        } else if (a == "--json") {
            json = true;
        } else if (!a.empty() && a[0] == '-' && a != "-") {
            std::cerr << "Error: unknown option '" << a << "'\n";
            return 2;
        } else {
            if (!graph_path.empty()) {
                std::cerr << "Error: multiple input files specified\n";
                return 2;
            }
            graph_path = a;
        }
    }

    try {
        // Certificate check mode
        if (!cert_check.empty()) {
            Graph g;
            const Graph* gptr = nullptr;
            if (!graph_path.empty()) {
                if (graph_path == "-") {
                    g = read_graph(std::cin, fmt, indexing);
                } else {
                    std::ifstream fin(graph_path);
                    if (!fin) {
                        std::cerr << "Error: cannot open graph file '" << graph_path << "'\n";
                        return 2;
                    }
                    g = read_graph(fin, fmt, indexing);
                }
                gptr = &g;
            }
            CertCheckResult cr = check_certificate(cert_check, gptr, k, cert_skip_free);
            if (json) {
                std::cout << "{\"mode\":\"check-cert\",\"valid\":" << (cr.valid ? "true" : "false")
                          << ",\"n\":" << cr.n << ",\"m\":" << cr.m << ",\"k\":" << cr.k
                          << ",\"add_checked\":" << cr.add_checked
                          << ",\"del_checked\":" << cr.del_checked
                          << ",\"free_checked\":" << (cr.free_checked ? "true" : "false")
                          << ",\"free_ok\":" << (cr.free_ok ? "true" : "false");
                if (!cr.error.empty()) std::cout << ",\"error\":\"" << cr.error << "\"";
                std::cout << "}\n";
            } else if (cr.valid) {
                std::cout << "CERT VALID: n=" << cr.n << " m=" << cr.m << " k=" << cr.k
                          << " add_checked=" << cr.add_checked
                          << " del_checked=" << cr.del_checked
                          << " free_checked=" << (cr.free_checked ? "yes(ok)" : "skipped") << "\n";
            } else {
                std::cout << "CERT INVALID: " << cr.error << "\n";
            }
            return cr.valid ? 0 : 1;
        }

        if (k < 3 || k > MAX_K_LIMIT) {
            std::cerr << "Error: please specify valid --k (>= 3, <= " << MAX_K_LIMIT << ") or --t\n";
            return 2;
        }

        Graph g;
        if (graph_path.empty() || graph_path == "-") {
            g = read_graph(std::cin, fmt, indexing);
        } else {
            std::ifstream fin(graph_path);
            if (!fin) {
                std::cerr << "Error: cannot open graph file '" << graph_path << "'\n";
                return 2;
            }
            g = read_graph(fin, fmt, indexing);
        }

        bool check_sat_always = check_all || show_invariants || crosscheck;
        bool collect_w = !cert_out.empty() || show_witnesses;

        VerifyResult res;
        if (crosscheck) {
            VerifyResult fast_r = run_fast_verify(g, k, check_sat_always, collect_w);
            VerifyResult brute_r = run_brute_verify(g, k, check_sat_always, false);
            if (fast_r.free_ok != brute_r.free_ok ||
                fast_r.add_pass != brute_r.add_pass ||
                fast_r.add_fails != brute_r.add_fails ||
                fast_r.del_pass != brute_r.del_pass ||
                fast_r.del_fails != brute_r.del_fails) {
                std::cerr << "CROSSCHECK MISMATCH!\n"
                          << "  fast:  free=" << fast_r.free_ok
                          << " add=" << fast_r.add_pass << "/" << fast_r.add_total
                          << " del=" << fast_r.del_pass << "/" << fast_r.del_total << "\n"
                          << "  brute: free=" << brute_r.free_ok
                          << " add=" << brute_r.add_pass << "/" << brute_r.add_total
                          << " del=" << brute_r.del_pass << "/" << brute_r.del_total << "\n";
                return 2;
            }
            if (!quiet && !json) {
                std::cout << "[crosscheck] fast (" << std::fixed << std::setprecision(2)
                          << fast_r.elapsed_ms << " ms) and brute (" << brute_r.elapsed_ms
                          << " ms) AGREE identically.\n";
            }
            res = std::move(fast_r);
        } else if (use_brute) {
            res = run_brute_verify(g, k, check_sat_always, collect_w);
        } else {
            res = run_fast_verify(g, k, check_sat_always, collect_w);
        }

        bool cert_written = false;
        if (!cert_out.empty() && (res.passed() || partial_cert)) {
            write_certificate(cert_out, g, k, res);
            cert_written = true;
        }

        Invariants inv;
        if (show_invariants) inv = compute_invariants(g);

        if (json) {
            std::cout << "{\"n\":" << g.n << ",\"m\":" << g.m << ",\"k\":" << k
                      << ",\"format\":\"" << g.source_info << "\""
                      << ",\"passed\":" << (res.passed() ? "true" : "false")
                      << ",\"free_ok\":" << (res.free_ok ? "true" : "false")
                      << ",\"sat_checked\":" << (res.sat_checked ? "true" : "false")
                      << ",\"add_pass\":" << res.add_pass
                      << ",\"add_total\":" << res.add_total
                      << ",\"add_fail\":" << (res.add_total - res.add_pass)
                      << ",\"del_pass\":" << res.del_pass
                      << ",\"del_total\":" << res.del_total
                      << ",\"del_fail\":" << (res.del_total - res.del_pass)
                      << ",\"elapsed_ms\":" << std::fixed << std::setprecision(3) << res.elapsed_ms;
            if (!res.free_ok) {
                std::cout << ",\"free_witness\":[";
                for (std::size_t i = 0; i < res.free_witness.size(); ++i) {
                    if (i) std::cout << ",";
                    std::cout << res.free_witness[i];
                }
                std::cout << "]";
            }
            if (show_invariants) {
                std::cout << ",\"min_deg\":" << inv.min_deg
                          << ",\"max_deg\":" << inv.max_deg
                          << ",\"avg_deg\":" << std::setprecision(4) << inv.avg_deg
                          << ",\"components\":" << inv.components
                          << ",\"bipartite\":" << (inv.bipartite ? "true" : "false")
                          << ",\"girth\":" << inv.girth
                          << ",\"diameter\":" << inv.diameter
                          << ",\"radius\":" << inv.radius
                          << ",\"deg_dist\":{";
                bool first = true;
                for (auto [d, c] : inv.deg_dist) {
                    if (!first) std::cout << ",";
                    first = false;
                    std::cout << "\"" << d << "\":" << c;
                }
                std::cout << "}";
            }
            if (cert_written) std::cout << ",\"cert\":\"" << cert_out << "\"";
            std::cout << "}\n";
            return res.passed() ? 0 : 1;
        }

        // Human-readable output
        std::cout << (res.passed() ? "PASS" : "FAIL")
                  << ": C_" << k << "-indsat | n=" << g.n << " m=" << g.m
                  << " | free=" << (res.free_ok ? "OK" : "FAIL");
        if (res.sat_checked) {
            std::cout << " | add=" << res.add_pass << "/" << res.add_total
                      << " (fail=" << (res.add_total - res.add_pass) << ")"
                      << " | del=" << res.del_pass << "/" << res.del_total
                      << " (fail=" << (res.del_total - res.del_pass) << ")";
        }
        std::cout << " | " << std::fixed << std::setprecision(2) << res.elapsed_ms << " ms\n";

        if (!quiet) {
            if (!res.free_ok) {
                std::cout << "  Free violation (induced C_" << k << " in G): "
                          << fmt_cycle(res.free_witness) << "\n";
                if (res.sat_checked) {
                    std::cout << "  (Note: G is not C_" << k
                              << "-free; add count measures non-edges admitting an induced P_" << k
                              << " in G, del count measures edges in an induced C_" << k
                              << " of G-e.)\n";
                }
            }
            if (res.sat_checked && !res.add_fails.empty()) {
                int show = std::min(max_fail, static_cast<int>(res.add_fails.size()));
                std::cout << "  Add-sat failures (" << res.add_fails.size() << " total, showing "
                          << show << "):";
                for (int i = 0; i < show; ++i) {
                    std::cout << " (" << res.add_fails[i].first << "," << res.add_fails[i].second << ")";
                }
                std::cout << "\n";
            }
            if (res.sat_checked && !res.del_fails.empty()) {
                int show = std::min(max_fail, static_cast<int>(res.del_fails.size()));
                std::cout << "  Del-sat failures (" << res.del_fails.size() << " total, showing "
                          << show << "):";
                for (int i = 0; i < show; ++i) {
                    std::cout << " (" << res.del_fails[i].first << "," << res.del_fails[i].second << ")";
                }
                std::cout << "\n";
            }
            if (show_witnesses && !res.witnesses.empty()) {
                int show = std::min(max_fail, static_cast<int>(res.witnesses.size()));
                std::cout << "  Sample witnesses (" << show << " of " << res.witnesses.size() << "):\n";
                for (int i = 0; i < show; ++i) {
                    const auto& w = res.witnesses[i];
                    std::cout << "    " << w.kind << " (" << w.u << "," << w.v << "): "
                              << fmt_cycle(w.cyc) << "\n";
                }
            }
            if (cert_written) {
                std::cout << "  Wrote certificate: " << cert_out << " (" << res.witnesses.size()
                          << " witnesses)\n";
            }
            if (show_invariants) {
                std::cout << "Invariants:\n"
                          << "  n=" << inv.n << " m=" << inv.m
                          << " density=" << std::fixed << std::setprecision(4)
                          << (inv.n >= 2 ? (2.0 * inv.m) / (inv.n * (inv.n - 1)) : 0.0) << "\n"
                          << "  deg: min=" << inv.min_deg << " max=" << inv.max_deg
                          << " avg=" << std::setprecision(4) << inv.avg_deg << "\n"
                          << "  deg_dist:";
                for (auto [d, c] : inv.deg_dist) std::cout << " " << d << ":" << c;
                std::cout << "\n"
                          << "  components=" << inv.components
                          << " bipartite=" << (inv.bipartite ? "yes" : "no")
                          << " girth=" << (inv.girth < 0 ? "inf" : std::to_string(inv.girth))
                          << " diameter=" << (inv.diameter < 0 ? "inf" : std::to_string(inv.diameter))
                          << " radius=" << (inv.radius < 0 ? "inf" : std::to_string(inv.radius))
                          << "\n";
            }
        }
        return res.passed() ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "Error: " << e.what() << "\n";
        return 2;
    }
}
