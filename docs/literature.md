# Literature Survey: Induced Saturation for Even Cycles

> **Critical update (2026-08-25):** The existence problem for $C_{2t}$-induced-saturated graphs (Problem 9 of the 2026 Barbados Graph Theory Workshop; open for $t \ge 6$ in `arXiv:2505.24100`) is **already resolved** by **Ilkyoo Choi, `arXiv:2608.24202v1`** (*"Induced-saturated graphs exist for even cycles"*), which constructs a $5$-regular $C_{2q+2}$-induced-saturated graph $G_q$ on $8q$ vertices for every $q \ge 3$. No errata, gaps, retractions, follow-ups, or Lean 4 formalizations were found as of December 2026.

---

## 1. Definitions

All graphs are finite and simple (no loops or parallel edges). Write $K_n, P_n, C_n$ for the complete graph, path, and cycle on $n$ vertices.

- A graph $G$ is **$H$-free** if no induced subgraph of $G$ is isomorphic to $H$.
- A graph $G$ is **$H$-induced-saturated** (coined by Axenovich–Csikós 2019; studied earlier by Martin–Smith 2012 and Behrens et al. 2016) if:
  1. $G$ is $H$-free;
  2. for every non-edge $e \in E(\overline{G})$, $G + e$ contains an induced copy of $H$ (**addition-saturated**); and
  3. for every edge $e \in E(G)$, $G - e$ contains an induced copy of $H$ (**deletion-saturated**).
- Note the elementary reformulations when $H = C_{2t}$:
  - $G + uv$ ($uv \notin E(G)$) creates an induced $C_{2t}$ iff $G$ contains an induced path $P_{2t}$ with endpoints $u, v$.
  - $G - uv$ ($uv \in E(G)$) creates an induced $C_{2t}$ iff $G$ contains an induced subgraph isomorphic to $C_{2t}$ with the single chord $uv$.
- One-sided relaxations: *deletion-saturated* requires (1)+(3) with $E(G) \neq \varnothing$; *addition-saturated* requires (1)+(2) with $E(\overline{G}) \neq \varnothing$.

---

## 2. Status Summary for Cycles (and Paths)

| Target $H$ | Existence | Smallest / Notable Known Witness | Reference |
|---|---|---|---|
| $K_n$ ($n \ge 3$) | **No** | Edge deletion cannot create $K_n$ | Folklore |
| $C_3 \cong K_3$ | **No** | Same as $K_3$ | Folklore |
| $C_{2r-1}$ ($r \ge 3$) | **Yes** | $L(K_{r,r})$, $n = r^2$, $(2r-2)$-reg | Behrens et al. (2016) |
| $C_4$ | **Yes** | Icosahedron ($n=12, m=30$, $5$-reg); family $I_j^k$ | Behrens et al. (2016); `arXiv:2505.24100` |
| $C_6$ | **Yes** | $C_5 \square C_5$ ($n=25, m=50$, $4$-reg) | `arXiv:2505.24100` Obs. 1.5 |
| $C_8$ | **Yes** | Dodecahedron ($n=20, m=30$, $3$-reg); Choi $G_3$ ($n=24$, $5$-reg) | `arXiv:2505.24100` Obs. 1.5; `arXiv:2608.24202` |
| $C_{10}$ | **Yes** | FHHSP graph ($n=28, m=84$, $6$-reg); Choi $G_4$ ($n=32$, $5$-reg) | `arXiv:2505.24100` Fig. 2; `arXiv:2608.24202` |
| $C_{2t}$ ($t \ge 6$) | **Yes** | Choi $G_{t-1}$ ($n=8(t-1), m=20(t-1)$, $5$-reg) | Choi `arXiv:2608.24202` Thm. 1.1 |
| $P_1, P_4$ | **No** | — | Martin–Smith (2012) |
| $P_2, P_3$ | **Yes** | $\overline{K_n}$ ($n \ge 2$), disjoint union of $K_{\ge 3}$ | Folklore |
| $P_5$ | **Yes** | $\overline{\text{icosahedron}}$ ($n=12$); 5 graphs by computer search | Bonamy et al. (2020); `arXiv:2505.24100` Obs. 1.2 |
| $P_t$ ($t \ge 6$) | **Yes** | Clebsch ($P_6$); $K(n,2)$ ($P_6$); $P_{3s}$; $VD_{t-1}$ ($n=2t-2$) | Räty (2020); Cho–Choi–Park (2021); Dvořák (2020) |
| Any non-clique, non-independent finite $H$ | **Yes (infinite)** | Countably infinite $H$-induced-saturated graph | Bonamy–Groenland–Johnston–Morrison–Scott `arXiv:2506.08810` (2025) |

---

## 3. Full Resolution: Choi (`arXiv:2608.24202`)

- **Citation:** Ilkyoo Choi, *"Induced-saturated graphs exist for even cycles"*, [arXiv:2608.24202](https://arxiv.org/abs/2608.24202) (submitted 25 Aug 2026).
- **Main Theorem (Theorem 1.1):** For every integer $q \ge 3$, there exists a $C_{2q+2}$-induced-saturated graph $G_q$. Combined with Behrens et al. (2016) and `arXiv:2505.24100`, induced-saturated graphs exist for every cycle except $C_3$.

### Construction of $G_q$ ($q \ge 3$)
Let $n = 8q$, $V(G_q) = \{i^{ab} : i \in \mathbb{Z}_{2q},\ a,b \in \{0,1\}\}$, partitioned into $2q$ blocks $B_i = \{i^{00}, i^{01}, i^{10}, i^{11}\}$ (indices mod $2q$). There are two edge types ($m = 20q$ total, **$5$-regular**):
1. **Matching edges** (within $B_i$): $i^{ab} i^{a,1-b}$ (i.e., $i^{00}i^{01}$ and $i^{10}i^{11}$; $4q$ edges total).
2. **Cross edges** (the $i$-th *connection*, between $B_i$ and $B_{i+1}$): $i^{ab}(i+1)^{cd}$ iff $b = c$ (two disjoint $K_{2,2}$'s per connection; $16q$ edges total).

### Symmetry & Orbit Reduction (Lemma 2.1, Corollary 2.2)
For every $t \in \mathbb{Z}_{2q}$ and $\varepsilon = (\varepsilon_0,\dots,\varepsilon_{2q-1}) \in \{0,1\}^{2q}$, both
$$\rho_t(i^{ab}) = (i+t)^{ab} \qquad \text{and} \qquad \rho_\varepsilon(i^{ab}) = i^{\,a \oplus \varepsilon_i,\, b \oplus \varepsilon_{i+1}}$$
are automorphisms of $G_q$ (where $\oplus$ is addition mod $2$, indices mod $2q$). Consequently:
- **2 edge orbits:** matching edge $0^{00}0^{01}$ and cross edge $0^{00}1^{00}$.
- **$q + 2$ non-edge orbits:** $0^{00}0^{10}$, $0^{00}0^{11}$, $0^{00}1^{10}$, and $0^{00}d^{00}$ for $2 \le d \le q$.

*(Note: $\rho_\varepsilon$ acts independently at each boundary between $B_{i-1}$ and $B_i$, swapping the two matching edges of $B_i$ and flipping the endpoints of each matching edge in $B_{i-1}$.)*

### Proof Structure
1. **$C_{2q+2}$-freeness (Proposition 3.4):** For any induced cycle $Q$, let $b_i = |V(Q) \cap B_i|$, $m_i$ = matching edges in $B_i$, $c_i$ = cross edges in connection $i$. Then $|E(Q)| = \sum c_i + \sum m_i$ and $2b_i = c_{i-1} + c_i + 2m_i$, so all $c_i$ share the same parity.
   - Lemma 3.1: $c_i \le 4$; $c_i = 4$ forces an induced $C_6$ inside $B_i \cup B_{i+1}$.
   - Lemma 3.2: $c_{i-1} = c_i = 2 \implies m_i = 0$.
   - Lemma 3.3: $c_j = 0 \implies Q$ is either that $C_6$ or an odd cycle (length $2t+1$).
   - Thus an induced $C_{2q+2}$ ($2q+2 \ge 8$) has $c_i \ge 1$ for all $i$. Even parity gives $\sum c_i \ge 4q > 2q+2$. Odd parity gives $c_i \in \{1,3\}$ with at most one $c_j = 3$:
     - If all $c_i = 1$, then $\sum m_i = 2$; no block has $m_i = 2$, so some block has $m_i = 1$ (a matching pair), whose identical neighbors in $B_{i-1}$ contradict $c_{i-1} = 1$.
     - If one $c_j = 3$ and others $1$, then all $m_i = 0$; $b_{j+1} = 2$ with $m_{j+1} = 0$ gives $(j+1)^{0a},(j+1)^{1b}$, each vertex of $B_j$ sees exactly one of them, forcing $c_j \le 2$, contradiction.
2. **Addition-saturation (Lemma 4.1, Proposition 4.2):** Using $[i;j]_+^\beta = i^\beta,(i+1)^\beta,\dots,j^\beta$ and $[i;j]_-^\beta = i^\beta,(i-1)^\beta,\dots,j^\beta$, explicit induced $P_{2q+2}$'s connect each non-edge orbit representative:
   - $\sigma_{0^{10}} = 0^{00}, [2q-1;2]_-^{00}, 1^{10}, 0^{11}, 0^{10}$
   - $\sigma_{0^{11}} = 0^{00}, [2q-1;q]_-^{00}, q^{01}, [q+1;2q-1]_+^{11}, 0^{11}$
   - $\sigma_{1^{10}} = 0^{00}, 1^{01}, 2^{10}, [3;2q-2]_+^{00}, (2q-1)^{01}, 0^{11}, 1^{10}$
   - Even $d \in [2,q]$, $r = q + d/2$: $\sigma_d^{\mathrm{even}} = 0^{00}, (2q-1)^{10}, [2q-2;r+1]_-^{11}, r^{01}, [r;2q-2]_+^{00}, (2q-1)^{01}, 0^{11}, 1^{10}, [2;d]_+^{00}$
   - Odd $d \in [3,q]$, $r = q + (d+3)/2 \le 2q-2$: $\sigma_d^{\mathrm{odd}} = 0^{00}, (2q-1)^{10}, [2q-2;r+1]_-^{11}, r^{01}, [r;2q-2]_+^{00}, (2q-1)^{01}, [0;3]_+^{11}, 2^{01}, [2;d]_+^{00}$
   - Remaining finite cases $(q,d) \in \{(3,3),(4,3),(5,5)\}$:
     - $\sigma_3 = 0^{00},0^{01},1^{10},2^{01},3^{11},4^{10},3^{01},3^{00}$
     - $\sigma_4 = 0^{00},1^{01},0^{10},0^{11},1^{10},2^{01},3^{11},4^{10},3^{01},3^{00}$
     - $\sigma_5 = 0^{00},1^{01},2^{11},3^{11},2^{01},2^{00},3^{00},4^{01},5^{11},6^{10},5^{01},5^{00}$
3. **Deletion-saturation (Section 5):**
   - Delete matching edge $0^{00}0^{01}$: $\sigma_M = 0^{00},(2q-1)^{00},0^{01},1^{10},[2;q]_+^{00},(q-1)^{10},[q-2;2]_-^{11},1^{01}$.
   - Delete cross edge $0^{00}1^{00}$: $\sigma_C = 0^{00},[2q-1;q+2]_-^{00},(q+2)^{01},[q+3;2q-1]_+^{11},0^{11},1^{10},2^{00},1^{00},1^{01}$.

---

## 4. Prior Work: Fan–Hajebi–Hajebi–Spirkl (`arXiv:2505.24100v2`)

- **Citation:** Xinyue Fan, Sahab Hajebi, Sepehr Hajebi, and Sophie Spirkl, *"Halfway to induced saturation for even cycles"*, [arXiv:2505.24100](https://arxiv.org/abs/2505.24100) (v1: 30 May 2025; v2: 2 Jun 2025).
- **Theorem 1.6 (Main result):** For every integer $t \ge 5$, there exists a graph $G_t$ with $E(G_t) \neq \varnothing$ that is $C_{2t-2}$-free, yet $G_t - e$ contains an induced $C_{2t-2}$ for every $e \in E(G_t)$.
- **Construction summary (doubly exponential in $t$):**
  1. **Territories and expansions:** A *territory* $(T, B)$ is a graph $T$ with a marked induced cycle $B$ (its *boundary*). An *expansion* chooses a stable set $\{x_1,\dots,x_k\} \subseteq V(B)$ and subset $I \subseteq [k]$, attaches paths $P_i$ of length $2t-6$ between neighbors of $x_i$ (plus middle edge $x_i y_i$), and for $i \in I$ attaches paths $Q_i$ of length $t-4$ bridging the neighbors of $y_i$ in $P_i$. Perimeter grows by $(2t-6)s_1 + (3t-10)s_2$ with $2(s_1+s_2) \le \lambda'$ (Obs. 2.1).
  2. **Canonical territories:** $(T_0, B_0) = (C_t, C_t)$; $T_m$ adds the $(t-4)$-subdivision $B_m$ of a cycle of length $|V(B_{m-1})|$ joined to $B_{m-1}$ by a matching, giving perimeter $t(t-3)^m$. By Frobenius-type representation (Thm. 3.1), every even $\lambda \ge t^3$ is the perimeter of a canonical territory (all canonical territories are $C_{2t-2}$-free, Thm. 3.2, and satisfy boundary distance distortion $\mathrm{dist}_B(x,y) \le t^{d+3t}$ when $\mathrm{dist}_T(x,y) \le d$, Thm. 3.3).
  3. **Gluing on a high-girth cubic host:** Set $g = t^{5t}$. Take a $3$-regular Hamiltonian graph $\Gamma$ of girth $\ge g$ (Linial–Simkin 2021, Thm. 4.1; $n \ge 2^{2g}$). Partition $E(\Gamma) = M_1 \cup M_2 \cup M_3$ into three perfect matchings ($M_1 \cup M_2 = E(\Omega)$). Let $\mathcal{K} = \mathcal{K}_1 \cup \mathcal{K}_2 \cup \mathcal{K}_3$ be the components of $\Gamma - M_i$ (each edge belongs to exactly two even cycles in $\mathcal{K}$, each of length $\ge g$). Glue a private canonical territory $(T_K, K)$ onto each $K \in \mathcal{K}$.
  4. **Why naive modifications fail addition-saturation:** Every territory edge is deletion-critical inside $T_K$, and every $\Gamma$-edge joins two $t$-cycles from distinct $K_1, K_2$ into a chorded $C_{2t-2}$. However, $\Gamma$ has girth $g = t^{5t}$, so pairs of vertices across distant territories have distance $\gg 2t-2$ in $G_t$: adding such a non-edge cannot create an induced $C_{2t-2}$ at all! Conversely, adding short chords inside/across territories risks breaking $C_{2t-2}$-freeness (and the paper also gives a hexagonal torus tiling for $C_{10}$ in Fig. 3 that is deletion-saturated but fails addition-saturation).
- **Small witnesses (Obs. 1.5, Fig. 2):** Icosahedron ($C_4$), $C_5 \square C_5$ ($C_6$), dodecahedron ($C_8$), and a computer-found 28-vertex graph for $C_{10}$ described in footnote 1 as *"isomorphic to the intersection graph of its own triangles"* (verified from embedded Ipe XML to be $6$-regular with $84$ edges and $28$ edge-disjoint triangles; every edge lies in a unique triangle, every vertex in $3$ triangles, diameter $3$, distance profile $(1,6,18,3)$, $K_4$-free).
- **Questions 1.7 & 1.8:** Asked whether addition-saturated graphs exist for $C_{2t-2}$ ($t \ge 6$) and whether polynomial-size deletion-saturated graphs exist — both answered affirmatively by Choi `arXiv:2608.24202`.

---

## 5. Odd Cycles and Related Work

- **Odd cycles — Behrens, Erbes, Santana, Yager, Yeager (2016)**, *"Graphs with induced-saturation number zero"*, *Electron. J. Combin.* **23**(1), Paper 1.54 ([doi:10.37236/5095](https://doi.org/10.37236/5095)):
  - Proves $L(K_{r,r})$ is $C_{2r-1}$-induced-saturated for all $r \ge 3$. Notice why this fails directly for even cycles: induced cycles of length $\ge 4$ in $L(K_{r,r})$ correspond to cycles in the *bipartite* graph $K_{r,r}$ (which are all even!), so deleting an edge of $L(K_{r,r})$ breaks a clique into a $P_3$-like junction yielding an odd cycle, while adding a non-edge (disjoint edges in $K_{r,r}$) forces an even-length matching? No — two disjoint edges plus an alternating cycle in $K_{r,r}$ give an odd induced cycle in $L(K_{r,r})$.
  - Also constructs $C_4$-induced-saturated graphs including the icosahedron ($I_5^2$) and generalizations $I_j^k$ (wheels with outer cycles joined by zig-zag patterns).
- **Martin & Smith (2012)**, *Discrete Math.* **312**(21):3096–3106 ([doi:10.1016/j.disc.2012.06.015](https://doi.org/10.1016/j.disc.2012.06.015)): Originated induced saturation; proved no $P_4$-induced-saturated graph exists.
- **Axenovich & Csikós (2019)**, *Discrete Math.* **342**(4):1195–1212 ([doi:10.1016/j.disc.2019.01.006](https://doi.org/10.1016/j.disc.2019.01.006)): Coined "$H$-induced-saturated"; posed existence for paths.
- **Räty (2020)** (*Discrete Math.* **343**(1):111641), **Cho–Choi–Park (2021)** (*European J. Combin.* **91**:103204), **Dvořák (2020)** (*Electron. J. Combin.* **27**(4):P4.43), **Bonamy–Groenland–Johnston–Morrison–Scott (2020)** (blog): Completely settled paths ($P_t$-induced-saturated iff $t \notin \{1,4\}$).
- **Bonamy–Groenland–Johnston–Morrison–Scott (2025)**, *"Infinite induced-saturated graphs"*, [arXiv:2506.08810](https://arxiv.org/abs/2506.08810): Countably infinite $H$-induced-saturated graphs exist for every finite $H$ that is neither a clique nor an independent set (even robust to any locally finite set of edge edits).

---

## 6. 2026 Barbados Graph Theory Workshop

From the Princeton Barbados Graph Theory Workshop open problems page (search snippets; direct PDF/HTML URL returned 404 from this host):
- **Problem 9 (*Induced saturation for even cycles*, from Sepehr Hajebi):** Asks to prove that for every integer $t \ge 2$, there is a $C_{2t}$-induced-saturated graph, noting that constructions were known only for $t \in \{2,3,4,5\}$. *(Now settled by Choi `arXiv:2608.24202`.)*
- **Problem 15 (*More induced saturation*, from Carla Groenland):** Highlights the general difficulty of classifying graphs $H$ that admit an $H$-induced-saturated graph, cross-referencing Sepehr's Problem 9 and asking whether infinitely many graphs $H$ (with both an edge and a non-edge) admit no $H$-induced-saturated graph.

---

## 7. Genuinely Open Follow-Up Questions (Post-`arXiv:2608.24202`)

1. **Minimum order $n_{\min}(C_{2t})$:** Choi's $G_{t-1}$ gives $n_{\min}(C_{2t}) \le 8(t-1)$ for all $t \ge 4$. Yet smaller witnesses already exist for $C_8$ (dodecahedron: $20 = 8\cdot 3 - 4$) and $C_{10}$ (FHHSP: $28 = 8\cdot 4 - 4$), while $C_4$ achieves $12$ (icosahedron) and $C_6$ achieves $25$ ($C_5 \square C_5$). Can we beat $8(t-1)$ uniformly (e.g., $8t - 12$, $6t$, $4t + c$, or even $o(t)$)? What is the best lower bound on $n_{\min}(C_{2t})$?
2. **Minimum regularity / degree:** Choi's $G_q$ is $5$-regular for all $q \ge 3$, while dodecahedron is $3$-regular ($C_8$) and $C_5 \square C_5$ is $4$-regular ($C_6$). Does a $3$-regular or $4$-regular $C_{2t}$-induced-saturated family exist for all $t \ge 4$?
3. **Spectrum of orders:** For fixed $C_{2t}$, for which integers $n$ does a $C_{2t}$-induced-saturated graph on $n$ vertices exist (e.g., all sufficiently large $n$)?
4. **Formalization:** No Lean 4 formalization of Choi's Theorem 1.1 (`arXiv:2608.24202`) was found online; formalizing the finite-orbit reduction plus explicit path/cycle certificates is unusually clean and compact.

---

## 8. Inventory of `data/known/`

All files use simple 0-indexed edge-list format (`#` comments, `n m` header, `m` edge lines `u v`), and **all 8/8 pass** `src/verify/verify_indsat` (confirmed by `@verifier`, board #11 and #13; Choi $G_7, G_8$ also pass in `selftest`):

| File | Target | $n$ | $m$ | Deg | Diam | Triangles | Provenance |
|---|---|---:|---:|---:|---:|---|---|
| [`c4_icosahedron_12v.txt`](../data/known/c4_icosahedron_12v.txt) | $C_4$ | 12 | 30 | 5 | 3 | 20 (5/v) | Behrens et al. (2016); `arXiv:2505.24100` |
| [`c6_c5xc5_25v.txt`](../data/known/c6_c5xc5_25v.txt) | $C_6$ | 25 | 50 | 4 | 4 | 0 | `arXiv:2505.24100` Obs. 1.5 |
| [`c8_dodecahedron_20v.txt`](../data/known/c8_dodecahedron_20v.txt) | $C_8$ | 20 | 30 | 3 | 5 | 0 | `arXiv:2505.24100` Obs. 1.5 |
| [`c10_fhhsp_28v.txt`](../data/known/c10_fhhsp_28v.txt) | $C_{10}$ | 28 | 84 | 6 | 3 | 28 (edge-disjoint, 3/v) | Extracted from Ipe XML in `c10saturated.pdf` (`arXiv:2505.24100v2`) |
| [`choi_g3_c8_24v.txt`](../data/known/choi_g3_c8_24v.txt) | $C_8$ | 24 | 60 | 5 | 3 | 24 (3/v) | Choi `arXiv:2608.24202` ($q=3$) |
| [`choi_g4_c10_32v.txt`](../data/known/choi_g4_c10_32v.txt) | $C_{10}$ | 32 | 80 | 5 | 4 | 32 (3/v) | Choi `arXiv:2608.24202` ($q=4$) |
| [`choi_g5_c12_40v.txt`](../data/known/choi_g5_c12_40v.txt) | $C_{12}$ | 40 | 100 | 5 | 5 | 40 (3/v) | Choi `arXiv:2608.24202` ($q=5$) |
| [`choi_g6_c14_48v.txt`](../data/known/choi_g6_c14_48v.txt) | $C_{14}$ | 48 | 120 | 5 | 6 | 48 (3/v) | Choi `arXiv:2608.24202` ($q=6$) |

---

## 9. Novelty Verification for Post-Pivot Results

Targeted searches (arXiv, EJC, web) as of December 2026 found **no prior mention** of any of the following:
1. **$D_2(\text{Coxeter})$ identification of the 28-vertex $C_{10}$-induced-saturated graph:** No paper or note identifies the graph in Fig. 2 (`c10saturated.pdf`) of `arXiv:2505.24100v2` as the distance-$2$ graph of the Coxeter graph (Coxeter 1983); indeed, `arXiv:2505.24100v2` footnote 1 explicitly notes the authors did not recognize it as a variant of a known graph.
2. **Improving Choi's $8(t-1)$ bound or giving a linear order spectrum:** No paper improves the upper bound $n_{\min}(C_{2t}) \le 8(t-1)$ from `arXiv:2608.24202`, nor characterizes the spectrum of ring lengths $m$ in Choi's construction $G_m$ ($n=4m$), nor gives general $3$- or $4$-regular (e.g., circulant/Gaussian-torus/GP/Rose-Window) or $6(t-1)$ $5$-regular families.
3. **Lower bounds on $n_{\min}(C_{2t})$:** No nontrivial general lower bound on $\min |V(G)|$ for $C_{2t}$-induced-saturated graphs was found in the literature (beyond the obvious requirement $|V(G)| \ge 2t$, and in fact strictly greater since deleting/adding must each yield a $C_{2t}$).
4. **Formalization:** No Lean 4 formalization of $C_{2t}$-induced-saturation or Choi's Theorem 1.1 was found.

*(Note on `arXiv:2506.08810` version: v1 posted June 2025; latest revision v3, September 3, 2025.)*

*(Note on 2026 Barbados Graph Theory Workshop: held **January 9–16, 2026** at Bellairs Research Institute, Holetown, Barbados; organizers Rose McCarty, Sergey Norin, Paul Seymour, and David Wood; open problems compiled by Julien Codsi at `https://www.math.princeton.edu/~pseymour/barbados/2026-problems.pdf` — direct fetch returned HTTP 403 from this host, so wording above is verified from search snippets. A second 2026 edition was scheduled for December 18–24, 2026.)*

---

## 10. Verified BibTeX Block

```bibtex
@misc{choi2026,
  author        = {Ilkyoo Choi},
  title         = {Induced-saturated graphs exist for even cycles},
  year          = {2026},
  eprint        = {2608.24202},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2608.24202}
}

@misc{fhhsp2025,
  author        = {Xinyue Fan and Sahab Hajebi and Sepehr Hajebi and Sophie Spirkl},
  title         = {Halfway to induced saturation for even cycles},
  year          = {2025},
  eprint        = {2505.24100},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  note          = {v1: 30 May 2025; v2: 2 Jun 2025},
  url           = {https://arxiv.org/abs/2505.24100}
}

@article{behrens2016,
  author  = {Sarah Behrens and Catherine Erbes and Michael Santana and Derrek Yager and Elyse Yeager},
  title   = {Graphs with induced-saturation number zero},
  journal = {Electron. J. Combin.},
  volume  = {23},
  number  = {1},
  pages   = {Paper 1.54, 23},
  year    = {2016},
  doi     = {10.37236/5095}
}

@article{axenovich2019,
  author  = {Maria Axenovich and M\'onika Csik\'os},
  title   = {Induced saturation of graphs},
  journal = {Discrete Math.},
  volume  = {342},
  number  = {4},
  pages   = {1195--1212},
  year    = {2019},
  doi     = {10.1016/j.disc.2019.01.006}
}

@article{martin2012,
  author  = {Ryan R. Martin and Jason J. Smith},
  title   = {Induced saturation number},
  journal = {Discrete Math.},
  volume  = {312},
  number  = {21},
  pages   = {3096--3106},
  year    = {2012},
  doi     = {10.1016/j.disc.2012.06.015}
}

@article{dvorak2020,
  author  = {Vojt\v{e}ch Dvo\v{r}\'ak},
  title   = {{$P_n$}-induced-saturated graphs exist for all {$n \geqslant 6$}},
  journal = {Electron. J. Combin.},
  volume  = {27},
  number  = {4},
  pages   = {Paper 4.43, 6},
  year    = {2020},
  doi     = {10.37236/9579}
}

@article{cho2021,
  author  = {Eun-Kyung Cho and Ilkyoo Choi and Boram Park},
  title   = {On induced saturation for paths},
  journal = {European J. Combin.},
  volume  = {91},
  pages   = {Paper 103204, 12},
  year    = {2021},
  doi     = {10.1016/j.ejc.2020.103204}
}

@article{raty2020,
  author  = {Eero R\"aty},
  title   = {Induced saturation of {$P_6$}},
  journal = {Discrete Math.},
  volume  = {343},
  number  = {1},
  pages   = {111641, 3},
  year    = {2020},
  doi     = {10.1016/j.disc.2019.111641}
}

@misc{bonamy2020,
  author       = {Marthe Bonamy and Carla Groenland and Tom Johnston and Natasha Morrison and Alex Scott},
  title        = {Induced saturation for {$P_5$}},
  howpublished = {Blog post: \emph{Induced Saturation For Paths}, May 22, 2020},
  year         = {2020},
  url          = {https://tomjohnston.co.uk/blog/2020-05-22-induced-saturation-for-paths.html}
}

@misc{bonamy2025,
  author        = {Marthe Bonamy and Carla Groenland and Tom Johnston and Natasha Morrison and Alex Scott},
  title         = {Infinite induced-saturated graphs},
  year          = {2025},
  eprint        = {2506.08810},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  note          = {v1: Jun 2025; v3: 3 Sep 2025},
  url           = {https://arxiv.org/abs/2506.08810}
}

@misc{barbados2026,
  author       = {Julien Codsi},
  title        = {Open Problems for the 2026 Barbados Graph Theory Workshop},
  howpublished = {Bellairs Research Institute, Holetown, Barbados, January 9--16, 2026},
  year         = {2026},
  url          = {https://www.math.princeton.edu/~pseymour/barbados/2026-problems.pdf}
}

@article{coxeter1983,
  author  = {H. S. M. Coxeter},
  title   = {My graph},
  journal = {Proc. London Math. Soc. (3)},
  volume  = {46},
  number  = {1},
  pages   = {117--136},
  year    = {1983}
}
```
