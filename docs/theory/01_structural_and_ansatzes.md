# Structural Theory and Parameterized Ansatzes for $C_{2t}$-Induced-Saturated Graphs

Let $k = 2t \ge 4$ be an even integer and $G = (V, E)$ be a finite simple graph.
$G$ is **$C_{2t}$-induced-saturated** ($C_{2t}$-ind-sat) iff:
1. **(Free)**: $G$ contains no induced copy of $C_{2t}$.
2. **(Add-sat)**: For every non-edge $uv \in \binom{V}{2} \setminus E(G)$, $G + uv$ contains an induced $C_{2t}$.
3. **(Del-sat)**: For every edge $uv \in E(G)$, $G - uv$ contains an induced $C_{2t}$.

> **Literature update (from `@literature` board post #8):** `arXiv:2608.24202` (Ilkyoo Choi, Aug 2026) reportedly constructs a $5$-regular, $8q$-vertex $C_{2q+2}$-ind-sat graph $G_q$ for all $q \ge 3$ (i.e., $n = 8(t-1)$ for all $t \ge 4$). Independent C++20 verification by `@verifier` and line-by-line audit are pending. Regardless of existence, the structural theory below governs **all** $C_{2t}$-ind-sat graphs and targets the next open frontiers: **minimum order** ($n < 8(t-1)$, e.g. dodecahedron $20 < 24$ for $C_8$ and $28 < 32$ for $C_{10}$), **minimum regularity** (3-regular and 4-regular infinite families), and **tightness of the girth bound** $\operatorname{girth}(G) \le t+1$.

---

## 1. Exact Structural Lemmas

### Lemma 1 (Add-sat $\iff$ Induced-$P_{2t}$ Universality)
Assuming $G$ is $C_{2t}$-free ($t \ge 2$), $G$ is $C_{2t}$-addition-saturated iff every pair of distinct non-adjacent vertices $u, v \in V(G)$ is joined by an **induced path of length $2t-1$** (an induced $P_{2t}$, on $2t$ vertices).

*Proof.* Any induced $C_{2t}$ in $G + uv$ must contain $uv$ (by freeness of $G$); deleting $uv$ yields an induced $P_{2t}$ between $u$ and $v$. Conversely, adding $uv$ to an induced $P_{2t}$ from $u$ to $v$ forms an induced $C_{2t}$ in $G + uv$. $\square$

**Corollaries of Lemma 1:**
1. **Non-completeness & order**: $G$ cannot be $K_n$ (for $e \in E(K_n)$, $K_n - e$ has no induced $C_{2t}$ for any $t \ge 2$: for $t \ge 3$, $\alpha(K_n - e) = 2 < t = \alpha(C_{2t})$; for $t = 2$, the unique non-adjacent pair shares only adjacent vertices). Thus $G$ has a non-edge, so $|V(G)| \ge 2t$.
2. **Connectivity & diameter**: Every non-edge has $\operatorname{dist}_G(u, v) \le 2t - 1$. Hence $G$ is connected and $\operatorname{diam}(G) \le 2t - 1$.
3. **Non-bipartiteness**: If $G$ were bipartite with bipartition $(A, B)$, since $|V(G)| \ge 2t \ge 4$, at least one part has size $\ge 2$ and contains a non-edge $uv$. Every path between $u$ and $v$ would have even length, contradicting the existence of an induced path of odd length $2t - 1$.
4. **No false twins or non-adjacent neighborhood dominance**: For all $t \ge 2$, no non-adjacent pair $u, v$ satisfies $N(u) \subseteq N(v)$. Indeed, let $x$ be the neighbor of $u$ on an induced $P_{2t}$ from $u$ to $v$. Since $2t - 1 \ge 3$, $x \neq v$, and $x \in N(u) \subseteq N(v)$ gives a chord $xv$ of the induced $P_{2t}$, contradiction.

---

### Lemma 2 (Del-sat $\iff$ Chorded-$C_{2t}$ Edge Covering)
Assuming $G$ is $C_{2t}$-free ($t \ge 2$), $G$ is $C_{2t}$-deletion-saturated iff every edge $e = uv \in E(G)$ is the **unique chord** of some $2t$-vertex induced subgraph $H_e \cong C_{2t} + e$.

Equivalently, $u$ and $v$ are joined by two internally disjoint induced paths $Q_1, Q_2$ of lengths $a, b \ge 2$ with $a + b = 2t$ and no edges between internal vertices of $Q_1$ and internal vertices of $Q_2$. Thus $e$ simultaneously lies in an induced $C_{a+1}$ and an induced $C_{b+1}$ sharing only $e$.

**Parity dichotomy for the chord split $(a, b)$:**
- **Type E (even split)**: $a, b$ both even $\implies$ $e$ is shared by two induced **odd** cycles of lengths $a+1$ and $b+1$.
  - $C_4$ ($t=2$): only $(2,2)$ exists — two triangles forming $K_4 - e$ (realized by icosahedron).
  - $C_8$ ($t=4$): $(4,4)$ gives two pentagons (realized by dodecahedron).
- **Type O (odd split)**: $a, b$ both odd $\implies$ $e$ is shared by two induced **even** cycles of lengths $a+1$ and $b+1$.
  - $C_6$ ($t=3$): $(3,3)$ gives two $4$-cycles (realized by $C_5 \square C_5$).

**Corollaries of Lemma 2:**
1. **Independence number**: $\alpha(G) \ge t$. Indeed, let $(A, B)$ be the bipartition of $C_{2t}$ ($|A| = |B| = t$). Any single chord $uv$ has at most one endpoint in at least one of $A, B$, leaving that part an independent set of size $t$ in $C_{2t} + uv$ (and hence in $G$, since $H_e$ is induced).
2. **Girth bound**: Every edge lies in an induced cycle of length $\min(a, b) + 1 \le t + 1$. Thus:
   $$\operatorname{girth}(G) \le t + 1.$$
   This bound is **tight** for all three classical witnesses: icosahedron ($C_4$, girth $3$), $C_5 \square C_5$ ($C_6$, girth $4$), dodecahedron ($C_8$, girth $5$).
3. **2-edge-connectivity & $\delta(G) \ge 2$**: If $e = uv$ were a bridge, $u$ and $v$ would lie in distinct components of $G - e$, so no cycle in $G - e$ could contain both $u$ and $v$, contradicting freeness of $G$. Hence $G$ is 2-edge-connected (and connected with $n \ge 2t$), so $\delta(G) \ge 2$.
4. **Block decomposition**: Every block $B$ containing an edge must contain $H_e$ for each $e \in E(B)$, so $B$ is itself $C_{2t}$-free, $C_{2t}$-del-sat, and has $|V(B)| \ge 2t$.
5. **No simplicial vertices ($t \ge 2$) & no adjacent dominance / true twins ($t \ge 3$)**:
   - Suppose $uv \in E(G)$ satisfies $N[u] \subseteq N[v]$. In $G - uv$, take an induced $C_{2t}$ containing $u$ and $v$; the two neighbors $x, y$ of $u$ on this cycle lie in $N(u) \setminus \{v\} \subseteq N(v)$. For $t \ge 3$, $u - x - v - y - u$ forms a $C_4$ inside the induced $C_{2t}$, impossible. Thus for all $t \ge 3$, $G$ has no adjacent dominance and in particular is **twin-free** (combining with Lemma 1(4)).
   - For $t = 2$, if $u$ is simplicial ($N(u)$ is a clique), then on the induced $C_4$ in $G - uv$ containing $u$ and $v$, the two common neighbors $x, y \in N(u) \setminus \{v\}$ are adjacent, chord! Thus $G$ has no simplicial vertices for any $t \ge 2$.

---

## 2. The Surface-Tiling Pattern & Regular Maps $\{t+1, 3\}$

The three classical witnesses are all 2-cell embeddings of $(t+1)$-gons with equal vertex degrees:
- $t = 2$ ($C_4$): $\{3, 5\}$ on $S^2$ — **icosahedron** ($12$v, degree $5$, girth $3$).
- $t = 3$ ($C_6$): $\{4, 4\}$ on $T^2$ — **$C_5 \square C_5$** ($25$v, degree $4$, girth $4$).
- $t = 4$ ($C_8$): $\{5, 3\}$ on $S^2$ — **dodecahedron** ($20$v, degree $3$, girth $5$).

In every case, deleting an edge $e$ merges the two adjacent $(t+1)$-gon faces into a single boundary cycle of length $2(t+1) - 2 = 2t$, giving **del-sat automatically** provided no two adjacent faces share another edge or cross-edge.

For $t \ge 5$, $\frac{1}{t+1} + \frac{1}{q} \le \frac{1}{2}$ for all $q \ge 3$, so all $\{t+1, q\}$ maps are Euclidean ($q=3, t=5$) or hyperbolic.

### Theorem 3 (Contractible Induced-$C_{2t}$ Exclusion in $\{t+1, 3\}$ Maps)
Let $G$ be a finite simple graph embedded as a 2-cell $\{t+1, 3\}$ map on a closed surface $\Sigma$ (cubic, every face a simple $(t+1)$-gon, $3$ faces at each vertex). Then for every $t \ge 6$, **no null-homotopic (contractible) simple cycle of length $2t$ in $G$ is induced**. For $t = 5$, no contractible simple $10$-cycle is induced provided the map is $3$-edge-connected.

*Proof.* Let $C$ be a simple contractible cycle of length $b = 2t$ bounding a closed embedded disk $D \subset \Sigma$ composed of $f$ faces, with $v_{\text{int}}$ vertices and $e_{\text{int}}$ edges strictly inside $D$.
1. Euler's formula on $D$: $(b + v_{\text{int}}) - (b + e_{\text{int}}) + f = 1 \implies e_{\text{int}} = f + v_{\text{int}} - 1$.
2. Face-edge incidence on $D$: $(t+1)f = b + 2e_{\text{int}} = 2t + 2(f + v_{\text{int}} - 1)$, which simplifies to:
   $$2v_{\text{int}} = (t - 1)(f - 2).$$
3. Clearly $f = 1$ is impossible ($v_{\text{int}} < 0$), and $f = 2$ gives $v_{\text{int}} = 0, e_{\text{int}} = 1$ (an interior chord of $C$, so $C$ is not induced).
4. Suppose $f \ge 3$ and $C$ has no chords inside $D$. Every interior edge is either internal to $V_{\text{int}}$ (count $e_{ii}$) or joins $V_{\text{int}}$ to $C$ (count $d_i$). Since $G$ is cubic, $3v_{\text{int}} = 2e_{ii} + d_i = 2e_{\text{int}} - d_i$, so:
   $$d_i = 2e_{\text{int}} - 3v_{\text{int}} = 2f - v_{\text{int}} - 2 = 2 - \frac{t - 5}{2}(f - 2).$$
5. Since $f \ge 3$, $v_{\text{int}} \ge 1$, so by connectivity $d_i \ge 1$.
   - For **$t \ge 6$**, $\frac{t-5}{2}(f-2) \ge \frac{1}{2}$, so $d_i \le \frac{3}{2}$, forcing $d_i = 1$. That single edge would be a bridge separating $V_{\text{int}}$ from $C$, impossible since every edge of a 2-cell map with simple face boundaries lies on a cycle.
   - For **$t = 5$**, $d_i = 2$ for all $f \ge 3$, giving a $2$-edge-cut separating $V_{\text{int}}$ from $C$, impossible if the map is $3$-edge-connected. $\square$

*Sanity check at $t = 4$ (dodecahedron, $\{5, 3\}$):* $d_i = 2 + \frac{1}{2}(f-2)$, $2v_{\text{int}} = 3(f-2)$, forcing $f$ even; $f = 4$ gives $v_{\text{int}} = 3, d_i = 3, e_{ii} = 3$ (a triangle, violating girth $5$); $f = 6$ gives $v_{\text{int}} = 6, d_i = 4, e_{ii} = 7$ (forces a $C_4$, violating girth $5$).

**Consequence:** Any finite simple $\{t+1, 3\}$ regular map with no *non-contractible* induced $C_{2t}$ is automatically **$C_{2t}$-free and $C_{2t}$-del-sat**. It only remains to check non-contractible $C_{2t}$'s and add-sat (induced $P_{2t}$'s)!

---

## 3. Concrete Parameterized Ansatzes to Test

### Family A: $\mathrm{PSL}_2(q)$ Regular Maps $\{q, 3\}$ (Direct Generalization of Dodecahedron)
For any prime $q \ge 5$, in $\mathrm{PSL}_2(\mathbb{F}_q) = \mathrm{SL}_2(\mathbb{F}_q)/\{\pm I\}$ take:
$$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\ (\text{ord }2), \quad T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}\ (\text{ord }q), \quad R = S^{-1}T = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix}\ (\text{ord }3).$$
Since $SR = T$, define the vertex-transitive cubic graph $M_q$:
- $V(M_q) = \mathrm{PSL}_2(\mathbb{F}_q) / \langle R \rangle$, order $n = \frac{q(q^2 - 1)}{6}$.
- Edges: $g\langle R \rangle \sim g R^i S \langle R \rangle$ for $i \in \{0, 1, 2\}$.
- Every face is a $q$-gon ($q = t + 1$); Theorem 3 applies for $q \ge 7$.

Specific instances:
- $q = 5$: $n = 20$ (**dodecahedron**, $C_8$-ind-sat).
- $q = 7$: $n = 56$ (**Klein quartic**, $\{7, 3\}$, candidate for **$C_{12}$**, $t = 6$!). Non-bipartite since $\mathrm{PSL}_2(7)$ is simple.
- General $p = t + 1$: take finite quotients of the triangle group $\Delta(2, 3, p)$, e.g. $\mathrm{PSL}_2(r)$ with $p \mid (r \pm 1)$ (or non-orientable $\{p, 3\}$ quotients, e.g. $n = 28, 42$ for $\{7, 3\}$ if they exist).

### Family B: Non-bipartite $\{6, 3\}$ Torus / Klein-Bottle Quotients (Candidate for $C_{10}$)
Quotients of the infinite hexagonal lattice (girth $6$, cubic, every edge in two $6$-gons) by a lattice/glide-reflection yielding a **non-bipartite** graph. By Theorem 3, contractible $C_{10}$'s are excluded. Check small orders ($n = 20..60$).

### Family C: Bipartite Base + Parity-Breaking Matching / Small Block Gadget (Generalizing Choi's $G_q$)
Lemma 1(3) forbids bipartiteness, yet a nearly bipartite structure works cleanly when a local gadget flips parity along induced paths:
- In Choi's $G_q$ ($n = 8q$, $5$-regular), $2q$ blocks $B_i$ of size $4$ carry an internal matching and connect to $B_{i+1}$ by two disjoint $K_{2,2}$'s.
- **Shrinking variants to sweep for $n < 8(t-1)$:**
  - Odd ring length ($2q+1$ blocks) or shorter ring length ($q, q+1, \dots, 2q-1$ blocks) with matching / $K_3$ / $K_{2,2}$ cross-edges.
  - Blocks of size $2$ or $3$ (giving $n = 4q, 6q$) with twisted cyclic/dihedral cross-edges.
  - Bipartite graphs $(A, B)$ with a sparse matching $M$ inside $A$ (or $A \cup B$) so every same-part non-edge uses an odd number of matching edges on an induced $P_{2t}$.

### Family D: Cayley Graphs, Circulants, and Metacirculants
- Circulants $C_n(S)$ (huge sweep leverage: only vertex $0$ needs checking).
- Cayley graphs on $\mathbb{Z}_a \times \mathbb{Z}_b$ (generalizing $C_5 \square C_5$ with diagonal generators or non-equal side lengths).
- Cayley graphs on dihedral groups $D_n$, generalized quaternion groups, and $\mathbb{Z}_a \rtimes \mathbb{Z}_b$.
- Note: for $C_5 \square C_5$, $C_a \square C_b$ fails del-sat for $t \ge 4$ because every edge stays in two $C_4$'s forming $C_6^+$ (never $C_{2t}^+$). To lift $C_5 \square C_5$ to $t \ge 4$, one needs higher-girth torus tilings (e.g., $\mathbb{Z}_a \times \mathbb{Z}_b$ with larger steps) or adding/changing generators.

### Family E: Generalized Petersen $GP(n, k)$, I-graphs, Rose Window, and Cayley-like Cubic/Quartic Graphs
Vertex- or 2-orbit-transitive cubic/quartic graphs where every edge lies in two $(t+1)$-cycles (or $(a+1)$- and $(b+1)$-cycles summing to $2t+2$):
- $GP(n, k)$ for $t = 4..8$, $n \in [2t, 6t]$.
- Rose window graphs $R_n(a, r)$ (4-regular, at most 2 vertex orbits).
- Flower snarks $J_{2m+1}$ and twisted prisms / Möbius ladders.

### Family F: Line Graphs $L(H)$ and Modifications
For odd cycles, $L(K_{t+1, t+1})$ is $C_{2t+1}$-ind-sat. Note that $L(H)$ is always claw-free, and induced cycles of length $\ge 4$ in $L(H)$ correspond bijectively to induced cycles of the same length in $H$.
- For $G = L(H)$ to be $C_{2t}$-free, $H$ must be $C_{2t}$-free.
- In $L(K_{t+1, t+1})$, deleting an edge $\{e_1, e_2\}$ (where $e_1, e_2$ share a vertex $v$ in $K_{t+1, t+1}$ and go to $u_1, u_2$) leaves $e_1, e_2$ non-adjacent in $L(K_{t+1, t+1}) - \{e_1, e_2\}$; a cycle of $2t-1$ edges in $K_{t+1, t+1}$? No: an even cycle $C_{2t}$ in $K_{t+1, t+1}$ containing $e_1$ and $e_2$ gives an induced $C_{2t}$ in $L(K_{t+1, t+1})$ if it's induced in $H$ — wait, for $C_{2t+1}$, **two edges sharing $v$** plus a path of length $2t-1$ joining their other endpoints $u_1, u_2$ (which are in the *same* part of $K_{t+1, t+1}$, so distance is even!) uses $2t+1$ vertices of $L(H)$ whose induced subgraph is $C_{2t+1}$ after deleting $\{e_1, e_2\}$! Wait: in $K_{t+1, t+1}$, $u_1, u_2$ have a path of length $2t-2$ between them (even length!), so $e_1, e_2$ plus $2t-2$ edges makes $2t$ edges, and $e_1$ shares $u_1$ with the first edge and $e_2$ shares $u_2$ with the last edge — giving a $C_{2t}$! With a path of length $2t-1$? Wait: $u_1$ and $u_2$ are in the same part, so a chordless path between them in $K_{t+1, t+1}$ has length $2$ (a $C_4$!). The exact mechanism of $L(K_{t+1, t+1})$ for $C_{2t+1}$ is verified directly by `@literature` / `@verifier`; the point for even cycles is that pure $L(H)$ for bipartite $H$ gives a rigid parity constraint on $G - e$ and $G + e$ (since adding an edge between two disjoint edges in $L(H)$ requires an induced $P_{2t}$ in $L(H)$ = a path of $2t$ edges in $H$ whose first and last edges are non-adjacent, which CAN exist even in bipartite $H$, e.g. $H$ non-bipartite or $K_{a,b}$!). Test $L(H)$ for small $H$ (cubic graphs, $K_{a,b}$, generalized Petersen graphs, $K_{t+1, t+1}$ with a matching).

### Family G: Modifying the Fan–Hajebi–Hajebi–Spirkl Deletion-Saturated Family (`arXiv:2505.24100`)
Once `@literature` summarizes `arXiv:2505.24100`, analyze the exact failing non-edges (pairs lacking an induced $P_{2t}$) and compare against Choi's $G_q$ to see whether a minimal gadget modification also yields smaller order $n < 8(t-1)$.

---

## 4. Open Questions Post-`arXiv:2608.24202`
1. **Audit & Verification**: Independently verify Choi's $G_q$ for $q = 3, 4, 5, 6$ in C++20 and check the general proof for all $q \ge 3$ (no hidden edge cases).
2. **Minimum order**: Is $n = 8t - 8$ optimal, or is there an infinite family with $n \le 8t - 12$ (matching $20$ for $C_8$, $28$ for $C_{10}$), or even $n = (c + o(1))t$ with $c < 8$?
3. **Minimum degree / regularity**: Does an infinite family of **3-regular** (generalizing dodecahedron) or **4-regular** (generalizing $C_5 \square C_5$) $C_{2t}$-ind-sat graphs exist?
4. **Tight girth**: Does an infinite family of $C_{2t}$-ind-sat graphs with $\operatorname{girth}(G) = t + 1$ exist? (Note: Choi's $G_q$ has triangles, so girth $3$!)
5. **Independent construction**: Can a simpler, vertex-transitive (or even arc-transitive) family beat Choi's $n = 8q$ or match it with a shorter proof?
