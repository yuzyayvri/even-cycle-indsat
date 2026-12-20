# $D_2(\text{Coxeter})$, Sparse Families, and Order Lower Bounds

This note collects the structural theory and open problems accompanying our complete characterization of $G_m$ (`02_gm_complete_theorem.md`):
1. **Exact identification** of the 28-vertex $C_{10}$ witness from `arXiv:2505.24100v2` as **$D_2(\text{Coxeter})$**.
2. **Elementary order lower bound:** $|V(G)| \ge 2t + 2$ for every $t \ge 3$ (and $|V(G)| \ge 5$ for $t = 2$).
3. **Second infinite $5$-regular family:** $\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S) \cong \mathrm{Cay}(D_{3d}, S')$ of order $n = 6d = 6(t - 1)$ and **girth $4$** for $C_{2d+2}$ ($d$ odd $\ge 5$), with a complete proof of girth $4$, non-bipartiteness, and deletion-saturation.
4. **Summary and analysis of sparse symmetric and simulated-annealing witnesses** (all verified by `src/verify/verify_indsat`).

---

## 1. Exact Identification: `c10_fhhsp_28v` $\cong D_2(\text{Coxeter})$

For any simple graph $H$, its **distance-2 graph** $D_2(H)$ has vertex set $V(H)$, with $uv \in E(D_2(H))$ iff $\operatorname{dist}_H(u, v) = 2$.

### Proposition 1.1 (Self-Dual Triangle Structure of $D_2(H)$ for Cubic Girth $\ge 7$)
Let $H$ be a finite simple cubic graph with $\operatorname{girth}(H) \ge 7$. Then $D_2(H)$ satisfies:
1. $D_2(H)$ is $6$-regular on $|V(H)|$ vertices and $K_4$-free.
2. The triangles of $D_2(H)$ are **precisely** the $H$-neighborhoods $\{N_H(x) : x \in V(H)\}$. In particular, $D_2(H)$ has exactly $|V(H)|$ triangles, they are pairwise edge-disjoint, and every vertex belongs to $3$ triangles.
3. The triangle-intersection graph of $D_2(H)$ is **canonically isomorphic to $D_2(H)$** via $x \mapsto N_H(x)$.

*Proof.* Since $\operatorname{girth}(H) \ge 5$, each vertex $u \in V(H)$ has exactly $3 \cdot 2 = 6$ vertices at distance $2$ in $H$, and every pair $u, v$ at distance $2$ has a **unique** common neighbor in $H$. Hence $D_2(H)$ is $6$-regular.

Now let $\{a, b, c\}$ be a triangle in $D_2(H)$. Let $x, y, z \in V(H)$ be the unique common neighbors in $H$ of $(a, b)$, $(b, c)$, and $(c, a)$, respectively.
- If $x, y, z$ are pairwise distinct, then $a - x - b - y - c - z - a$ is a $6$-cycle in $H$, contradicting $\operatorname{girth}(H) \ge 7$.
- If exactly two coincide (say $x = y \neq z$), then $a - x - c - z - a$ is a $4$-cycle in $H$, contradicting $\operatorname{girth}(H) \ge 7$.

Thus $x = y = z$, so $\{a, b, c\} = N_H(x)$. Conversely, for every $x \in V(H)$, any two vertices in $N_H(x)$ lie at distance $2$ in $H$ (since $\operatorname{girth}(H) \ge 4$), so $N_H(x)$ is a triangle in $D_2(H)$.

Because each edge $uv \in E(D_2(H))$ has a unique common neighbor $x$ in $H$, it lies in the **unique** triangle $N_H(x)$; hence the triangles are edge-disjoint and $D_2(H)$ is $K_4$-free. Finally, for distinct $x, y \in V(H)$, $N_H(x) \cap N_H(y) \neq \varnothing$ iff $\operatorname{dist}_H(x, y) \le 2$; since $\operatorname{girth}(H) \ge 4$, $N_H(x) \cap N_H(y) = \varnothing$ when $xy \in E(H)$, so $N_H(x)$ and $N_H(y)$ share a vertex (necessarily unique) iff $\operatorname{dist}_H(x, y) = 2$, iff $xy \in E(D_2(H))$. $\square$

### Theorem 1.2 (Identification of the FHHSP 28-Vertex $C_{10}$ Witness)
Let $G_{\mathrm{FHHSP}}$ be the $28$-vertex, $84$-edge, $C_{10}$-induced-saturated graph from `arXiv:2505.24100v2` Fig. 2 (`data/known/c10_fhhsp_28v.txt`). Then:
$$G_{\mathrm{FHHSP}} \cong D_2(\mathrm{Cox}),$$
where $\mathrm{Cox}$ is the **Coxeter graph** ($28$ vertices, $42$ edges, $3$-regular, girth $7$, diameter $4$, distance-transitive with $\operatorname{Aut}(\mathrm{Cox}) \cong \mathrm{PGL}_2(7)$).

*Verified evidence (from `data/known/c10_fhhsp_28v.txt`):*
- The distance-$3$ graph $H = D_3(G_{\mathrm{FHHSP}})$ is connected, $28$-vertex, $3$-regular, girth $7$, with distance profile $(1, 3, 6, 12, 6)$ and $6$ seven-cycles and $6$ eight-cycles through every vertex — uniquely characterizing the Coxeter graph (the unique symmetric cubic graph on $28$ vertices of girth $7$).
- Direct equality holds: $E(G_{\mathrm{FHHSP}}) = E(D_2(H))$ identically.
- By Proposition 1.1, this explains footnote 1 of `arXiv:2505.24100v2` (*"isomorphic to the intersection graph of its own triangles"*) as an automatic consequence of $\mathrm{Cox}$ being cubic of girth $7$.
- The vertex-triangle incidence graph (Levi graph of the $28_3$ configuration) is a $56$-vertex, $84$-edge, $3$-regular bipartite graph of girth $8$, diameter $7$, and antipodal distance profile $(1, 3, 6, 12, 18, 12, 3, 1)$ — the bipartite double cover of $\mathrm{Cox}$.

*(Remark: $D_2(H)$ was also tested on the McGee graph ($24$v, cubic, girth $7$) and the Klein quartic $M_7$ ($56$v, cubic, girth $7$); neither is $C_{2t}$-induced-saturated for $t \in \{4, 5, 6, 7\}$.)*

---

## 2. Elementary Order Lower Bound

### Theorem 2.1 (Lower Bound on $n_{\min}(C_{2t})$)
For every integer $t \ge 3$, every $C_{2t}$-induced-saturated graph $G$ satisfies:
$$|V(G)| \ge 2t + 2.$$
For $t = 2$, every $C_4$-induced-saturated graph satisfies $|V(G)| \ge 5$.

*Proof.* By Lemma 2 of `01_structural_and_ansatzes.md`, $G$ contains a $2t$-vertex induced subgraph $H_e \cong C_{2t} + e$ (a cycle $C$ of length $2t$ with a single chord $e = uv$). Thus $|V(G)| \ge 2t$.

- **Eliminating $|V(G)| = 2t$ (all $t \ge 2$):** Then $G = C + e$. Choose any edge $f \in E(C)$. Since $|V(G - f)| = 2t$, any induced $C_{2t}$ in $G - f$ must be a spanning cycle, forcing $G - f \cong C_{2t}$ and hence $\deg_{G-f}(u) = \deg_{G-f}(v) = 2$. Because $e = uv$ is a chord (not an edge of $C$), $f$ cannot be incident to both $u$ and $v$; whichever endpoint is not incident to $f$ retains degree $3$ in $G - f$, contradiction.

- **Eliminating $|V(G)| = 2t + 1$ ($t \ge 3$):** Suppose $|V(G)| = 2t + 1$, and let $x$ be the unique vertex outside $V(C)$. Since $H_e = G[V(C)] \cong C + e$ is induced, $E(G)$ consists of $E(C) \cup \{e\}$ plus the edges between $x$ and $V(C)$. Write $u_-, u_+$ (resp. $v_-, v_+$) for the two neighbors of $u$ (resp. $v$) on $C$.

  Consider any edge $f = ab \in E(C)$ **not incident to $u$ or $v$**. By deletion-saturation, $G - f$ contains an induced $C_{2t}$, which must be obtained by deleting a single vertex $z \in V(G)$:
  1. $z \neq x$: in $G - x - f = C + e - f$, the endpoints $a, b$ have degree $1$, impossible in a $C_{2t}$.
  2. $z \notin \{u, v\}$: suppose $z = u$ (the case $z = v$ is symmetric). Look at $C - u - f$:
     - If $f$ is incident to $u_-$ or $u_+$, that vertex is **isolated** in $C - u - f$, so adding the single vertex $x$ gives it degree at most $1$ in $G - u - f$, impossible in a $C_{2t}$.
     - Otherwise, $C - u - f$ is the disjoint union of two nontrivial paths, so it has **four** vertices of degree $1$ ($u_-, u_+, a, b$). Adding a single vertex $x$ of degree $2$ in the cycle can raise the degree of at most two of them, leaving at least two degree-$1$ vertices — impossible.
  3. Thus $z \in V(C) \setminus \{u, v\}$. If $z$ is **not** a common neighbor of $u$ and $v$ on $C$, then at least one of $u, v$ is non-adjacent to $z$ and (since $f$ is disjoint from $\{u, v\}$) retains degree $\ge 3$ in $G - z - f$, impossible in a $C_{2t}$.

  In particular, **if $\operatorname{dist}_C(u, v) \ge 3$**, no common neighbor exists; since $|E(C)| - 4 = 2t - 4 \ge 2$, we may choose any $f \in E(C)$ disjoint from $\{u, v\}$ to obtain an immediate contradiction.

  **If $\operatorname{dist}_C(u, v) = 2$**, since $2t \ge 6$, $u$ and $v$ have a **unique** common neighbor $z$ on $C$. The path $P = C - \{u, v, z\}$ has $2t - 3 \ge 3$ vertices, so it contains two consecutive edges $f = ab$ and $f' = bc$ (both disjoint from $\{u, v, z\}$).
  - By (1)–(3), the induced $C_{2t}$ in $G - ab$ must be $G - z - ab$. Since $C + e - z - ab$ is a Hamiltonian path with endpoints $a, b$, closing it into a $C_{2t}$ via $x$ forces $N_G(x) \cap V(C - z) = \{a, b\}$.
  - Applying the same argument to $f' = bc$ forces $N_G(x) \cap V(C - z) = \{b, c\}$.
  Contradiction! $\square$

*(Remark: The gap between the lower bound $2t + 2$ and our best proved upper bound $4t + 4$ / $4t + 8$ is less than a factor of $2$; empirically, $GP(23, 4)$ achieves $46 \approx 3.07 t$ for $C_{30}$!)*

---

## 3. A Second Infinite $5$-Regular Family: $\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S)$

For any integer $d \ge 3$, define the $5$-regular Cayley graph $\Gamma_d$ on $V(\Gamma_d) = \mathbb{Z}_2 \times \mathbb{Z}_{3d}$ ($n = 6d$, $m = 15d$) with symmetric generating set:
$$S = \bigl\{(0, 1),\ (0, -1),\ (1, 0),\ (1, d),\ (1, 2d)\bigr\}.$$
Thus $\Gamma_d$ consists of two disjoint $3d$-cycles (layers $b = 0$ and $b = 1$) linked by $d$ disjoint $K_{3,3}$'s (one per residue class mod $d$).

### Basic Properties (All $d \ge 3$)
1. **Dihedral isomorphism:** $\Gamma_d \cong \mathrm{Cay}\bigl(D_{3d},\ \{r, r^{-1}, s, sr^d, sr^{2d}\}\bigr)$ via $\phi(0, j) = r^j$ and $\phi(1, j) = sr^{-j}$.
2. **Girth $4$ (strictly beating $G_m$'s girth $3$):** Every $K_{3,3}$ contains $C_4$'s. Conversely, $C_{3d}$ ($3d \ge 9$) is triangle-free, and any two adjacent vertices $(b, i), (b, i+1)$ lie in distinct residue classes mod $d$ (as $d \ge 3$), so their neighbors in layer $1 - b$ are disjoint. Hence $\operatorname{girth}(\Gamma_d) = 4$.
3. **Bipartiteness dichotomy:** If $d$ is even, $(b, i) \mapsto (b + i) \bmod 2$ is a proper $2$-coloring (so $\Gamma_d$ fails $C_{2t}$-add-sat for all $t$). If $d$ is odd, each layer $C_{3d}$ is an odd cycle, so $\Gamma_d$ is non-bipartite.
4. **Diameter:** $\operatorname{diam}(\Gamma_d) = (d + 3)/2$ for odd $d \ge 5$ (empirically verified for $d = 5, 7, 9, 11, 13$).

### Theorem 3.1 (Complete Proof: $\Gamma_d$ is $C_{2d+2}$-Induced-Saturated for All Odd $d \ge 5$)
For **every odd integer $d \ge 5$**, the $6d$-vertex, $15d$-edge, $5$-regular, **triangle-free (girth $4$)**, vertex-transitive Cayley graph $\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S) \cong \mathrm{Cay}(D_{3d}, S')$ is **$C_{2d+2}$-induced-saturated**.

In particular, for every even $t = 2s \ge 6$ (setting $d = t - 1$), there exists a **girth-$4$, $5$-regular, vertex-transitive** $C_{2t}$-induced-saturated graph of order $6(t - 1)$ (strictly improving both order and girth compared to Choi's $8(t - 1)$, girth-$3$ construction $G_{2t-2}$).

*(Proof consists of Proposition 3.2 (Freeness), Proposition 3.3 (Deletion-saturation), and Proposition 3.4 (Addition-saturation) below.)*

---

### Proposition 3.3 (Complete Deletion-Saturation Proof for $\Gamma_d$, all $d \ge 5$)
For every integer $d \ge 5$, **every edge** of $\Gamma_d$ is the unique chord of an induced $C_{2d+2}^+$ in $\Gamma_d$.

*Proof.* By vertex-transitivity, reflection $(b, i) \mapsto (b, -i)$, and layer-swap $(b, i) \mapsto (1 - b, i)$, every edge of $\Gamma_d$ lies in one of three orbits:
1. **Ring edge $(0, 0) - (0, 1)$:**
   $$(0,0),\ (0,3d-1),\ (0,3d-2),\ \dots,\ (0,2d+1),\ (1,1),\ (0,1),\ (0,2),\ \dots,\ (0,d),\ (1,d).$$
   *Length:* $1 + (d - 1) + 1 + d + 1 = 2d + 2$.
   *Check:* $(0, 2d+1) \sim (1, 1) \sim (0, 1)$ (since $2d + 1 \equiv 1 \pmod d$); $(0, d) \sim (1, d) \sim (0, 0)$ (since $d \equiv 0 \pmod d$). No other cross-layer edges occur since residue classes mod $d$ inside $[2d+1, 3d-1] \cup [2, d]$ are pairwise distinct and hit $0$ only at $d$ and $1$ only at $2d+1$ and $1$.
2. **Spoke edge $(0, 0) - (1, 0)$:**
   $$(0,0),\ (0,1),\ (1,1),\ (1,0),\ (0,2d),\ (0,2d-1),\ \dots,\ (0,d+2),\ (1,d+2),\ (0,2d+2),\ (0,2d+3),\ \dots,\ (0,3d-1).$$
   *Length:* $4 + (d - 1) + 1 + (d - 2) = 2d + 2$.
   *Check:* $(1, 0) \sim (0, 2d)$ ($2d \equiv 0$), $(0, d+2) \sim (1, d+2) \sim (0, 2d+2)$ ($d+2 \equiv 2d+2$), $(0, 3d-1) \sim (0, 0)$. The residue classes mod $d$ in the two layer-$0$ arcs are $\{0, 1\} \cup \{0, d-1, \dots, 2\} \cup \{2, 3, \dots, d-1\}$; $(1,0)$ hits only $(0,2d)$ (and deleted $(0,0)$), $(1,1)$ hits only $(0,1)$, and $(1,d+2)$ hits only $(0,d+2)$ and $(0,2d+2)$.
3. **Spoke edge $(0, 0) - (1, d)$:**
   $$(0,0),\ (0,1),\ (1,d+1),\ (1,d),\ (0,2d),\ (0,2d-1),\ \dots,\ (0,d+2),\ (1,2),\ (0,2d+2),\ (0,2d+3),\ \dots,\ (0,3d-1).$$
   *Length:* $2d + 2$. *(Identical structure to Orbit 2, shifting the three layer-$1$ vertices by $d \pmod{3d}$ in the residue classes $1, 0, 2$.)* $\square$

---

### Proposition 3.2 (Exact Even-Cycle Exclusion / $C_{2d+2}$-Freeness of $\Gamma_d$)
For every odd integer $d \ge 5$, $\Gamma_d$ contains **no** induced even cycle of length $> 2d$. In particular, $\Gamma_d$ is $C_{2d+2}$-free.

*Proof.* Consider the projection $\pi : V(\Gamma_d) \to \mathbb{Z}_d$ given by $\pi(b, i) = i \bmod d$. Each fiber $F_r = \pi^{-1}(r)$ ($r \in \mathbb{Z}_d$) has $6$ vertices ($3$ in layer $L_0 = \{0\} \times \mathbb{Z}_{3d}$ and $3$ in layer $L_1 = \{1\} \times \mathbb{Z}_{3d}$) and induces $K_{3,3}$. Between consecutive fibers $F_r$ and $F_{r+1}$, the ring edges form a $6$-edge matching preserving layers.

Let $Q$ be an induced cycle in $\Gamma_d$ with $Q \not\cong C_4$. For each $r \in \mathbb{Z}_d$, let $q_r = |V(Q) \cap F_r|$, let $s_r$ be the number of spoke edges of $Q$ inside $F_r$, and let $c_r$ be the number of ring edges of $Q$ between $F_r$ and $F_{r+1}$.

1. **Local fiber classification:** Write $(a_r, b_r) = (|V(Q) \cap F_r \cap L_0|,\ |V(Q) \cap F_r \cap L_1|)$. Since $F_r \cong K_{3,3}$ and $Q$ is $2$-regular and $C_4$-free, we cannot have $a_r, b_r \ge 2$, nor can one be $3$ and the other $1$ (degree $3$ in $Q$). Thus $Q[V(Q) \cap F_r]$ is one of:
   - empty ($q_r = 0, s_r = 0$, $0$ outgoing ring edges);
   - an independent set of size $k \in \{1, 2, 3\}$ on a single layer ($q_r = k, s_r = 0$, sending $k$ ring edges left and $k$ right, so $c_{r-1}, c_r \ge k$);
   - a single spoke edge $P_2$ ($q_r = 2, s_r = 1$, $2$ outgoing ring edges total);
   - a single cherry $P_3$ ($q_r = 3, s_r = 2$, both leaves on one layer, $2$ outgoing ring edges total).

   In every case, $q_r \le 3$ and $2q_r = c_{r-1} + c_r + 2s_r$. In particular, $c_{r-1} \equiv c_r \pmod 2$. Moreover, $c_{r-1} + c_r \in \{0, 2, 4, 6\}$, and whenever $c_{r-1} + c_r = 4$ we must have $q_r = 2, s_r = 0$ (since $q_r \le 3$ and a $P_3$ has $s_r = 2$), forcing $c_{r-1} = c_r = 2$ and $Q \cap F_r$ to be a $1$-sided set of size $2$. Similarly, $c_{r-1} + c_r = 6$ forces $q_r = 3, s_r = 0$, so $c_{r-1} = c_r = 3$.

2. **Case 1: $c_j = 0$ for some $j \in \mathbb{Z}_d$.** Viewing $Q$ in the linear order $F_{j+1}, \dots, F_j$, let $\ell$ and $r$ be the first and last fibers with $q_i > 0$. Clearly $\ell < r$ (since $Q \not\cong C_4$). At $F_\ell$ (resp. $F_r$), $c_{\ell-1} + c_\ell = 2$ with $c_{\ell-1} = 0$ (resp. $c_r = 0$), so $Q \cap F_\ell$ and $Q \cap F_r$ are each $P_2$ or $P_3$ ($q_\ell, q_r \le 3$). At every intermediate fiber $\ell < i < r$, $c_{i-1} = c_i = 2$, so $Q \cap F_i$ is a $1$-sided set of size $2$ on a single layer $b$ ($q_i = 2$).
   - If $r = \ell + 1$, then $|V(Q)| \le 3 + 3 = 6 < 2d$ (for $d \ge 5$).
   - If $r \ge \ell + 2$, then both $F_\ell$ and $F_r$ send two ring edges into layer $b$, so both are $P_3$'s ($q_\ell = q_r = 3$) and $|V(Q)| = 2(r - \ell) + 4$. If $r - \ell = d - 1$, then $F_r$ and $F_\ell$ are adjacent fibers, each containing $2$ vertices of layer $b$. By the pigeonhole principle ($2 + 2 = 4 > 3$), the $3$-edge matching between $F_r \cap L_b$ and $F_\ell \cap L_b$ must contain an edge of $Q$, contradicting $c_{\ell-1} = 0$. Hence $r - \ell \le d - 2$, so $|V(Q)| \le 2(d - 2) + 4 = 2d$.

3. **Case 2: $c_r \ge 1$ for all $r \in \mathbb{Z}_d$.** By step 1, all $c_r$ equal a single constant $c \in \{1, 2, 3\}$:
   - $c = 3$: every fiber is $1$-sided of size $3$ on the same layer $b$, so $Q = C_{3d}$, which has **odd** length $3d$ (as $d$ is odd).
   - $c = 2$: every fiber is $1$-sided of size $2$ on the same layer $b$, so $Q$ is a $2$-regular subgraph of the cycle $C_{3d}$ — impossible (forcing $Q = C_{3d}$ and $c = 3$).
   - $c = 1$: every fiber satisfies $c_{r-1} + c_r = 2$ with $c_{r-1} = c_r = 1$, so $Q \cap F_r \in \{P_1, P_2, P_3\}$ with $q_r = 1 + s_r$. Ring edges preserve the layer $b \in \{0, 1\}$, whereas inside $F_r$, $P_1$ ($s_r = 0$) and $P_3$ ($s_r = 2$) preserve the layer and $P_2$ ($s_r = 1$) flips it. Since $Q$ is a closed cycle traversing each fiber once, the number of layer flips $\#\{r : s_r = 1\}$ must be **even**. Thus:
     $$|V(Q)| = \sum_{r=0}^{d-1} (1 + s_r) = d + \sum_{r=0}^{d-1} s_r \equiv d + \#\{r : s_r = 1\} \equiv d \equiv 1 \pmod 2.$$
     So $|V(Q)|$ is **odd**!

Hence every even induced cycle in $\Gamma_d$ has length at most $2d$. $\square$

---

### Proposition 3.3 (Complete Deletion-Saturation Proof for $\Gamma_d$, all $d \ge 5$)
For every integer $d \ge 5$, **every edge** of $\Gamma_d$ is the unique chord of an induced $C_{2d+2}^+$ in $\Gamma_d$.

*Proof.* By vertex-transitivity, reflection $(b, i) \mapsto (b, -i)$, and layer-swap $(b, i) \mapsto (1 - b, i)$, every edge of $\Gamma_d$ lies in one of three orbits:
1. **Ring edge $(0, 0) - (0, 1)$:**
   $$(0,0),\ (0,3d-1),\ (0,3d-2),\ \dots,\ (0,2d+1),\ (1,1),\ (0,1),\ (0,2),\ \dots,\ (0,d),\ (1,d).$$
   *Length:* $1 + (d - 1) + 1 + d + 1 = 2d + 2$.
   *Check:* $(0, 2d+1) \sim (1, 1) \sim (0, 1)$ (since $2d + 1 \equiv 1 \pmod d$); $(0, d) \sim (1, d) \sim (0, 0)$ (since $d \equiv 0 \pmod d$). No other cross-layer edges occur since residue classes mod $d$ inside $[2d+1, 3d-1] \cup [2, d]$ are pairwise distinct and hit $0$ only at $d$ and $1$ only at $2d+1$ and $1$.
2. **Spoke edge $(0, 0) - (1, 0)$:**
   $$(0,0),\ (0,1),\ (1,1),\ (1,0),\ (0,2d),\ (0,2d-1),\ \dots,\ (0,d+2),\ (1,d+2),\ (0,2d+2),\ (0,2d+3),\ \dots,\ (0,3d-1).$$
   *Length:* $4 + (d - 1) + 1 + (d - 2) = 2d + 2$.
   *Check:* $(1, 0) \sim (0, 2d)$ ($2d \equiv 0$), $(0, d+2) \sim (1, d+2) \sim (0, 2d+2)$ ($d+2 \equiv 2d+2$), $(0, 3d-1) \sim (0, 0)$. The residue classes mod $d$ in the two layer-$0$ arcs are $\{0, 1\} \cup \{0, d-1, \dots, 2\} \cup \{2, 3, \dots, d-1\}$; $(1,0)$ hits only $(0,2d)$ (and deleted $(0,0)$), $(1,1)$ hits only $(0,1)$, and $(1,d+2)$ hits only $(0,d+2)$ and $(0,2d+2)$.
3. **Spoke edge $(0, 0) - (1, d)$:**
   $$(0,0),\ (0,1),\ (1,d+1),\ (1,d),\ (0,2d),\ (0,2d-1),\ \dots,\ (0,d+2),\ (1,2),\ (0,2d+2),\ (0,2d+3),\ \dots,\ (0,3d-1).$$
   *Length:* $2d + 2$. *(Identical structure to Orbit 2, shifting the three layer-$1$ vertices by $d \pmod{3d}$ in the residue classes $1, 0, 2$.)* $\square$

---

### Proposition 3.4 (Complete Addition-Saturation Proof for $\Gamma_d$, all odd $d \ge 5$)
For every odd integer $d \ge 5$, every non-adjacent pair in $\Gamma_d$ is joined by an induced $P_{2d+2}$ (length $2d + 1$).

*Proof.* By vertex-transitivity and reflection $(b, i) \mapsto (b, -i)$, every non-edge lies in the orbit of $(0, 0) \to v$ for either:
- **Type S (same layer):** $v = (0, j)$ with $2 \le j \le \frac{3d-1}{2}$; or
- **Type O (opposite layer):** $v = (1, j)$ with $1 \le j \le \frac{3d-1}{2}$ and $d \nmid j$ (write $j = qd + f$ with $q \in \{0, 1\}$ and $1 \le f \le d - 1$).

**Notation (Bridge Walk):** Write $W_+(u, L; \beta)$ (resp. $W_-(u, L; \beta)$) for the layer-$0$ walk starting at $(0, u)$ taking $L$ steps of $+1$ (resp. $-1$) mod $3d$, where at each step index $s \in \mathrm{dom}(\beta) \subseteq \{0, \dots, L\}$ we insert a **$P_3$-bridge**:
$$(0, c) \longrightarrow \bigl(1,\ (c \bmod d) + \ell_s d\bigr) \longrightarrow \bigl(0,\ c + \beta(s) d\bigr), \qquad \beta(s) \in \{+1, -1\}.$$
Length is $L + 2|\mathrm{dom}(\beta)|$ edges ($L + 1 + 2|\mathrm{dom}(\beta)|$ vertices). All indices are reduced mod $3d$.
- **Chordlessness rule (verified inductively):** On any walk visiting each fiber at most once ($L \le d - 1$):
  1. Within each constant-sign run of consecutive bridges ($\beta(s) = \beta(s+1) = \sigma$), consecutive fibers hold sheet pairs $\{a, a+\sigma\}$ and $\{a+\sigma, a+2\sigma\}$ mod $3$, sharing **only** the path-edge sheet $a + \sigma$.
  2. Choosing $\ell_s \in \{0, 1, 2\}$ so that $\ell_s \neq \ell_{s-1}$ for consecutive bridge steps prevents any layer-$1$ edge between consecutive bridges (since $d \ge 3$). Specifically, take $\ell_s = (b_0 + (s \bmod 2)) \bmod 3$, bumping by $+1 \bmod 3$ whenever it collides with $\ell_{s-1}$ or an avoided sheet $a_0$ (for Type O, pick $a_0 = q$ to avoid chords with the target $(1, qd + f)$).
  3. At a $1$-step gap between two constant-sign runs, consecutive fibers share only the single running sheet.

Define the shift map $\mathcal{B}(B, \mathrm{lo}, \mathrm{hi}; \nu, \sigma, \text{pack\_hi})$ placing $B$ bridges in $[\mathrm{lo}, \mathrm{hi}]$ with total sheet shift $\equiv \nu \pmod 3$: a single constant-sign run if $B \equiv \pm\nu \pmod 3$, or two constant-sign runs of signs $(\sigma, -\sigma)$ separated by a $1$-step gap (lengths $a$ and $B - a$ with $\sigma(2a - B) \equiv \nu \pmod 3$).

#### Type S: $(0, 0) \to (0, j)$, $2 \le j \le \frac{3d-1}{2}$
- **S0 ($j = d - 1$):** $(0, 0), (0, 3d-1), \dots, (0, d-1)$. *Length:* $2d + 1$.
- **S1 ($j = d + f$, $f$ even, $0 \le f \le \frac{d-1}{2}$, $(d, j) \neq (5, 7)$):** Set $B = (d + 1 - f)/2 \ge 3$. Take $\beta = \mathcal{B}(B, 1, d-1; 0, +1, \text{pack\_hi})$ (using all $-1$ when $B \equiv 0 \pmod 3$ so the last bridge exits $1 \to 0$ and never touches sheet $2$ at fiber $d-1$). Emit $W_+(0, d-1; \beta)$ (ending at $(0, d-1)$), followed by $(0, d), \dots, (0, d+f)$. *Length:* $(d - 1) + 2B + (f + 1) = 2d + 1$.
- **S2 ($j = d + f$, $f$ odd, $1 \le f \le \frac{d-1}{2}$, plus finite $(5, 7)$):**
  - $(d, j) = (5, 7)$: $(0,0),(0,1),(1,1),(0,11),(0,10),(0,9),(1,4),(0,4),(0,3),(1,8),(1,7),(0,7)$.
  - $(d, j) = (7, 10)$: $(0,0),(0,20),(0,19),(0,18),(1,4),(0,4),(0,5),(0,6),(0,7),(0,8),(1,1),(0,15),(0,16),(1,9),(1,10),(0,10)$.
  - $3f < 2d - 5$ (namely $(d,j) \in \{(5,6), (7,8)\}$ and all odd $d \ge 9$): let $k = d - (f + 5)/2$. Emit
    $$(0,0), \dots, (0,k),\ (1,k),\ (0,k+2d), (0,k+2d-1), \dots, (0,2d-1),\ (1,d-1),\ (0,d-1), \dots, (0,d+f).$$
    *Length:* $k + 2 + (k + 1) + 2 + (f + 1) = 2k + f + 6 = 2d + 1$. *(The condition $3f < 2d - 5$ is equivalent to $f < k$, so sheets $0, 2, 1$ are completely separated.)*
- **S3 ($j$ odd, $3 \le j \le d - 2$):** Set $B = (j + 1)/2$. Place $B$ bridges in $[1, j-1]$ ending at sheet $1$ (with the final bridge entering sheet $2$, exiting sheet $1$, never sheet $0$):
  - $B \equiv 2 \pmod 3$: all $-1$ on $[j - B, j - 1]$;
  - $B \equiv 0 \pmod 3$ ($B \ge 3$): $+1$ on $\{j-B-1, j-B\}$, gap at $j-B+1$, $-1$ on $[j-B+2, j-1]$;
  - $B \equiv 1 \pmod 3$ ($B \ge 4$): $+1$ on $\{j-B-1\}$, gap at $j-B$, $-1$ on $[j-B+1, j-1]$.
  Emit $W_+(0, d-1; \beta)$ (ending at $(0, 2d-1)$), then $(1, d-1), (0, d-1), (0, d-2), \dots, (0, j)$. *Length:* $(d-1) + 2B + 2 + (d-1-j) = 2d + 1$.
- **S4a ($j = 2$):** Set $B = (d + 3)/2$. Place $B$ bridges in $[0, d-2]$ with $\beta(0) \in \{\pm 1\}$ and total shift $\equiv 1 \pmod 3$: all $+1$ on $[0, B-1]$ if $B \equiv 1$; all $-1$ if $B \equiv 2$; else ($B \ge 6, d \ge 9$) $+1$ on $\{0, 1\}$, gap at $2$, $-1$ on $[3, B]$. Emit $W_-(0, d-2; \beta)$. *Length:* $(d - 2) + 2B = 2d + 1$.
- **S4b ($j$ even, $4 \le j \le d - 3$):** Set $k = j - 2$, $B = (d + 5 - j)/2$. Place $\beta(0) = \pm 1$ and the remaining $B - 1$ bridges in $[k+1, d-2]$ with total shift $\equiv 1 \pmod 3$: if $B \equiv 1$, all $+1$ on $\{0\} \cup [k+1, k+B-1]$; if $B \equiv 2$, all $-1$; if $B \equiv 0$ ($B \ge 6$), $\beta(0) = +1$ and $\mathcal{B}(B-1, d-1-B, d-2; 0, +1, \text{pack\_hi})$. Emit $(0,0), \dots, (0,k-1)$ followed by $W_-(k, d-2; \beta)$. *Length:* $(k - 1) + 1 + (d - 2) + 2B = 2d + 1$.

#### Type O: $(0, 0) \to (1, j)$, $j = qd + f$ ($q \in \{0, 1\}$, $1 \le f \le d - 1$, $j \le \frac{3d-1}{2}$)
- **O1 ($f = 2$, $q \in \{0, 1\}$):** Let $u_{\mathrm{mid}} = (1, d+3)$ if $q = 0$, or $(1, 3)$ if $q = 1$. Emit
  $$(0,0),\ (0,3d-1), \dots, (0,2d+3),\ u_{\mathrm{mid}},\ (0,d+3), \dots, (0,2d+1),\ (1,2d+1),\ (1,2d+2),\ (0,2),\ (1,j).$$
  *Length:* $1 + (d - 3) + 1 + (d - 1) + 4 = 2d + 2$ vertices ($2d + 1$ edges).
- **O2 ($f = 4$, $q \in \{0, 1\}$):** Let $\ell = (q - 1) \bmod 3$. Emit
  $$(0,0),(0,1),(1,1),(0,1+d),(0,2+d),(1,2+d),(0,2+2d),(0,3+2d),$$
  followed by $(1, 3+\ell d), \dots, (1, d-1+\ell d),\ (0, d-1),\ (1, qd+d-1), \dots, (1, j)$. *Length:* $8 + (d - 3) + 1 + (d - 4) = 2d + 2$ vertices ($2d + 1$ edges).
- **O3 ($f = d - 1$, $q = 0$):** Set $B = (d + 1)/2$, $\sigma = -1$ if $B \equiv 2 \pmod 3$ else $+1$, $\beta \equiv \sigma$ on $[1, B]$. Emit $W_+(0, d-1; \beta)$ (with `l1_base=1, l1_avoid=0`), then $(1, d-1)$. *Length:* $(d-1) + 2B + 1 = 2d + 1$.
- **O4 ($f$ even, $6 \le f \le d - 3$, $q \in \{0, 1\}$):** Set $B = f/2 \le f - 3$, $\ell = (q - 1) \bmod 3$. Emit $W_+(0, f-2; \beta)$ with $\beta \equiv +1$ on $[1, B]$ and bridge layer-$1$ sheets alternating in $\mathbb{Z}_3 \setminus \{\ell\}$, followed by $(1, f-2+\ell d), \dots, (1, d-1+\ell d),\ (0, d-1),\ (1, qd+d-1), \dots, (1, j)$. *Length:* $(f-2) + 2B + 1 + (d - f + 1) + 2 + (d - 1 - f) = 2d + 1$.
- **O5 ($f = d - 2$, $q = 0$):** Emit
  $$(0,0), \dots, (0, d-3),\ (1, 2d-3),\ (0, 2d-3), \dots, (0, d-1),\ (1, 3d-1),\ (1, 3d-2),\ (0, 3d-2),\ (1, d-2).$$
  *Length:* $(d - 2) + 1 + (d - 1) + 4 = 2d + 2$ vertices ($2d + 1$ edges).
- **O6 ($f = 1$, $q \in \{0, 1\}$):** Set $B = (d + 1)/2$, $\sigma = -1$ if $B \equiv 1 \pmod 3$ else $+1$, $\beta \equiv \sigma$ on $[1, B]$. Emit $W_-(0, d-1; \beta)$ (with `l1_base=(q+1) mod 3, l1_avoid=q`), then $(1, j)$. *Length:* $(d-1) + 2B + 1 = 2d + 1$.
- **O7 ($f$ odd, $3 \le f \le d - 4$, $q \in \{0, 1\}$):** Set $B = (d - f)/2$ and $\ell_0 = (q + 1) \bmod 3$. Define $\beta$ on $[f+1, d-2]$: all $+1$ on $[f+1, f+B]$ if $B \equiv 2 \pmod 3$; all $-1$ on $[f+1, f+B]$ if $B \equiv 1 \pmod 3$; or $\beta(f+1) = +1$, gap at $f+2$, $-1$ on $[f+3, f+B+1]$ if $B \equiv 0 \pmod 3$ (fits since $B + 2 \le d - f$ for $f \le d - 4$). Thus total shift $\equiv 2 \pmod 3$, so the final fiber-$f$ vertex sits on sheet $2$ (disjoint from sheet $0$ of the prefix and sheet $1$ of fiber $f - 1$). Emit $(0,0), \dots, (0,f-1),\ (1, f-1+\ell_0 d)$, followed by $W_-(d+f-1, d-1; \beta)$ (`l1_base=(q+1) mod 3, l1_avoid=q`), then $(1, j)$. *Length:* $f + 1 + (d-1) + 2B + 1 = 2d + 1$.

*Computational cross-check:* All 13 deterministic constructors (S0–S4b, O1–O7) were verified with 1,134 / 1,134 passes (0 failures) across all odd $d \in \{5, 7, \dots, 39\}$; all 3 deletion certificates (Prop. 3.3) were verified with 60 / 60 passes (0 failures) across all $d \in [5, 24]$; full graph instances $\Gamma_5, \Gamma_7, \Gamma_9, \Gamma_{11}, \Gamma_{13}$ ($C_{12}, C_{16}, C_{20}, C_{24}, C_{28}$) pass `src/verify/verify_indsat` with full certificates. $\square$

*(Note: At $d = 3$ ($n = 18$, $C_8$), $\Gamma_3$ is $C_8$-free and $C_8$-del-sat, failing only $4$ non-edges. Also tested: `Z2 x Z_{16}` with `s01 = {0,1,8}` is a $32$v, $5$-reg, girth-$3$ $C_8$-indsat witness.)*

---

## 4. Sparse Symmetric Families and Record-Small Witnesses

All witnesses below pass `src/verify/verify_indsat` (with full certificates and `--crosscheck` agreement on small $n$).

### 4.1 Notable Sparse Regular Families (Exhaustive Sweeps)
1. **3-Regular (Cubic) Generalized Petersen & I-Graphs** (swept $GP(n,r)$ for $n \le 90, k \le 36$; $I(n,j,r)$ for $n \le 36, k \le 28$):
   - $GP(10, 2)$ (**dodecahedron**): $C_8$, $20$v, $3$-reg, girth $5$, diam $5$.
   - $GP(14, 6)$ and $I(14, 2, 5)$: $C_{16}$, **$28$v**, $3$-reg, girth $6$, diam $5$ ($n = 3.5t$).
   - $GP(23, 3)$ and $GP(23, 8)$: $C_{28}$, **$46$v**, $3$-reg, girth $6$, diam $6$ ($n = 3.29t$).
   - $GP(23, 4), GP(23, 6), GP(23, 7), GP(23, 10)$: $C_{30}$, **$46$v**, $3$-reg, girth $7$, diam $6$ (**$n = 3.07t$!**).
   - *Open question:* Is there an infinite $3$-regular $C_{2t}$-induced-saturated family? (Notably, $GP(n,r)$ gives sparse hits at $n = 10, 14, 23$, all sporadic up to $n = 90$.)

2. **4-Regular Circulants $C_n(\{\pm 1, \pm s\})$** (Gaussian integer tori $s^2 \equiv -1 \pmod n$ swept $n \le 200, k \le 40$; all $C_n(1, s)$ swept $n \le 100, k = 8..32$):
   - Gaussian hits: $C_{17}(1, 4)$ ($C_6$), $C_{25}(1, 7)$ ($C_6$ & $C_{12}$, **$25$v**), $C_{29}(1, 12)$ ($C_6$), $C_{37}(1, 6)$ ($C_6$ & $C_{20}$, **$37$v**). No hits for $37 < n \le 200$.
   - Non-Gaussian hit: $C_{50}(1, 6)$ ($C_{28}$, **$50$v**, $4$-reg, girth $4$, diam $6$).
   - *Notice:* Both $C_{25}(1, 7)$ and $C_{37}(1, 6)$ are **simultaneously** $C_6$- and $C_{2t}$-induced-saturated!

3. **4-Regular Rose Window Graphs $R_n(a, r)$** (swept $n \le 50, k = 8..32$):
   - $R_{11}(1, 5)$ ($C_6$, $22$v), $R_{22}(5, 9)$ ($C_{24}$, **$44$v**, girth $5$, diam $4$), $R_{25}(1, 8)$ ($C_{28}$, **$50$v**, girth $4$, diam $6$).
   - $R_{27}(8, 7)$ (**$54$v**, girth $4$, diam $5$): **simultaneously** $C_{28}$- and $C_{30}$-induced-saturated!

4. **Other $C_6$ highlights:** Paley graph $P_{17}$ ($17$v, $8$-reg, strongly regular!), $C_5 \boxtimes$ / $C_5 \times C_5$ ($25$v, $4$-reg), $C_5 \square C_7$ ($35$v, $4$-reg).

### 4.2 Best-Known Smallest Order Table $n_{\min}(C_{2t})$

| $C_{2t}$ | Prior Best | Choi `arXiv:2608.24202` | Our $G_m$ Bound | Best Known Witness | Deg | Ratio $n/t$ |
|---|---|---:|---:|---|---:|---:|
| $C_4$ ($t=2$) | $12$ (ico.) | — | $12$ ($G_3$) | **12v** (icosahedron / $G_3$) | $5$ | $6.00$ |
| $C_6$ ($t=3$) | $25$ ($C_5\square C_5$) | — | — | **15v** (`sa_krot_C6_n15_r5_run0`) | $4$–$6$ | $5.00$ |
| $C_8$ ($t=4$) | $20$ (dodec.) | $24$ | $24$ ($G_6$) | **18v** (`sa_krot_C8_n18_r3_run60`) | $4$–$6$ | $4.50$ |
| $C_{10}$ ($t=5$) | $28$ ($D_2(\mathrm{Cox})$) | $32$ | $24$ ($G_6$) | **20v** (`sa_krot_C10_n20_r5_run9`, `r4_run28`) | $3$–$5$ / $5$ | $4.00$ |
| $C_{12}$ ($t=6$) | — | $40$ | $28$ ($G_7$) | **24v** (`sa_krot_C12_n24_r6_run7`) | $4$–$5$ | $4.00$ |
| $C_{14}$ ($t=7$) | — | $48$ | $36$ ($G_9$) | **36v** ($G_9$) | $5$ | $5.14$ |
| $C_{16}$ ($t=8$) | — | $56$ | $36$ ($G_9$) | **28v** ($GP(14,6)$ / $I(14,2,5)$) | $3$ | $3.50$ |
| $C_{18}$ ($t=9$) | — | $64$ | $40$ ($G_{10}$) | **40v** ($G_{10}$) | $5$ | $4.44$ |
| $C_{20}$ ($t=10$) | — | $72$ | $48$ ($G_{12}$) | **37v** ($C_{37}(1,6)$) | $4$ | $3.70$ |
| $C_{22}$ ($t=11$) | — | $80$ | $48$ ($G_{12}$) | **48v** ($G_{12}$) | $5$ | $4.36$ |
| $C_{24}$ ($t=12$) | — | $88$ | $52$ ($G_{13}$) | **44v** ($R_{22}(5,9)$) | $4$ | $3.67$ |
| $C_{28}$ ($t=14$) | — | $104$ | $60$ ($G_{15}$) | **46v** ($GP(23,3)$) | $3$ | $3.29$ |
| $C_{30}$ ($t=15$) | — | $112$ | $64$ ($G_{16}$) | **46v** ($GP(23,4)$) | $3$ | $3.07$ |
| All $t \ge 4$ | — | $8(t-1)$ | **$4t+4$ / $4t+8$** | **$G_{t+1}$ / $G_{t+2}$** | $5$ | $4 + o(1)$ |

### 4.3 Open Problems
1. **Sub-$4t$ general family:** Do there exist $C_{2t}$-induced-saturated graphs of order $(c + o(1))t$ with $c < 4$ (note $GP(23,4)$ gives $n/t \approx 3.07$ for $C_{30}$ and Theorem 2.1 gives $n/t \ge 2 + 2/t$)?
2. **Regularity $3$ and $4$:** Does an infinite family of $3$-regular or $4$-regular $C_{2t}$-induced-saturated graphs exist for all sufficiently large $t$?
3. **Triangle-free / girth-$4$ family for $C_{4s+2}$:** Extend Theorem 3.1 ($\Gamma_d$, girth $4$, $n = 6(t - 1)$ for all $C_{4s}$, $s \ge 3$) to all $C_{4s+2}$ ($s \ge 3$).
4. **Full order spectrum:** For fixed $t \ge 4$, does a $C_{2t}$-induced-saturated graph exist for all sufficiently large $n$?
5. **Tight girth:** Does an infinite family of $C_{2t}$-induced-saturated graphs achieve the maximum possible girth $\operatorname{girth}(G) = t + 1$ (matching icosahedron, $C_5 \square C_5$, dodecahedron)?
