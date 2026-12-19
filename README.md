# even-cycle-indsat

Computational and theoretical research on **induced saturation of even cycles** $C_{2t}$, building on **Fan–Hajebi–Hajebi–Spirkl (`arXiv:2505.24100`)**, **2026 Barbados Graph Theory Workshop Problem 9**, and **Ilkyoo Choi's existence proof (`arXiv:2608.24202`)**.

## Problem Context & Pivoted Scope

A finite simple undirected graph $G = (V, E)$ is **$H$-induced-saturated** if:

1. (**$H$-free**) $G$ contains no induced copy of $H$;
2. (**Addition-saturated**) for every non-edge $e \notin E(G)$, $G + e$ contains at least one induced copy of $H$;
3. (**Deletion-saturated**) for every edge $e \in E(G)$, $G - e$ contains at least one induced copy of $H$.

Existence of $C_{2t}$-induced-saturated graphs for all $t \ge 4$ was resolved by Ilkyoo Choi (`arXiv:2608.24202`, August 2026) via the 5-regular block-ring graphs $G_q$ ($q \ge 3$, $n = 8q = 8(t-1)$ vertices) for $C_{2q+2}$.

This project pivots to sharpening and extending that result (manuscript by **Alistaire Lao**):

- **Order sharpening & exact spectrum of $G_m$**: generalizing Choi's ring length $2q$ to arbitrary $m$, roughly halving the vertex count from $8(t-1)$ down to $4t + O(1)$ and characterizing the full order spectrum of $G_m$.
- **Sparse 3-/4-/5-regular families**: investigating lower-regularity and smaller-order families (e.g. $n = 6(t-1)$ 5-regular Cayley graphs on $\mathbb{Z}_2 \times \mathbb{Z}_{3d}$ and $D_{3d}$, 4-regular Gaussian-integer circulants and Rose Window graphs, 3-regular generalized Petersen / I-graphs).
- **Structural identification**: identifying the 28-vertex, 6-regular $C_{10}$-induced-saturated graph from `arXiv:2505.24100` as the distance-2 graph of the Coxeter graph, $D_2(\text{Coxeter})$.
- **Formalization & paper**: self-contained **Lean 4** formalization of the main $G_m$ theorem (`lean/`) and full **LaTeX** paper (`paper/`).

## Repository Layout

```text
even-cycle-indsat/
├── docs/
│   ├── literature.md        # Literature survey, arXiv:2505.24100, arXiv:2608.24202, BibTeX
│   └── theory/              # Structural lemmas, G_m characterization, sparse family proofs
├── src/
│   ├── verify/              # Standalone C++20 exact verifier & certificate checker
│   └── search/              # C++20 symmetry sweepers and local/SA search engines
├── data/
│   ├── known/               # Verified known C_{2t}-induced-saturated graphs (8/8 PASS)
│   └── candidates/          # Newly discovered candidates & near-witnesses
├── logs/
│   └── research_log.md      # Chronological research & environment log
├── lean/                    # Lean 4 formalization of the main G_m theorem (planned)
└── paper/                   # LaTeX manuscript by Alistaire Lao (planned)
```

## Quick Verification

The verifier in `src/verify/verify_indsat.cpp` is standalone C++20 (supports edge lists, graph6, adjacency matrices, brute-force cross-checks, invariants, and witness certificates up to $n = 512$):

```bash
src/verify/build.sh
src/verify/verify_indsat --k 12 --invariants data/known/choi_g5_c12_40v.txt
```

## Local Build Note (NixOS / FHS Environment)

The host environment has GCC 16.2.0 (`g++`) with OpenMP and pthreads on an AMD Ryzen 5 5600 (6 cores / 12 threads, 31 GiB RAM). Inside the Antigravity FHS wrapper, unset the injected `/usr/lib` linker variables so binaries link cleanly against GCC 16.2.0's matching `glibc-2.44` rather than the wrapper's `glibc-2.42`:

```bash
env -u NIX_LDFLAGS -u NIX_CFLAGS_LINK -u NIX_CFLAGS_COMPILE \
  g++ -O3 -march=native -std=c++20 -fopenmp -pthread <source.cpp> -o <output>
```

Optional tools available via `nixpkgs` (not installed in default `PATH`): `cadical` (874 KiB dl), `elan` (1.8 MiB dl), `texliveBasic` (81.7 MiB dl), `texliveSmall` (127.8 MiB dl), `lean4` 4.35.0 (521.4 MiB dl).
