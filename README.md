# even-cycle-indsat

Computational and theoretical research on **induced saturation of even cycles** $C_{2t}$, building on **Fan–Hajebi–Hajebi–Spirkl (`arXiv:2505.24100`)**, **2026 Barbados Graph Theory Workshop Problem 9**, and **Ilkyoo Choi's existence proof (`arXiv:2608.24202`)**.

## Problem Context & Pivoted Scope

A finite simple undirected graph $G = (V, E)$ is **$H$-induced-saturated** if:

1. (**$H$-free**) $G$ contains no induced copy of $H$;
2. (**Addition-saturated**) for every non-edge $e \notin E(G)$, $G + e$ contains at least one induced copy of $H$;
3. (**Deletion-saturated**) for every edge $e \in E(G)$, $G - e$ contains at least one induced copy of $H$.

Existence of $C_{2t}$-induced-saturated graphs for all $t \ge 4$ was resolved by Ilkyoo Choi (`arXiv:2608.24202`, August 2026) via the 5-regular block-ring graphs $G_q$ ($q \ge 3$, $n = 8q = 8(t-1)$ vertices) for $C_{2q+2}$.

This project pivots to sharpening and extending that result (manuscript by **Alistaire Lao**):

- **Order sharpening & exact spectrum of $G_m$**: generalizing Choi's ring length $2q$ to arbitrary $m$, proving the complete iff characterization for all $t \ge 4, m \ge 3$ ($G_m$ is $C_{2t}$-induced-saturated iff $t + 1 \le m \le 4t - 1$ and $\neg(m \le 2t \land m \equiv 2t \pmod 3)$), cutting $8(t-1)$ in half to $4t + 4$ ($t \not\equiv 1 \pmod 3$) or $4t + 8$ ($t \equiv 1 \pmod 3$).
- **Girth-4 family $\Gamma_d$ & sparse 3-/4-/5-regular witnesses**: proving that the triangle-free, 5-regular Cayley graphs $\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S) \cong \mathrm{Cay}(D_{3d}, S')$ ($n = 6d$) are $C_{2d+2}$-induced-saturated for all odd $d \ge 5$, alongside verified record-small witnesses (`C_6`: 15v, `C_8`: 18v, `C_{10}`: 20v [40e & 5-reg 50e], `C_{12}`: 24v, `C_{16}`: 28v 3-reg `GP(14,6)`, `C_{20}`: 37v 4-reg `C_{37}(1,6)`, `C_{24}`: 44v 4-reg `RW(22,5,9)`, `C_{28}`: 46v 3-reg `GP(23,3)`, `C_{30}`: 46v 3-reg `GP(23,4)`).
- **Structural identification & lower bound**: identifying the 28-vertex, 6-regular $C_{10}$-induced-saturated graph from `arXiv:2505.24100` as $D_2(\text{Coxeter})$, and proving $n_{\min}(C_{2t}) \ge 2t + 2$ for all $t \ge 3$.
- **Lean 4 formalization (`lean/`)**: **complete** zero-mathlib Lean 4 (`4.35.0`) formalization — 10/10 modules, 8,398 lines, zero `sorry`/`admit`/`axiom`/`native_decide`, depending only on `[propext, Classical.choice, Quot.sound]`.
- **LaTeX paper (`paper/main.pdf`)**: **complete** 30-page manuscript by **Alistaire Lao** (0 errors, 0 warnings, 0 undefined citations/refs, 3 TikZ figures, 12/12 BibTeX entries cited).

## Repository Layout

```text
even-cycle-indsat/
├── docs/
│   ├── literature.md        # Literature survey, arXiv:2505.24100, arXiv:2608.24202, BibTeX
│   └── theory/              # Structural lemmas, G_m & Gamma_d proofs, D_2(Coxeter)
├── src/
│   ├── verify/              # Standalone C++20 exact verifier & certificate checker
│   └── search/              # C++20 symmetry sweepers and local/SA search engines
├── data/
│   ├── known/               # Verified known C_{2t}-induced-saturated graphs (8/8 PASS)
│   └── candidates/          # Verified candidates, spectrum CSVs & record-small witnesses
├── logs/
│   └── research_log.md      # Chronological research & environment log
├── lean/                    # Complete zero-mathlib Lean 4 formalization (10/10 modules, 8,398 lines)
└── paper/                   # Complete LaTeX manuscript (main.tex, refs.bib, main.pdf — 30 pages)
```

## Quick Verification

### C++20 Verifier

The verifier in `src/verify/verify_indsat.cpp` is standalone C++20 (supports edge lists, graph6, adjacency matrices, brute-force cross-checks, invariants, and witness certificates up to $n = 512$):

```bash
src/verify/build.sh
src/verify/verify_indsat --k 12 --invariants data/known/choi_g5_c12_40v.txt
```

### Lean 4 Formalization

Builds cleanly with zero Mathlib dependencies via `nix shell nixpkgs#lean4`:

```bash
nix shell nixpkgs#lean4 -c bash lean/build.sh
```

Main theorems in `lean/MainTheorem.lean` (`namespace IndSat.Gm`):
- `gm_induced_saturated_iff`
- `choi_gm_corollary`
- `exists_indsat_even_cycle_le`

All three depend solely on `[propext, Classical.choice, Quot.sound]`.

### LaTeX Paper

```bash
nix shell nixpkgs#texliveSmall -c bash -c 'cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main'
```

## Local Build Note (NixOS / FHS Environment)

The host environment has GCC 16.2.0 (`g++`) with OpenMP and pthreads on an AMD Ryzen 5 5600 (6 cores / 12 threads, 31 GiB RAM). Inside the Antigravity FHS wrapper, unset the injected `/usr/lib` linker variables so binaries link cleanly against GCC 16.2.0's matching `glibc-2.44` rather than the wrapper's `glibc-2.42`:

```bash
env -u NIX_LDFLAGS -u NIX_CFLAGS_LINK -u NIX_CFLAGS_COMPILE \
  g++ -O3 -march=native -std=c++20 -fopenmp -pthread <source.cpp> -o <output>
```

Optional tools available via `nixpkgs` (not installed in default `PATH`): `cadical` (874 KiB dl), `elan` (1.8 MiB dl), `texliveBasic` (81.7 MiB dl), `texliveSmall` (127.8 MiB dl), `lean4` 4.35.0 (521.4 MiB dl).
