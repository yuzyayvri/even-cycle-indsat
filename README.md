# even-cycle-indsat

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437991.svg)](https://doi.org/10.5281/zenodo.25437991)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437091.svg)](https://doi.org/10.5281/zenodo.25437091)

Companion code, verified graph data, Lean 4 formalization, and LaTeX manuscript for [*Sharpening Bounds, Order Spectra, and Sparse Families for Even-Cycle Induced Saturation*](https://doi.org/10.5281/zenodo.25437991) (preprint DOI: [`10.5281/zenodo.25437991`](https://doi.org/10.5281/zenodo.25437991), software archive DOI: [`10.5281/zenodo.25437091`](https://doi.org/10.5281/zenodo.25437091), PDF in [`paper/main.pdf`](paper/main.pdf)) by Alistaire Lao, building on Ilkyoo Choi (`arXiv:2608.24202`) and Fan–Hajebi–Hajebi–Spirkl (`arXiv:2505.24100`).

A finite simple graph $G$ is $H$-induced-saturated if $G$ contains no induced copy of $H$, while adding any non-edge or deleting any edge creates at least one induced copy of $H$.

## Main Results

| Result | Family / Graph | Target | Order | Degree / Girth | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Characterization of $G_m$ | Generalized Choi block-ring $G_m$ | $C_{2t}$, $t \ge 4$ | $4m$ ($4t+4$ or $4t+8$ min.) | $5$-regular, girth $3$ | Proved; formalized in Lean 4 |
| Girth-$4$ infinite family | $`\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S) \cong \mathrm{Cay}(D_{3d}, S')`$ | $C_{2d+2}$, odd $d \ge 5$ | $6d = 6(t-1)$ | $5$-regular, girth $4$ | Proved; $d \le 13$ certified |
| Elementary lower bound | General $C_{2t}$-induced-saturated graph | $C_{2t}$, $t \ge 3$ | $n \ge 2t + 2$ | — | Proved |
| $C_{10}$ identification | $G_{\mathrm{FHHSP}}$ (`arXiv:2505.24100`) | $C_{10}$ | $28$ | $6$-regular, girth $3$ | Identified as $D_2(\mathrm{Coxeter})$ |
| Small-order witnesses | Symmetric / simulated-annealing graphs | $C_6$–$C_{30}$ | see `paper/main.pdf` | $3$-, $4$-, $5$-regular | Certified in `data/candidates/` |

Exact characterization of $G_m$ (`IndSat.Gm.gm_induced_saturated_iff` in `lean/MainTheorem.lean`): for all $t \ge 4$ and $m \ge 3$,

```math
G_m \text{ is } C_{2t}\text{-induced-saturated} \iff t + 1 \le m \le 4t - 1 \;\land\; \neg\bigl(m \le 2t \;\land\; m \equiv 2t \pmod 3\bigr).
```

This sharpens Choi's $8(t-1)$ upper bound to $4t + 4$ for $t \not\equiv 1 \pmod 3$ and $4t + 8$ for $t \equiv 1 \pmod 3$, and yields a linear spectrum of $5$-regular orders in $[4t+4, 16t-4]$.

Notable verified small witnesses in `data/candidates/` include $C_6$ on $15$ vertices, $C_8$ on $18$ vertices, $C_{10}$ on $20$ vertices (both $40$ edges and a $5$-regular graph on $50$ edges), $C_{12}$ on $24$ vertices, cubic $C_{16}$ on $28$ vertices ($\mathrm{GP}(14,6)$), $4$-regular $C_{20}$ on $37$ vertices ($C_{37}(1,6)$), $4$-regular $C_{24}$ on $44$ vertices ($R_{22}(5,9)$), and cubic $C_{28}, C_{30}$ on $46$ vertices ($\mathrm{GP}(23,3)$, $\mathrm{GP}(23,4)$).

## Repository Layout

```text
even-cycle-indsat/
├── data/
│   ├── known/          # 8 reference graphs (icosahedron, C5□C5, dodecahedron, FHHSP C10, Choi G3–G6)
│   └── candidates/     # 66 curated verified witness graphs, 3 CSV tables, and Gamma_d add witnesses
├── docs/
│   ├── literature.md   # Literature notes and verified BibTeX entries
│   └── theory/         # Proofs and structural notes
├── lean/               # Self-contained Lean 4.35.0 formalization (no Mathlib, 10 modules, 8,387 lines)
├── paper/              # LaTeX source (main.tex, refs.bib) and compiled PDF (main.pdf)
├── src/
│   ├── verify/         # Standalone C++20 verifier and witness certificate checker
│   └── search/         # C++20 symmetry sweepers and simulated-annealing search tools
├── Makefile
└── .github/workflows/ci.yml
```

## Setup and Reproduction

### C++20 verifier and data checks

Requires a C++20 compiler (`g++`) and `make`:

```bash
make verify        # build src/verify/verify_indsat
make selftest      # run unit tests and brute-force cross-checks
make verify-data   # verify all 8 graphs in data/known/ and 66 graphs in data/candidates/
make search        # build the search tools in src/search/
```

To verify a single graph file with invariants and certificate generation:

```bash
./src/verify/verify_indsat --k 12 --invariants --cert /tmp/g.cert data/known/choi_g5_c12_40v.txt
./src/verify/verify_indsat --k 12 --check-cert /tmp/g.cert data/known/choi_g5_c12_40v.txt
```

### Lean 4 formalization

The proof in `lean/` has no external dependencies (no Mathlib) and targets `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`). With `elan`/`lake` installed:

```bash
cd lean && lake build
```

Main theorems in `namespace IndSat.Gm` (`lean/MainTheorem.lean`):

- `gm_induced_saturated_iff`
- `choi_gm_corollary`
- `exists_indsat_even_cycle_le`

All three depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, `axiom`, or `native_decide`.

### Manuscript

With `pdflatex` and `bibtex` installed:

```bash
make paper
```

This compiles `paper/main.tex` and `paper/refs.bib` to `paper/main.pdf`.

## Citation

```bibtex
@misc{lao2026evencycle,
  author = {Lao, Alistaire},
  title  = {Sharpening Bounds, Order Spectra, and Sparse Families for Even-Cycle Induced Saturation},
  year   = {2026},
  doi    = {10.5281/zenodo.25437991},
  url    = {https://doi.org/10.5281/zenodo.25437991}
}
```
