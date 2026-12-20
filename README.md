# even-cycle-indsat

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437991.svg)](https://doi.org/10.5281/zenodo.25437991)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437091.svg)](https://doi.org/10.5281/zenodo.25437091)

Companion code, verified graph data, Lean 4 formalization, and LaTeX manuscript for [*Sharpening Bounds, Order Spectra, and Sparse Families for Even-Cycle Induced Saturation*](https://doi.org/10.5281/zenodo.25437991) (preprint DOI: [`10.5281/zenodo.25437991`](https://doi.org/10.5281/zenodo.25437991), software archive DOI: [`10.5281/zenodo.25437091`](https://doi.org/10.5281/zenodo.25437091), PDF in [`paper/main.pdf`](paper/main.pdf)) by Alistaire Lao, building on Ilkyoo Choi (`arXiv:2608.24202`) and Fan–Hajebi–Hajebi–Spirkl (`arXiv:2505.24100`).

A finite simple graph *G* is *H*-induced-saturated if *G* contains no induced copy of *H*, while adding any non-edge or deleting any edge creates at least one induced copy of *H*.

## Main Results

| Result | Family / Graph | Target | Order | Degree / Girth | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Characterization of *G*<sub>*m*</sub> | Generalized Choi block-ring *G*<sub>*m*</sub> | *C*<sub>2*t*</sub>, *t* ≥ 4 | 4*m* (4*t* + 4 or 4*t* + 8 min.) | 5-regular, girth 3 | Proved; formalized in Lean 4 |
| Girth-4 infinite family | Γ<sub>*d*</sub> = Cay(ℤ<sub>2</sub> × ℤ<sub>3*d*</sub>, *S*) ≅ Cay(*D*<sub>3*d*</sub>, *S*′) | *C*<sub>2*d*+2</sub>, odd *d* ≥ 5 | 6*d* = 6(*t* − 1) | 5-regular, girth 4 | Proved; *d* ≤ 13 certified |
| Elementary lower bound | General *C*<sub>2*t*</sub>-induced-saturated graph | *C*<sub>2*t*</sub>, *t* ≥ 3 | *n* ≥ 2*t* + 2 | — | Proved |
| *C*<sub>10</sub> identification | *G*<sub>FHHSP</sub> (`arXiv:2505.24100`) | *C*<sub>10</sub> | 28 | 6-regular, girth 3 | Identified as *D*<sub>2</sub>(Coxeter) |
| Small-order witnesses | Symmetric / simulated-annealing graphs | *C*<sub>6</sub>–*C*<sub>30</sub> | see `paper/main.pdf` | 3-, 4-, 5-regular | Certified in `data/candidates/` |

Exact characterization of *G*<sub>*m*</sub> (`IndSat.Gm.gm_induced_saturated_iff` in `lean/MainTheorem.lean`): for all *t* ≥ 4 and *m* ≥ 3,

```math
G_m \text{ is } C_{2t}\text{-induced-saturated} \iff t + 1 \le m \le 4t - 1 \;\land\; \neg\bigl(m \le 2t \;\land\; m \equiv 2t \pmod 3\bigr).
```

This sharpens Choi's 8(*t* − 1) upper bound to 4*t* + 4 for *t* ≢ 1 (mod 3) and 4*t* + 8 for *t* ≡ 1 (mod 3), and yields a linear spectrum of 5-regular orders in [4*t* + 4, 16*t* − 4].

Notable verified small witnesses in `data/candidates/` include *C*<sub>6</sub> on 15 vertices, *C*<sub>8</sub> on 18 vertices, *C*<sub>10</sub> on 20 vertices (both 40 edges and a 5-regular graph on 50 edges), *C*<sub>12</sub> on 24 vertices, cubic *C*<sub>16</sub> on 28 vertices (GP(14, 6)), 4-regular *C*<sub>20</sub> on 37 vertices (*C*<sub>37</sub>(1, 6)), 4-regular *C*<sub>24</sub> on 44 vertices (*R*<sub>22</sub>(5, 9)), and cubic *C*<sub>28</sub>, *C*<sub>30</sub> on 46 vertices (GP(23, 3), GP(23, 4)).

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
