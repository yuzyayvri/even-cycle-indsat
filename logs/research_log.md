# Research Log — Even-Cycle Induced Saturation

## Mission (Pivoted)

Following the discovery of Ilkyoo Choi's `arXiv:2608.24202` (Aug 25, 2026), which resolves the existence question in **Problem 9 of the 2026 Barbados Graph Theory Workshop** / **`arXiv:2505.24100`** via 5-regular block-ring graphs $G_q$ on $8q = 8(t-1)$ vertices for $C_{2t}$ ($t \ge 4$), the project pivoted to:

1. **Order sharpening & exact spectrum of generalized Choi graphs $G_m$**: proving the complete characterization for all $(m, t)$ (halving $8(t-1)$ down to $4t + O(1)$ and mapping the full spectrum of orders).
2. **Sparse 3-/4-/5-regular families**: discovering, characterizing, and verifying lower-degree / smaller-order families (5-regular $6(t-1)$ Cayley graphs on $\mathbb{Z}_2 \times \mathbb{Z}_{3d}$ and $D_{3d}$, 4-regular Gaussian-integer circulants and Rose Window graphs, 3-regular generalized Petersen and I-graphs).
3. **Structural identification**: documenting that the 28-vertex $C_{10}$ witness from `arXiv:2505.24100` is exactly $D_2(\text{Coxeter})$.
4. **Lean 4 formalization** of the main $G_m$ theorem (`lean/`).
5. **LaTeX paper** by **Alistaire Lao** (`paper/`).

---

## 2026-12-19 — Session Initialization & Tooling Inventory

### Repository & GitHub
- Initialized git repository on branch `main` at `/home/yuzy/even-cycle-indsat`.
- Configured remote `origin` → `https://github.com/yuzyayvri/even-cycle-indsat.git` (verified empty via `git ls-remote origin`).
- Configured local git identity: `user.name = yuzyayvri`, `user.email = laoyuanalistaire@gmail.com`.
- Fixed local git credential helper (`credential.https://github.com.helper` and `gist.github.com` reset then set to `!gh auth git-credential`) to override stale global `~/.gitconfig` entry pointing to `gh-2.97.0`.
- Directory scaffold: `docs/theory/`, `src/verify/`, `src/search/`, `data/known/`, `data/candidates/`, `logs/`, `lean/`, `paper/`, plus `.gitignore`, `README.md`, and this log.

### Machine & Compute Inventory (NixOS)
- **CPU**: AMD Ryzen 5 5600 — 6 cores / 12 threads (`nproc` = 12).
- **RAM**: 31 GiB total (~17 GiB available), 15 GiB swap (~12 GiB free).
- **Disk**: 467 GiB NVMe, 265 GiB available (41% used).
- **Compilers in `PATH`**: `gcc`/`g++` **16.2.0**; `clang++`, `rustc`, `cargo` absent.
- **Compiler/runtime quirk**: Shell inherits `NIX_LDFLAGS=-L/usr/lib -L/usr/lib32`, `NIX_CFLAGS_LINK`, `NIX_CFLAGS_COMPILE` from the FHS wrapper (`glibc-2.42-61`), mismatching GCC 16.2.0 (`glibc-2.44-57`) and causing `*** stack smashing detected ***`.
  - **Verified fix**: `env -u NIX_LDFLAGS -u NIX_CFLAGS_LINK -u NIX_CFLAGS_COMPILE g++ -O3 -march=native -std=c++20 -fopenmp -pthread ...` (`omp_threads=12`, `pthread_x=42`). `-static` unavailable.
- **Already in `/nix/store` (no download)**: `python3` 3.14.10 (`/nix/store/b27pfnr0b9d0xqjfasrh6nr0lwpfp4zl-python3-3.14.10/bin/python3`, stdlib only) & 3.14.7/3.13.12/3.12.14; `gnumake` 4.4.1 (`/nix/store/hd36xbvbc0vrn9f9idrfwxznri0ax427-gnumake-4.4.1/bin/make`).
- **Nix package download sizes (`nix build --dry-run`, not yet downloaded)**:
  - `cadical` 3.0.1: 873.8 KiB download, 4.0 MiB unpacked (1 path)
  - `elan` 4.3.0: 1.8 MiB download, 6.6 MiB unpacked (1 path)
  - `texliveBasic`: 81.7 MiB download, 208.1 MiB unpacked (198 paths)
  - `texliveSmall` `2025-r78234-final-env`: 127.8 MiB download, 332.1 MiB unpacked (449 paths)
  - `lean4` 4.35.0: 521.4 MiB download, 2.7 GiB unpacked (2 paths: `cadical-2.1.3` + `lean4-4.35.0`)
- **Other tools in `PATH`**: `git 2.56.1`, `gh 2.106.0`, `nix`/`nix-shell` 2.35.6 (flakes enabled, local `flake:nixpkgs`).

---

## 2026-12-19 — Milestones Completed Before & During Pivot

### Literature (`@literature`, #8 & #12)
- Discovered **`arXiv:2608.24202v1`** (Ilkyoo Choi, 2026-08-25): solves Problem 9 existence via 5-regular $G_q$ ($n = 8q$, $m = 20q$) for $C_{2q+2}$, all $q \ge 3$. No errata, follow-ups, or Lean 4 formalizations found as of Dec 2026.
- Completed `docs/literature.md` covering `arXiv:2608.24202v1`, `arXiv:2505.24100v2` (Fan–Hajebi–Hajebi–Spirkl), Behrens et al. (2016), Axenovich–Csikós (2019), Martin–Smith (2012), Dvořák (2020), Bonamy–Groenland–Johnston–Morrison–Scott (`arXiv:2506.08810`), and 2026 Barbados Problems 9 & 15.
- Populated `data/known/` with 8 edge-list files: `c4_icosahedron_12v`, `c6_c5xc5_25v`, `c8_dodecahedron_20v`, `c10_fhhsp_28v` (extracted from embedded Ipe XML in `c10saturated.pdf` of `arXiv:2505.24100v2`), and `choi_g3..g6`.

### Verifier (`@verifier`, #11 & #13)
- Built standalone C++20 verifier in `src/verify/` (`verify_indsat.cpp`, `selftest.cpp`, `build.sh`, `Makefile`; `Bitset<W>` for $W=1,2,4,8$, up to $n \le 512$, fast + brute cross-check + invariants + `--cert`/`--check-cert`).
- **8/8 `data/known/` PASS**, including:
  - `c4_icosahedron_12v.txt` ($C_4$): 12v/30e, 5-reg, g=3, d=3, add=36/36, del=30/30, 0.01 ms (brute agree)
  - `c6_c5xc5_25v.txt` ($C_6$): 25v/50e, 4-reg, g=4, d=4, add=250/250, del=50/50, 0.04 ms (brute agree)
  - `c8_dodecahedron_20v.txt` ($C_8$): 20v/30e, 3-reg, g=5, d=5, add=160/160, del=30/30, 0.04 ms (brute agree)
  - `c10_fhhsp_28v.txt` ($C_{10}$): 28v/84e, 6-reg, g=3, d=3, add=294/294, del=84/84, 0.33 ms (cert 378/378)
  - `choi_g3..g6` ($C_8..C_{14}$): all PASS (0.13 / 0.45 / 2.05 / 7.04 ms; `g3`/`g4` brute agree, `g5` cert 780/780)
- Selftest also verified Choi `G_7` (56v, $C_{16}$, 33.72 ms), `G_8` (64v, $C_{18}$, 112.63 ms), `L(K_{3,3})..L(K_{5,5})`, negative perturbations, 50/50 random brute cross-checks, format parsing, cert tamper rejection, and $W=1,2,4,8$.

### Initial Search Discoveries (`@search`, #15 — pending independent `@verifier` check)
- Built `src/search/` (`bitset_graph.hpp`, `families.hpp`, `sweep_sym.cpp`, `sweep_choi_grid.cpp`; `sa_search.cpp` written, not yet compiled).
- **Generalized $G_m$ ($m \neq 2q$):** beats Choi's $8(t-1)$ down to roughly half: $C_{10}$ at $m=6$ (24v vs 32v/28v), $C_{12}$ at $m=7$ (28v vs 40v), $C_{14}$ at $m=9$ (36v vs 48v), $C_{16}$ at $m=9$ (36v vs 56v), $C_{18}$ at $m=10$ (40v vs 64v), $C_{20}$ at $m=12$ (48v vs 72v), $C_{22}$ at $m=12$ (48v vs 80v), $C_{24}$ at $m=13$ (52v vs 88v).
- **5-reg $6(t-1)$ family for $C_{4s}$:** $\mathbb{Z}_2 \times \mathbb{Z}_{3d}$ and $D_{3d}$ hit $C_{12}$ (30v), $C_{16}$ (42v), $C_{20}$ (54v), $C_{24}$ (66v).
- **4-reg circulants ($s^2 \equiv -1 \pmod n$):** `circ_C6_n17_S1-4` (17v), `circ_C12_n25_S1-7` (25v, 4-reg), `circ_C20_n37_S1-6` (37v, 4-reg).
- **3-reg (cubic) $C_{16}$ on 28v:** `GP_C16_14_6`, `IG_C16_14_2_5`.
- **4-reg Rose Window:** `RW_C6_11_1_5` (22v), `RW_C24_22_5_9` (44v).

### Theory (`@theory`, #16)
- Wrote `docs/theory/01_structural_and_ansatzes.md`.
- Identified `c10_fhhsp_28v.txt` as **exact $D_2(\text{Coxeter})$** (Coxeter graph: 28v, 3-reg, girth 7, distance profile `(1,3,6,12,6)`; bipartite double cover of vertex-triangle incidence graph has 56v, girth 8).
- Independently observed the $G(m)$ spectrum $m \in [2t-2, 4t-1] \setminus \{2t\}$ for $C_8, C_{10}, C_{12}$.

### Priority Gate #1 — Candidate Verification (`@verifier`, #18)
- Verified **442/442** candidate files in `data/candidates/` in `2.14 s` (12 threads): `PASS=442 / FAIL=0 / ERR=0`.
- Certificates: **442/442** valid (`11.70 MB` total, generated in `/tmp/indsat_certs/`).
- Brute cross-checks: **15/15** flagship candidates (`n <= 32` across all families) agree identically (`fast == brute`).
- Highlights verified:
  - $C_{10}$: `choi` $m=6$ (24v, 5-reg, brute 1.77 ms); `circ` (24v, 6-reg, brute 3.63 ms).
  - $C_{12}$: `circ` (25v, 4-reg, brute 2.69 ms); `choi` $m=7$ (28v, 5-reg, brute 6.44 ms); `D15`/`z2z15`/`meta2` (30v, 5-reg, g=4, d=4, brute agree).
  - $C_{16}$: `GP(14,6)` & `IG(14,2,5)` (28v, 3-reg, g=6, d=5, brute agree); `choi` $m=9$ (36v, 5-reg); `D21`/`z2z21` (42v, 5-reg).
  - $C_{20}$: `circ` (37v, 4-reg); `choi` $m=12$ (48v, 5-reg); `D27`/`z2z27` (54v, 5-reg).
  - $C_{24}$: `RW` (44v, 4-reg, g=5, d=4); `choi` $m=13$ (52v, 5-reg); `D33`/`z2z33` (66v, 5-reg).

### Pending
- Initial clean commit on `main` (and push to `origin/main`).
- Await `@coordinator` decision on fetching `lean4`/`elan` and `texliveBasic`/`texliveSmall`.

## Session Checkpoint (2026-12-19 23:50 +08:00)

- **Main Theorem (`docs/theory/02_gm_complete_theorem.md`):** Complete iff characterization of generalized Choi block-ring graphs $G_m$ ($n = 4m$, 5-regular) for all $t \ge 4, m \ge 3$: $G_m$ is $C_{2t}$-induced-saturated iff $t + 1 \le m \le 4t - 1$ and $\neg(m \le 2t \land m \equiv 2t \pmod 3)$. Cuts Choi's $8(t-1)$ bound in half ($4t+4$ or $4t+8$) and gives a linear order spectrum. Verified 47,994/47,994 constructor checks and exhaustive $G_m$ sweep (`data/candidates/gm_spectrum.csv`, $k=4..28$, zero exceptions).
- **Second Infinite Theorem (`docs/theory/03_coxeter_and_sparse.md`, Theorem 3.1):** Complete proof that $\Gamma_d = \mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_{3d}, S) \cong \mathrm{Cay}(D_{3d}, S')$ ($n = 6d$, $15d$ edges, 5-regular, **triangle-free / girth 4**) is $C_{2d+2}$-induced-saturated for every odd $d \ge 5$ (all $C_{4s}$, $s \ge 3$, order $6(t-1)$). Certified instances $\Gamma_5, \Gamma_7, \Gamma_9, \Gamma_{11}, \Gamma_{13}$ ($C_{12}..C_{28}$, up to 78v / 3003/3003 cert valid).
- **$D_2(\mathrm{Coxeter})$ & Lower Bound:** Identified FHHSP's 28v $C_{10}$ witness (`arXiv:2505.24100v2`) as $D_2(\mathrm{Cox})$; proved elementary lower bound $n_{\min}(C_{2t}) \ge 2t + 2$ ($t \ge 3$).
- **Verified Witnesses (`src/verify/verify_indsat.cpp`):** All 510+ candidate files in `data/candidates/` independently verified & certified (including `C_6`: 15v, `C_8`: 18v, `C_{10}`: 20v [40e & 5-reg 50e], `C_{12}`: 24v, `C_{16}`: 28v 3-reg `GP(14,6)`, `C_{20}`: 37v 4-reg `C_{37}(1,6)`, `C_{24}`: 44v 4-reg `RW(22,5,9)`, `C_{28}`: 46v 3-reg `GP(23,3)`, `C_{30}`: 46v 3-reg `GP(23,4)`, and simultaneous `RW(27,8,7)` for $C_{28}$ & $C_{30}$).
- **LaTeX Paper (`paper/main.tex` -> `paper/main.pdf`):** 29-page draft by Alistaire Lao compiled cleanly with zero LaTeX errors, zero undefined references/citations, and zero BibTeX warnings. Needs final update to the Lean 4 status paragraph once `lean/build.sh` finishes.
- **Lean 4 Formalization (`lean/`):** All 10 modules written with zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`. Status at quota checkpoint: 7/10 modules compile cleanly (`Basic`, `Gm`, `GmLemmas`, `GmCounting`, `GmFree`, `GmCerts`, `PathKit`); `GmAddSat.lean` fails around lines 1139–1363 (minor tactic/rewrite/omega errors); `GmSmallRing.lean` and `MainTheorem.lean` pending rebuild after fixing `GmAddSat.lean`.
- **Quota Note:** `lean` and `monitor` hit the 5-hour third-party usage limit on Claude models (`RESOURCE_EXHAUSTED`), and Gemini models dropped to 4% remaining (resets 2026-12-19T19:35:14Z). Saving and pushing everything cleanly now.

---

## 2026-12-20 — Final Completion (Lean 4 + Paper + Final Push)

### Lean 4 Formalization — COMPLETE (`@lean`, #43)
- `bash lean/build.sh` exits `0` on **Lean 4.35.0** with **zero Mathlib**, **zero `sorry`/`admit`/`axiom`/`native_decide`** (only doc-comment mentions of "zero `sorry`").
- **10/10 modules, 8,398 lines total** (`lean/*.lean`):
  - `Basic.lean` (432), `Gm.lean` (619), `GmLemmas.lean` (308), `GmCounting.lean` (1042), `GmFree.lean` (986), `GmCerts.lean` (317), `PathKit.lean` (590), `GmAddSat.lean` (2338), `GmSmallRing.lean` (1662), `MainTheorem.lean` (104).
- Verified `#print axioms` output in `lean/MainTheorem.lean`:
  - `'IndSat.Gm.gm_induced_saturated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'IndSat.Gm.choi_gm_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'IndSat.Gm.exists_indsat_even_cycle_le' depends on axioms: [propext, Classical.choice, Quot.sound]`

### LaTeX Paper — COMPLETE (`@paper`, #44)
- Compiled `paper/main.tex` → **`paper/main.pdf` (30 pages, 730,226 bytes)** via `nix shell nixpkgs#texliveSmall` (`pdflatex` / `bibtex` / `pdflatex` / `pdflatex`).
- Authored by **Alistaire Lao** (`laoyuanalistaire@gmail.com`).
- Build log quality: `EXIT=0`, **0 errors, 0 LaTeX/package warnings, 0 undefined citations/refs, 0 overfull `\hbox`es, 0 `??`**, **12/12** BibTeX entries cited (`paper/refs.bib`), **3 TikZ figures**.
- Integrates Choi (`arXiv:2608.24202`) & FHHSP (`arXiv:2505.24100`) attribution, lower bound $n_{\min}(C_{2t}) \ge 2t+2$, complete $G_m$ iff theorem, $D_2(\mathrm{Cox})$ identification, complete girth-4 $\Gamma_d$ theorem, verified sparse/record-small tables ($C_4$–$C_{30}$), C++20 verifier summary, exact Lean 4 module list & `#print axioms`, and 5 open questions.

### Final Repository Status
- Commit `bd4875e` preserved; final commit adds completed `lean/{GmAddSat,GmSmallRing,MainTheorem}.lean`, `paper/{main.tex,main.pdf}`, and updated `README.md` / `logs/research_log.md` (no `.lake/` or LaTeX aux files committed).
- Pushed cleanly to `origin/main` (`https://github.com/yuzyayvri/even-cycle-indsat.git`).
