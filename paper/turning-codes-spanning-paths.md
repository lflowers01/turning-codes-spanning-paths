# Subquadratic Convex Coverings, Computer-Free Frequency Bounds, Walsh–Fourier Symmetries, and Convex Path Decompositions for Turning Codes of Point Sets

**Author:** Lucas Daniel Flowers (Purdue University, West Lafayette, Indiana, USA; `flower58@purdue.edu`)  
**Date:** December 13, 2026  
**2020 Mathematics Subject Classification:** Primary `52C10`; Secondary `05C38`, `05C70`, `68V20`  
**arXiv Categories:** `cs.CG`, `math.CO`  
**Keywords:** discrete geometry, computational geometry, turning codes, spanning paths, Hamiltonian path decomposition, Walsh–Fourier analysis, Lean 4, formal verification  

---

## Abstract

For `n ≥ 3` planar points `S` in general position, a directed spanning path `P = (p₁, …, pₙ)` records a turning code `w ∈ {L, R}^(n − 2)` indicating whether each consecutive triple `(pᵢ, pᵢ₊₁, pᵢ₊₂)` is oriented counterclockwise (`L`) or clockwise (`R`). Motivated by Section 4 and Theorem 1.3 of Antić, Elashmawi, Glišić, Saghafian, Tkadlec, and Wenk (`arXiv:2612.11185v1`, December 7, 2026), we establish four groups of results formalized in Lean 4 (`v4.36.0`) with Mathlib. (1) On any `n ≥ 3` points in strictly convex position and for every `w ∈ {L, R}^(n − 2)`, the complete geometric graph `Kₙ[S]` is covered by `84n(⌊log₂ n⌋ + 1) = O(n log n) = o(n²)` spanning paths of code `w`, resolving Conjecture 4.3 on convex point sets via circle-peeling chord localization and quarter-octave two-arc compensation. (2) On every general-position set `S` of size `n ≥ 4`, every code occurs at most `n! · (5/24)^⌊(n − 2)/4⌋` times (with remainder factors `1/6, 1/2, 1/3`), giving a computer-free base `(24/5)^(1/4) ≈ 1.480166` that improves Theorem 1.3's computer-free `√2` bound via a five-point determinant identity and `64`-tournament check without order-type tables. (3) Odd-degree Walsh–Fourier coefficients vanish for `3 ≤ n ≤ 7`, while an integer `8`-point set splits `LRLRLR` vs. `RLRLRL` at `72 ≠ 68`. (4) On convex `K₂ₘ`, we prove all-`m` `L^(m−1)R^(m−1)` terraces, odd-`m` `LᵐR^(m−2)` paths, `K₈` single-switch decompositions, Klein-`4` `LL(RL)^(m−2)` obstructions, `n·C(n − 2, k)` near-zigzag counts, and `K₄, K₆` classifications.

---

## 1. Introduction

Let `S ⊂ ℝ²` be a finite set of `n ≥ 3` points in general position (no three collinear). Walking through all `n` points of `S` in a directed order `P = (p₁, …, pₙ)`—allowing straight-line segments to cross unless planarity is stated explicitly—determines at each interior vertex `pᵢ₊₁` (`1 ≤ i ≤ n − 2`) either a counterclockwise left turn (`L`) or a clockwise right turn (`R`). On December 7, 2026, Todor Antić, Mahmoud Elashmawi, Jelena Glišić, Morteza Saghafian, Josef Tkadlec, and Carola Wenk (`arXiv:2612.11185v1`, `doi:10.48550/arXiv.2612.11185`) initiated the study of spanning-path turning codes `w(P) ∈ {L, R}^(n − 2)` across three problems: counting `freq_S(w)` among all `n!` directed spanning paths, covering `Kₙ[S]` by spanning paths of code `w`, and decomposing `Kₙ[S]` for even `n = 2m` into `m` edge-disjoint spanning paths of common code `w`.

In Section 4 of `arXiv:2612.11185v1`, Antić et al. posed Conjecture 4.1 (`conj:least`, whether an `L`- or `R`-zigzag is least frequent on every general-position `S`), Conjecture 4.2 (`conj:most`, whether `L^(n−2)` and `R^(n−2)` are strictly most frequent for `n ≥ 5`, alongside lowering the base `6` in Theorem 1.4 toward `2`), Conjecture 4.3 (`conj:covering`, whether `o(n²)` spanning paths of code `w` cover `Kₙ[S]`, generalizing Dumitrescu, Pach, Saghafian, and Scott, `doi:10.2140/cnt.2026.15.73`, 2026), the convex `Kₙ` decomposability problem (extending Theorem 1.7 `thm:convex-decomp` for `L^(n−2)` and Proposition 1.8 `prop:nondecomp` for `LL(RL)^((n−4)/2)`), and Conjecture 4.4 (`conj:alldecomposable`, whether every sufficiently large even-order general-position set admits a common-code decomposition). Earlier in Section 2, Theorem 1.3 (`thm:upper`) gave a computer-free `1`-anchor pairing bound `n! / 2^⌊(n − 1)/2⌋` (`√2 ≈ 1.414214`) and a `3,315`-order-type `n = 8` computer-assisted bound `n! / (720/61)^⌊(n − 2)/6⌋` (`(720/61)^(1/6) ≈ 1.508369`).

| Problem Track | Baseline in `arXiv:2612.11185v1` | Formalized Contribution (Lean 4) | Open Scope Boundary |
|:---|:---|:---|:---|
| Covering `Kₙ[S]` (Conj. 4.3) | Thm. 1.6: `≤ C(n, 2) − (n − 2)` paths on GP `S` (cf. DPSS 2026) | Convex `S` (`n ≥ 3`, all `w`): `≤ 84n(⌊log₂ n⌋ + 1) = O(n log n)` paths (Thm. 3.3) | General-position `o(n²)` for arbitrary `w`; `1`-orbit for convex `n ≥ 16` |
| Universal GP frequency (Thm. 1.3) | Computer-free `n! / 2^⌊(n − 1)/2⌋` (`√2`); `3,315`-OT `(720/61)^(1/6)` | Computer-free `5`-pt ring + `Fin 4` bound with base `(24/5)^(1/4) ≈ 1.480166` and `/6, /2, /3` remainders (Thm. 4.2) | `(720/61)^(1/6) ≈ 1.508369` remains tighter asymptotically; Conj. 4.1–4.2 open |
| GP code symmetries (Fig. 2) | `8`-pt set with `58` vs. `54` on `RLRLRL` vs. `LRLRLR`; `freq_S(w) = freq_S(revComp w)` | Odd Walsh–Fourier vanishing gives `freq_S(w) = freq_S(comp w) = freq_S(rev w)` for `3 ≤ n ≤ 7`; integer `witnessS8` gives `72 ≠ 68` (Thm. 4.3) | Extremal asymmetry growth for `n ≥ 9`; Conj. 4.1 and Conj. 4.2 on GP sets |
| Convex `K₂ₘ` decomposition | Thm. 1.7 (`L^(2m−2)`), Prop. 1.8 (`LL(RL)^(m−2)`); `%`-notes: `C_a`, `L^(m−1)R^(m−1)` (`4 ∣ n`), `n = 6` `LRRR` | All-`m` `L^(m−1)R^(m−1)` (closing `n ≡ 2 mod 4`), odd-`m` `LᵐR^(m−2)`, `K₈` single-switch (`C-I-C`), Klein-`4` `LL(RL)^(m−2)`, `n·C(n−2, k)`, `K₄, K₆` (Thms. 5.1–5.2) | Multi-switch convex characterization for `n ≥ 8`; GP Conj. 4.4 (`n ≥ 10`) |

Alongside the compiled PDF text of `arXiv:2612.11185v1`, we credit the `%`-commented draft notes in `combined_2612_11185.tex` (lines `392` and `1063–1173`: coprime modular multipliers `tc:thm:multipliers`, `4 ∣ n` balanced two-run `tc:cor:two-runs`, the `n = 6` `LRRR` relabeling `(0, 2, 3, 5, 1, 4)`, convex Klein-`4` remarks, and an `n = 9` order-type note) together with Ramassamy (`doi:10.37236/7145`, 2018), Niven (1968), de Bruijn (1970), Dumitrescu–Pach–Saghafian–Scott (2026), Lucas (1892), Alspach (2008; abstract complete-graph formalization `PALOMAR-2026-11-08-000007-v1`), Williams (1949), Bailey (1984, 2003), and Ollis (2005, 2013).

---

## 2. Definitions, Conventions, and the Convex Cyclic Bridge

Indices use `Fin n = {0, 1, …, n − 1}` and `Turn = {L, R}`. For `p, q, r ∈ ℝ²`, `orient2D(p, q, r) = (q₁ − p₁)(r₂ − p₂) − (q₂ − p₂)(r₁ − p₁)` and `planarTurn(p, q, r) = L` if `orient2D(p, q, r) > 0` else `R`. Predicate `InGeneralPosition S` conjoins `Function.Injective S` with nonzero `orient2D` on distinct triples. Each `π ∈ Equiv.Perm (Fin n)` has `turningCode S π : Fin (n − 2) → Turn`, undirected edge set `pathEdges π ⊆ Sym2 (Fin n)`, and count `gpFreq S w = #{π : turningCode S π = w}`.

Predicate `InConvexCCWPosition S` adds `0 < orient2D (S a) (S b) (S c)` for `a < b < c`, while `convexTurn a b c` tests `((b + n − a) mod n) < ((c + n − a) mod n)` without natural-number subtraction truncation. Predicates `ConvexCoveredBy n w M` and `GPCoveredBy S w M` require `≤ M` paths of code `w` covering every off-diagonal edge `{u, v}`, while `ConvexDecomposable n w` and `GPDecomposable S w` conjoin `0 < n ∧ Even n` with `n / 2` edge-disjoint paths of code `w`.

- **Proposition 2.3 (`TurningCodes.orient2D_parabolaSet`, `parabolaSet_inConvexCCWPosition`, `turningCode_eq_convexTurningCode_of_convexCCW`, `convexDecomposable_imp_gpDecomposable`, `klein4_convex_decomp_iff`):** On `parabolaSet n i = (i, i²)`, `orient2D` factors as `(b − a)(c − a)(c − b)`, witnessing `InConvexCCWPosition` for all `n ≥ 3`. On every `InConvexCCWPosition S` (`n ≥ 3`), `turningCode S π = convexTurningCode π`, lifting `ConvexDecomposable` and `ConvexCoveredBy` to `GPDecomposable` and `GPCoveredBy`; `ConvexDecomposable n` is closed under `compCode`, `revCompCode`, and `revCode`.

---

## 3. Subquadratic Convex Coverings and Conjecture 4.3

- **Lemma 3.1 (`TurningCodes.peeling_covers_switch_chords`, `exists_path_with_chord`, `convexCoveredBy_of_equalBigrams_le`):** Starting at `0` on `Fin n` (`n ≥ 3`), `peelPerm n w` realizes `convexTurningCode = w`, covers chord length `1` at `0 → 1`, and covers every chord `2 ≤ d ≤ ⌊n/2⌋` satisfying `w_{d−2} ≠ w_{d−1}` or `w_{n−d−2} ≠ w_{n−d−1}` (`n` paths for `zigzagCode n`). Every individual chord `1 ≤ d ≤ ⌊n/2⌋` is realized by a two-way reversed-peeling splice across `d → 0 → 1`, giving `(c + 1)n` paths whenever `w` has at most `c` equal adjacent pairs.
- **Lemma 3.2 (`TurningCodes.twoArc_turn_decoupling`, `bipartite_ll_batch_exists`):** For `a₁, a₂ < b₁, b₂` in `Fin n` (`a₁ ≠ a₂`, `b₁ ≠ b₂`), `convexTurn a₁ b₁ a₂ = L ↔ a₂ < a₁` and `convexTurn b₁ a₂ b₂ = L ↔ b₂ < b₁`. Maintaining four pointers on disjoint arcs `A ⊆ [1, 3K + 2]` and `B ⊆ [3K + 6, 3K + 2 + d_max]` (`n ≥ 128`) realizes any descending batch of target chords `b_u − a_u = dᵢ ≥ 2K + 4` at interior `(L, L)` slots within a single permutation of code `w`.
- **Theorem 3.3 (`TurningCodes.convexOrbitCover_log`, `convexCoveredBy_n_log_n`, `gpCoveredBy_convex_n_log_n`):** Splitting `[64, ⌊n/2⌋]` into dyadic octaves `[2ᵉ, 2^(e+1))` and four quarter-octave bands of width `W = 2^(e−2)`, each band uses `1` peeling orbit plus `≤ 5` orbits for each of the `4` parity-letter equal-bigram classes (`21` orbits per band, `84` per octave), covering `Kₙ[S]` in at most `84n(⌊log₂ n⌋ + 1) = O(n log n)` spanning paths of code `w` for all `n ≥ 3` and all `w ∈ {L, R}^(n − 2)`. This resolves Conjecture 4.3 on strictly convex point sets, while general-position `o(n²)` coverings for arbitrary `w` remain open.

---

## 4. Computer-Free Universal Frequency Bounds and Walsh–Fourier Symmetry

- **Lemma 4.1 (`TurningCodes.orient2D_five_point_id`, `lemma_3_1_three_point_cont_le_two`, `fin4_acyclic_tournament_has_outDeg_three`, `lemma_3_2_four_point_cont_le_five`):** The five-point polynomial identity `[s₂, b, c][p, s₂, a] + [s₂, c, a][p, s₂, b] + [s₂, a, b][p, s₂, c] = 0` rules out coherent cyclic `3`-cycles at `s₂`; paired with a `64`-case `Fin 4` check that every `3`-cycle-free `4`-vertex tournament has a vertex of out-degree `3`, at most `1/2`, `2/6`, and `5/24` continuations match any `2`-, `3`-, or `4`-turn block after two fixed anchors, with zero order-type enumeration.
- **Theorem 4.2 (`TurningCodes.universal_pairing_freq_le`, `universal_three_block_freq_le`, `universal_four_block_freq_le`, `universal_four_block_freq_refined`):** Double-counting right cosets in `Sₙ` yields `gpFreq S w · 2^⌊(n−2)/2⌋ ≤ n!` (`n ≥ 3`), `gpFreq S w · 3^⌊(n−2)/3⌋ ≤ n!` (`n ≥ 4`, base `3^(1/3) ≈ 1.442250`), and for `n ≥ 4` with `q = ⌊(n − 2)/4⌋` and `r = (n − 2) mod 4`: `gpFreq S w ≤ ⌊n! · 5^q / 24^q⌋` (`r = 0`), `⌊n! · 5^(q−1) / (6 · 24^(q−1))⌋` (`r = 1, q ≥ 1`), `⌊n! · 5^q / (2 · 24^q)⌋` (`r = 2`), and `⌊n! · 5^q / (3 · 24^q)⌋` (`r = 3`), with exponential base `(24/5)^(1/4) ≈ 1.480166`.

| `n` | `n!` | `1`-anchor (Thm. 1.3) | `2`-anchor (`√2`) | `3`-block (`3^(1/3)`) | Refined `4`-block (Thm. 4.2) |
|---:|---:|---:|---:|---:|---:|
| `5` | `120` | `30` | `60` | `40` | `40` |
| `6` | `720` | `180` | `180` | `240` | `150` |
| `7` | `5,040` | `630` | `1,260` | `1,680` | `840` |
| `8` | `40,320` | `5,040` | `5,040` | `4,480` | `4,200` |
| `9` | `362,880` | `22,680` | `45,360` | `40,320` | `25,200` |
| `10` | `3,628,800` | `226,800` | `226,800` | `403,200` | `157,500` |
| `11` | `39,916,800` | `1,247,400` | `2,494,800` | `1,478,400` | `1,386,000` |
| `12` | `479,001,600` | `14,968,800` | `14,968,800` | `17,740,800` | `10,395,000` |
| `14` | `87,178,291,200` | `1,362,160,800` | `1,362,160,800` | `1,076,275,200` | `788,287,500` |
| `15` | `1,307,674,368,000` | `10,216,206,000` | `20,432,412,000` | `16,144,128,000` | `9,459,450,000` |

Theorem 4.2 beats Theorem 1.3's `1`-anchor computer-free bound `⌊n! / 2^⌊(n−1)/2⌋⌋` at `n = 6, 8, 10` and for every `n ≥ 12`, whereas `n ∈ {5, 7, 9, 11}` favors the `1`-anchor expression and Theorem 1.3's `3,315`-order-type computer-assisted base `(720/61)^(1/6) ≈ 1.508369` is tighter asymptotically.

- **Theorem 4.3 (`TurningCodes.gpFreq_revCompCode`, `gpFreq_zigzag_odd_eq_comp`, `walshCoeff_odd_eq_zero_of_le_seven`, `gpFreq_compCode_eq_of_le_seven`, `gpFreq_revCode_eq_of_le_seven`, `exists_gp_eight_zigzag_freq_ne_comp`) & Remark 4.4:** Boundary-isolated swaps and palindromic subpath reversals force all odd-degree Walsh–Fourier coefficients to vanish for `3 ≤ n ≤ 7`, giving `gpFreq S w = gpFreq S (compCode w) = gpFreq S (revCode w) = gpFreq S (revCompCode w)` on every general-position `S` of size `3 ≤ n ≤ 7` (and `gpFreq S (zigzagCode (2m + 1)) = gpFreq S (compCode (zigzagCode (2m + 1)))` for all `m ≥ 1`), while integer configuration `witnessS8 = [(9,2),(3,0),(4,6),(6,0),(0,1),(2,8),(3,8),(2,7)]` yields `72 ≠ 68` on `LRLRLR` vs. `RLRLRL` (cf. Figure 2 of `arXiv:2612.11185v1`).

---

## 5. Convex Path Decompositions, Obstructions, and Exact Counts

- **Theorem 5.1 (`TurningCodes.zigzag_convex_decomp`, `allLeft_convex_decomp`, `balanced_two_run_convex_decomp`, `piecewise_affine_odd_half_decomp`, `single_switch_convex_decomp_eight`):** For all `m ≥ 2` (`n = 2m`), convex `K₂ₘ` decomposes into `zigzagCode (2m)`, `allLeftCode (2m)` (Theorem 1.7), and balanced `L^(m−1)R^(m−1)` (closing `n ≡ 2 mod 4` via antipodal half-turn terraces alongside `%`-commented `4 ∣ n` multipliers); for all `q ≥ 1` (`m = 2q + 1`), `(2qx + 1_B(x)) mod 2m` decomposes convex `K₂ₘ` into `L^(2q+1)R^(2q−1)` and `L^(2q−1)R^(2q+1)`; and on convex `K₈`, all single-switch codes `LᵃR^(6−a)` (`0 ≤ a ≤ 6`) decompose `K₈`, resolving `a ∈ {2, 4}` (`LLRRRR`, `LLLLRR`) via two-arc `C-I-C` decoupling.
- **Theorem 5.2 (`TurningCodes.llrlCode_not_convexDecomposable`, `convexFreq_nearZigzagCode`, `convexDecomposable_four_all`, `convexDecomposable_six_iff`):** For all `m ≥ 3`, `LL(RL)^(m−2)` (Proposition 1.8) and its `4`-code Klein-`4` orbit fail `ConvexDecomposable (2m)`; single-equal-pair near-zigzag codes `w^(k)` have exact convex count `n · C(n − 2, k)`; convex `K₄` decomposes for `4/4` codes; and convex `K₆` decomposes for `10/16` codes iff `switches(w) ≠ 2` (ruling out `LRRL` and `RLLR` beyond Proposition 1.8).

| Even `n` | Total `2^(n−2)` | Convex-decomp. | Shift-by-`1` `{T + j}` | Shift-by-`2` `{T + 2j}` | Walecki `π(Wⱼ)` | Non-cyclic, non-Walecki |
|---:|---:|---:|---:|---:|---:|---:|
| `4` | `4` | `4` | `2` | `0` | `4` | `0` |
| `6` | `16` | `10` | `4` | `8` | `8` | `0` |
| `8` | `64` | `44` | `6` | `0` | `10` | `32` |

---

## 6. Formalization, Computational Verification, Related Work, Open Problems, and AI Disclosure

- **Lean 4 formalization (`v4.36.0`, Mathlib `v4.36.0`):** `Challenge.lean` and `TurningCodesLib/Defs.lean` (re-exported by self-contained `Solution.lean` alongside `TurningCodesLib/*.lean`, with `0` `sorry`, `0` `native_decide`, and standard axioms `propext`, `Classical.choice`, `Quot.sound`) use explicit `Nat` term-mode bounds inside shared definitions for `leanprover/comparator` alignment.
- **Exact-integer verifier (`verify/verify_turning_codes.py`):** Runs `7` exact-integer test suites (`0` floats, `0` `assert` statements, archived in `verify/verification-output.json`), checking `4` negative controls, parabola/cyclic equivalence (`1,980` triples), `n ≤ 22` single-switch families and `K₈` `C-I-C`, `K₄`/`K₆`/`K₈` convex decomposition censuses (`4/4`, `10/16`, `44/64` vs. cyclic terraces and Walecki relabelings) plus all `16` `n = 6` general-position order types, `n ≤ 7` Walsh–Fourier symmetry (`28` GP sets) and `n = 8` witnesses (`witnessS8` `72 ≠ 68` and Figure 2 `58 ≠ 54` with single-scalar laws), `5/24` block bounds, `3 ≤ n ≤ 12` `1`-orbit rainbow coverings (`2,046` codes), and `n ∈ {80, 160}` dyadic coverings.
- **Prior-art search boundary (`verify/prior-art-search-log.json`):** `206` logged queries on December 13, 2026 plus an independent `gemini-4-neon` audit across Palomar (`rev. 2642`, `2,691` entries), `formal-conjectures`, `open-math-agents`, `hexagonmath.org`, `math0`, GitHub/GitLab, `export.arxiv.org`, Zenodo, DataCite, Crossref, and MathOverflow found `0` prior formalizations or solutions beyond `arXiv:2612.11185v1` and classical cyclic-order/terrace literature; rate-limited or PoW-gated endpoints could not be read directly, coverage is incomplete, and priority is undetermined.
- **Open problems:** General-position Conjecture 4.1 (`conj:least`), Conjecture 4.2 (`conj:most`) and base `6 → 2`, general-position Conjecture 4.3 (`conj:covering`) for arbitrary alternating codes (plus `1`-orbit convex coverings for `n ≥ 16`), general-position Conjecture 4.4 (`conj:alldecomposable`) and `L^(n−2)` for even `n ≥ 10`, and multi-switch convex `K₂ₘ` characterization for `n ≥ 8`.
- **Disclosure of AI assistance:** Google Antigravity (`gemini-4-carbon`, `gemini-4-neon`, Google DeepMind) and OpenAI Codex CLI (`gpt-6.2-sol`, OpenAI) assisted under the direction of Lucas Daniel Flowers, who takes full responsibility as sole human author.
