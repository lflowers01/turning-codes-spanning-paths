# Lean 4 Proofs on Turning Codes of Planar Spanning Paths

[![Palomar Mechanical Preflight](https://github.com/lflowers01/turning-codes-spanning-paths/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/turning-codes-spanning-paths/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon` formalization/drafting, `gemini-4-neon` prior-art audit; Google DeepMind) and OpenAI Codex CLI (`gpt-6.2-sol` read-only pre-submission review); see [Attribution & AI Disclosure](#attribution--ai-disclosure)  
**Paper (PDF):** [`paper/turning-codes-spanning-paths.pdf`](paper/turning-codes-spanning-paths.pdf) ([LaTeX source](paper/turning-codes-spanning-paths.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` across `Solution.lean` and `TurningCodesLib/*.lean`  

---

## At a Glance (Plain-English Summary)

- **Background & status:** In [`arXiv:2612.11185v1`](https://arxiv.org/abs/2612.11185v1) (December 7, 2026), Todor Antić, Mahmoud Elashmawi, Jelena Glišić, Morteza Saghafian, Josef Tkadlec, and Carola Wenk introduced turning codes `w ∈ {L, R}^(n − 2)` of directed spanning paths on `n ≥ 3` planar points `S` in general position, recording whether each interior turn is counterclockwise (`L`) or clockwise (`R`). In Section 4, they posed Conjectures 4.1–4.4 on least and most frequent codes (`conj:least`, `conj:most`), `o(n²)` spanning-path coverings of the complete geometric graph `Kₙ[S]` (`conj:covering`, generalizing Adrian Dumitrescu, János Pach, Morteza Saghafian, and Alex Scott, [`doi:10.2140/cnt.2026.15.73`](https://doi.org/10.2140/cnt.2026.15.73), 2026), convex `Kₙ` Hamiltonian path decompositions (extending Theorem 1.7 for `L^(n−2)` and Proposition 1.8 for `LL(RL)^((n−4)/2)`), and general-position `Kₙ[S]` decompositions (`conj:alldecomposable`), while proving in Theorem 1.3 a computer-free `1`-anchor bound `n! / 2^⌊(n − 1)/2⌋` (`√2 ≈ 1.414214`) alongside an `n = 8` (`3,315`-order-type) computer-assisted bound `(720/61)^⌊(n − 2)/6⌋` (`(720/61)^(1/6) ≈ 1.508369`). (Documented searches of public indexed repositories and literature databases on December 13, 2026 found no prior Lean 4 formalization or solution beyond `arXiv:2612.11185v1`, its `%`-commented `v1` TeX draft notes, and classical cyclic-order/terrace literature; coverage is incomplete and priority is undetermined.)
- **Contribution of this repository:** In **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`), this repository establishes four groups of kernel-checked results while leaving general-position Conjecture 4.1, Conjecture 4.2, general-position Conjecture 4.3 for arbitrary alternating codes, Conjecture 4.4, and multi-switch convex `Kₙ` characterization for `n ≥ 8` open: (1) on any strictly convex point set `S` of size `n ≥ 3` and for every `w ∈ {L, R}^(n − 2)`, `Kₙ[S]` is covered by at most `84n(⌊log₂ n⌋ + 1) = O(n log n) = o(n²)` spanning paths of code `w` (`gpCoveredBy_convex_n_log_n`), resolving Conjecture 4.3 on convex point sets via circle-peeling chord localization and quarter-octave two-arc `(L, L)/(R, R)` compensation; (2) on every general-position `S` of size `n ≥ 4`, a five-point determinant identity (`orient2D_five_point_id`) and a `64`-tournament `Fin 4` check (`fin4_acyclic_tournament_has_outDeg_three`) establish without order-type enumeration the universal computer-free upper bound `gpFreq S w ≤ n! · (5/24)^⌊(n − 2)/4⌋` with remainder factors `/6, /2, /3` (`universal_four_block_freq_refined`, exponential base `(24/5)^(1/4) ≈ 1.480166`), which beats Theorem 1.3's `1`-anchor computer-free bound at `n = 6, 8, 10` (`150 < 180`, `4,200 < 5,040`, `157,500 < 226,800`) and for all `n ≥ 12`, while `n ∈ {5, 7, 9, 11}` favors `1`-anchor and Theorem 1.3's computer-assisted `(720/61)^(1/6)` remains tighter asymptotically; (3) boundary-isolation transpositions and palindromic subpath reversals force all odd-degree Walsh–Fourier coefficients to vanish for `3 ≤ n ≤ 7` (`walshCoeff_odd_eq_zero_of_le_seven`), yielding `gpFreq S w = gpFreq S (compCode w) = gpFreq S (revCode w) = gpFreq S (revCompCode w)` on all general-position sets of size `3 ≤ n ≤ 7` (`gpFreq_compCode_eq_of_le_seven`, `gpFreq_revCode_eq_of_le_seven`) and odd-`n` zigzag symmetry for all `n = 2m + 1 ≥ 3` (`gpFreq_zigzag_odd_eq_comp`), whereas single-digit integer `witnessS8` achieves `72 ≠ 68` on `LRLRLR` vs. `RLRLRL` (`exists_gp_eight_zigzag_freq_ne_comp`); and (4) on convex `K₂ₘ` (`m ≥ 2`), we formalize Walecki zigzags (`zigzag_convex_decomp`), Theorem 1.7 `L^(2m−2)` (`allLeft_convex_decomp`), balanced `L^(m−1)R^(m−1)` for all `m ≥ 2` closing `n ≡ 2 (mod 4)` via antipodal terraces (`balanced_two_run_convex_decomp`), piecewise-affine `LᵐR^(m−2)` for odd `m ≥ 3` (`piecewise_affine_odd_half_decomp`), all single-switch codes `LᵃR^(6−a)` on `K₈` including rotationally obstructed `a ∈ {2, 4}` via two-arc `C-I-C` decoupling (`single_switch_convex_decomp_eight`), Klein-`4` non-decomposability of `LL(RL)^(m−2)` for `m ≥ 3` (`llrlCode_not_convexDecomposable`), exact near-zigzag counts `n · C(n − 2, k)` (`convexFreq_nearZigzagCode`), and complete `K₄` (`4/4`) and `K₆` (`10/16` iff `switches w ≠ 2`) classifications (`convexDecomposable_four_all`, `convexDecomposable_six_iff`).
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects the `33` target theorems in [`Challenge.lean`](Challenge.lean) against self-contained [`Solution.lean`](Solution.lean) for [`leanprover/comparator`](https://github.com/leanprover/comparator), depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Unselected internal lemmas in [`Solution.lean`](Solution.lean) establish the continuation bounds `lemma_3_1_three_point_cont_le_two` (`2/6`) and `lemma_3_2_four_point_cont_le_five` (`5/24`), the four-pointer state machine `bipartite_ll_batch_exists`, cyclic orbit lifting `convexOrbitCover_imp_gpCoveredBy`, and closed-form `P_{i, d}` path parameterizations. Independently, [`verify/verify_turning_codes.py`](verify/verify_turning_codes.py) executes `7` exact-integer test suites (`0` floating-point operations, `0` `assert` statements, archived in [`verify/verification-output.json`](verify/verification-output.json)) cross-checking `4` negative controls, parabola/cyclic equivalence on `1,980` triples (`3 ≤ n ≤ 10`), `n ≤ 22` single-switch constructions, `K₄`/`K₆`/`K₈` decomposition censuses, `28` general-position Walsh–Fourier configurations on `3 ≤ n ≤ 7` plus `n = 8` scalar laws, `m ∈ {4, 5, 6}` survival maxima, `1`-orbit rainbow convex coverings across all `2,046` codes on `3 ≤ n ≤ 12`, and constructive dyadic coverings at `n ∈ {80, 160}`.

---

## Mathematical Statement and Scope of Evidence

Following Section 1.1 of Antić et al. ([`arXiv:2612.11185v1`](https://arxiv.org/abs/2612.11185v1)), let `S : Fin n → ℝ × ℝ` (`n ≥ 3`) satisfy `InGeneralPosition S`: `S` is injective and `orient2D (S i) (S j) (S k) = (q₁ − p₁)(r₂ − p₂) − (q₂ − p₂)(r₁ − p₁) ≠ 0` on pairwise distinct triples. Each directed spanning path `π ∈ Equiv.Perm (Fin n)` induces `turningCode S π : Fin (n − 2) → Turn` with `Turn.L` when `orient2D > 0` (counterclockwise) and `Turn.R` otherwise, undirected edge set `pathEdges π ⊆ Sym2 (Fin n)`, and realization count `gpFreq S w`. Point set `S` satisfies `InConvexCCWPosition S` when `0 < orient2D (S a) (S b) (S c)` for all `0 ≤ a < b < c < n`, bridged to combinatorial `convexTurningCode π` on `Fin n` via `convexTurn a b c` (`((b + n − a) % n) < ((c + n − a) % n)`).

Section 4 and Section 2 of [`arXiv:2612.11185v1`](https://arxiv.org/abs/2612.11185v1) pose:

> (Conjecture 4.3 / `conj:covering`) Can `Kₙ[S]` always be covered by `o(n²)` spanning paths of turning code `w`?  
> (Theorem 1.3 / `thm:upper` & Conjectures 4.1–4.2) How tightly can universal general-position frequencies `gpFreq S w` and complement/reversal symmetries be bounded without exhaustive order-type enumeration?  
> (Section 4 convex decomposition problem) For even `n = 2m`, which turning codes `w ∈ {L, R}^(2m − 2)` satisfy `ConvexDecomposable (2m) w` (partitioning `E(K₂ₘ)` into `m` spanning paths of code `w`)?

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`; Selected in `comparator.json`)

Selected in [`comparator.json`](comparator.json) for mechanical verification by `leanprover/comparator` in repository preflight and Palomar intake:

1. `TurningCodes.orient2D_parabolaSet` — Vandermonde factorization `(b − a)(c − a)(c − b)` on `parabolaSet n` (`i ↦ (i, i²)`).
2. `TurningCodes.parabolaSet_inConvexCCWPosition` — Non-vacuity witness: `InConvexCCWPosition (parabolaSet n)` for all `n ≥ 3`.
3. `TurningCodes.turningCode_eq_convexTurningCode_of_convexCCW` — On any `InConvexCCWPosition S` (`n ≥ 3`), `turningCode S π = convexTurningCode π`.
4. `TurningCodes.convexDecomposable_imp_gpDecomposable` — Lifts `ConvexDecomposable n w` (`n ≥ 4`) to `GPDecomposable S w` on any `InConvexCCWPosition S`.
5. `TurningCodes.klein4_convex_decomp_iff` — Dihedral Klein-`4` invariance of `ConvexDecomposable n` under `compCode`, `revCompCode`, and `revCode`.
6. `TurningCodes.zigzag_convex_decomp` & 7. `TurningCodes.zigzag_gp_decomp` — Walecki `zigzagCode (2m)` decomposition for all `m ≥ 2`.
8. `TurningCodes.allLeft_convex_decomp` & 9. `TurningCodes.allLeft_gp_decomp` — Theorem 1.7 `allLeftCode (2m)` decomposition for all `m ≥ 2`.
10. `TurningCodes.balanced_two_run_convex_decomp` & 11. `TurningCodes.balanced_two_run_gp_decomp` — Balanced `L^(m−1)R^(m−1)` decomposition for all `m ≥ 2` (closing `n ≡ 2 mod 4` via antipodal half-turn terraces).
12. `TurningCodes.piecewise_affine_odd_half_decomp` — Piecewise-affine `L^(2q+1)R^(2q−1)` and `L^(2q−1)R^(2q+1)` decompositions on `K_{2(2q+1)}` for all `q ≥ 1`.
13. `TurningCodes.single_switch_convex_decomp_eight` — Complete single-switch decomposition `LᵃR^(6−a)` (`0 ≤ a ≤ 6`) on convex `K₈`, resolving `a ∈ {2, 4}` via two-arc `C-I-C` decoupling.
14. `TurningCodes.llrlCode_not_convexDecomposable` — Non-decomposability of `LL(RL)^(m−2)` (Proposition 1.8, yielding its `4`-code Klein-`4` orbit via `klein4_convex_decomp_iff`) for all `m ≥ 3`.
15. `TurningCodes.convexFreq_nearZigzagCode` — Exact convex count `n · C(n − 2, k)` for single-equal-pair near-zigzag codes (`n ≥ 4`, `1 ≤ k ≤ n − 3`).
16. `TurningCodes.convexDecomposable_four_all` — All `4/4` codes in `{L, R}²` decompose convex `K₄`.
17. `TurningCodes.convexDecomposable_six_iff` — Complete `K₆` characterization: `ConvexDecomposable 6 w ↔ switches w ≠ 2` (`10/16` codes, ruling out `LRRL` and `RLLR` beyond Proposition 1.8).
18. `TurningCodes.universal_pairing_freq_le` — `2`-anchor pairing bound `gpFreq S w · 2^((n − 2)/2) ≤ n!` for all `n ≥ 3`.
19. `TurningCodes.universal_three_block_freq_le` — Computer-free `3`-block bound `gpFreq S w · 3^((n − 2)/3) ≤ n!` for `n ≥ 4` (base `3^(1/3) ≈ 1.442250`).
20. `TurningCodes.universal_four_block_freq_le` — Computer-free `4`-block bound `gpFreq S w · 24^((n − 2)/4) ≤ n! · 5^((n − 2)/4)` for `n ≥ 4` (base `(24/5)^(1/4) ≈ 1.480166`).
21. `TurningCodes.universal_four_block_freq_refined` — Refined `4`-block bound with remainder factors `/6, /2, /3` for `n ≥ 4`.
22. `TurningCodes.gpFreq_revCompCode` & 23. `TurningCodes.gpFreq_zigzag_odd_eq_comp` — Universal mirror identity `gpFreq S w = gpFreq S (revCompCode w)` (`n ≥ 3`) and odd-`n` zigzag complement equality (`n = 2m + 1 ≥ 3`).
24. `TurningCodes.walshCoeff_odd_eq_zero_of_le_seven`, 25. `TurningCodes.gpFreq_compCode_eq_of_le_seven`, & 26. `TurningCodes.gpFreq_revCode_eq_of_le_seven` — Vanishing of all odd-degree Walsh–Fourier coefficients and exact `compCode`/`revCode` invariance on every general-position `S` for `3 ≤ n ≤ 7`.
27. `TurningCodes.exists_gp_eight_zigzag_freq_ne_comp` — Explicit integer `8`-point witness `witnessS8` in general position with `gpFreq witnessS8 (zigzagCode 8) = 72 ≠ 68 = gpFreq witnessS8 (compCode (zigzagCode 8))`.
28. `TurningCodes.peeling_covers_switch_chords`, 29. `TurningCodes.exists_path_with_chord`, & 30. `TurningCodes.convexCoveredBy_of_equalBigrams_le` — Circle-peeling switch-chord localization, single-chord splice, and `(c + 1)n` equal-bigram covering bound.
31. `TurningCodes.twoArc_turn_decoupling`, 32. `TurningCodes.convexCoveredBy_n_log_n`, & 33. `TurningCodes.gpCoveredBy_convex_n_log_n` — Two-arc turn decoupling and unconditional `84n(⌊log₂ n⌋ + 1) = O(n log n)` spanning-path covering on every strictly convex `n`-point set (`n ≥ 3`, all `w`).

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected:** `orient2D_five_point_id`, `lemma_3_1_three_point_cont_le_two`, `fin4_acyclic_tournament_has_outDeg_three`, `lemma_3_2_four_point_cont_le_five`, `bipartite_ll_batch_exists`, `convexOrbitCover_log`, `zigzag_gpCoveredBy_n`, and `exists_const_convex_covering_n_log_n` ([`Solution.lean`](Solution.lean)) — Kernel-checked supporting engines establishing the `5`-point polynomial identity, `2/6` and `5/24` continuation bounds, `Fin 4` tournament out-degree lemma, four-pointer bipartite state machine, and `n`-path convex zigzag covering.
- **Computational:** [`verify/verify_turning_codes.py`](verify/verify_turning_codes.py) ([`verify/verification-output.json`](verify/verification-output.json)) — Exact-integer standalone suite verifying `4` negative controls, parabola/cyclic equivalence (`1,980` triples on `3 ≤ n ≤ 10`, `4,164` shifts on `3 ≤ n ≤ 6`), `n ≤ 22` single-switch families, `K₄`/`K₆`/`K₈` convex decomposition censuses (`4/4`, `10/16`, `44/64` vs. cyclic terraces and Walecki relabelings), `28` general-position Walsh–Fourier configurations on `3 ≤ n ≤ 7` plus `n = 8` scalar laws, `m ∈ {4, 5, 6}` `2`-anchor survival maxima, `1`-orbit rainbow convex coverings across all `2,046` codes (`558` dihedral classes) on `3 ≤ n ≤ 12`, and constructive dyadic coverings at `n ∈ {80, 160}`.
- **Informal (paper only):** Companion `n = 8` single-scalar asymmetry formula (Remark 4.4) and open-problem boundary discussion in [`paper/turning-codes-spanning-paths.pdf`](paper/turning-codes-spanning-paths.pdf).

---

## Prior Work and Provenance

- **Source e-print and `%`-commented draft observations:** Todor Antić, Mahmoud Elashmawi, Jelena Glišić, Morteza Saghafian, Josef Tkadlec, and Carola Wenk ([`arXiv:2612.11185v1`](https://arxiv.org/abs/2612.11185v1), December 7, 2026, [`doi:10.48550/arXiv.2612.11185`](https://doi.org/10.48550/arXiv.2612.11185)) introduced turning codes of spanning paths, proved Theorems 1.1–1.7 and Proposition 1.8 (including Figure 2's `58` vs. `54` `n = 8` asymmetry witness and Figure 8's `n = 10` `L⁵R³` permutation), and posed Conjectures 4.1–4.4 in Section 4. In addition, `%`-commented draft passages in the `v1` TeX source (`combined_2612_11185.tex`, lines `392` and `1063–1173`) record coprime modular-multiplier Walecki relabelings `M_a(x) = ax mod n` (`tc:thm:multipliers`), balanced two-run `L^(n/2−1)R^(n/2−1)` when `4 ∣ n` (`tc:cor:two-runs`), the non-affine `n = 6` `LRRR` relabeling `(0, 2, 3, 5, 1, 4)`, convex Klein-`4` remarks, and an `n = 9` order-type comment; all are credited as prior source material, and convex two-run decompositions are claimed as extensions only where moving beyond `4 ∣ n` (`n ≡ 2 mod 4` antipodal terraces, odd-`m` `LᵐR^(m−2)`, and non-rotational `K₈` `C-I-C` `LLRRRR`).
- **Discrete-geometry, cyclic-descent, and terrace background:** Conjecture 4.3 generalizes the monotone and zigzag geometric path-covering problem of Adrian Dumitrescu, János Pach, Morteza Saghafian, and Alex Scott (*Combin. Number Theory* 15(1):73–88, [`doi:10.2140/cnt.2026.15.73`](https://doi.org/10.2140/cnt.2026.15.73), 2026); see also Sándor P. Fekete and Gerhard J. Woeginger ([`doi:10.1016/S0925-7721(96)00012-0`](https://doi.org/10.1016/S0925-7721(96)00012-0), 1997), Esther M. Arkin et al. ([`doi:10.1007/978-3-642-55566-4_6`](https://doi.org/10.1007/978-3-642-55566-4_6), 2003), Eyal Ackerman, Oswin Aichholzer, and Balázs Keszegh ([`doi:10.1016/j.comgeo.2008.05.004`](https://doi.org/10.1016/j.comgeo.2008.05.004), 2009), Gyula Károlyi, János Pach, and Géza Tóth ([`doi:10.1007/PL00009317`](https://doi.org/10.1007/PL00009317), 1997), and Prosenjit Bose, Ferran Hurtado, Eduardo Rivera-Campo, and David R. Wood ([`doi:10.1016/j.comgeo.2005.08.006`](https://doi.org/10.1016/j.comgeo.2005.08.006), 2006). Convex turning-code enumeration connects to cyclic descents via Sanjay Ramassamy (*Electron. J. Combin.* 25(1):P1.66, [`doi:10.37236/7145`](https://doi.org/10.37236/7145), 2018), Ivan Niven (1968), and N. G. de Bruijn (1970). Cyclic-shift decompositions on convex `K₂ₘ` connect to Walecki's construction (Édouard Lucas, 1892; Brian Alspach, *Bull. Inst. Combin. Appl.* 52:7–20, 2008; abstract complete-graph formalization pinned at [`PALOMAR-2026-11-08-000007-v1`](https://data.palomar-registry.org/entries/PALOMAR-2026-11-08-000007-v1.json), `jtraverso/walecki-decompositions`) and abelian terraces of E. J. Williams (1949), R. A. Bailey ([`doi:10.1111/j.2517-6161.1984.tb01305.x`](https://doi.org/10.1111/j.2517-6161.1984.tb01305.x), 1984; with M. A. Ollis and D. A. Preece, [`doi:10.1016/S0012-365X(02)00799-9`](https://doi.org/10.1016/S0012-365X(02)00799-9), 2003), and M. A. Ollis ([`doi:10.1016/j.disc.2005.07.007`](https://doi.org/10.1016/j.disc.2005.07.007), 2005; [`doi:10.37236/30`](https://doi.org/10.37236/30), 2013).
- **Literature & formalization search account (`2026-12-13`, archived in [`verify/prior-art-search-log.json`](verify/prior-art-search-log.json)):** Records `206` logged requests on December 13, 2026 plus an independent `gemini-4-neon` audit across the Palomar Formalization Registry API (`rev. 2642`, `2,691` entries / `1,994` projects, `0` matches on `arXiv:2612.11185` or geometric turning codes aside from independent `PALOMAR-2026-11-08-000007-v1`), `google-deepmind/formal-conjectures`, `lefttosolve2/open-math-agents`, `hexagonmath.org`, `Foundation-0/math0`, GitHub/GitLab APIs, `export.arxiv.org`, Zenodo, DataCite, Crossref, and MathOverflow; rate-limited or anti-bot-gated endpoints could not be read directly, coverage is incomplete, and priority is undetermined.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Self-frozen definitions (`TurningCodes`) and `33` target theorem statements (`sorry` placeholders, pure term-mode `Fin`/`Nat` bounds inside `def`s) |
| [`Solution.lean`](Solution.lean) & `TurningCodesLib/*.lean` | Self-contained `sorry`-free, `native_decide`-free Lean 4 formalization (`Defs`, `Foundations`, `Obstruction`, `ClassificationsSmallN`, `WalshAndBounds`, `ConvexCovering`) proving all `33` Challenge theorems and supporting engines |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration selecting all `33` target theorems in `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata (`source-based`) for the Palomar Formalization Registry |
| [`verify/verify_turning_codes.py`](verify/verify_turning_codes.py) | Standalone exact-integer verification suite, [`verify/verification-output.json`](verify/verification-output.json), and [`verify/prior-art-search-log.json`](verify/prior-art-search-log.json) |
| [`paper/turning-codes-spanning-paths.pdf`](paper/turning-codes-spanning-paths.pdf) | Compiled `amsart` mathematical paper (`15` pages, `0` warnings) |
| [`paper/turning-codes-spanning-paths.tex`](paper/turning-codes-spanning-paths.tex) | LaTeX source for `turning-codes-spanning-paths.pdf` |
| [`paper/turning-codes-spanning-paths.md`](paper/turning-codes-spanning-paths.md) | Unicode-math Markdown companion of the mathematical paper |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |

---

## Building and Verifying Locally

```bash
lake exe cache get                 # Mathlib v4.36.0 cache
lake build Challenge Solution      # 0 warnings on Solution
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
python verify/verify_turning_codes.py
```

All `33` comparator-selected theorems and unselected Lean companions in [`Solution.lean`](Solution.lean) depend exclusively on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

This formalization and companion paper were authored and maintained by **Lucas Daniel Flowers** (Purdue University, `lflowers01`; sole human author and responsible maintainer), with AI assistance from **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which carried out candidate screening, mathematical derivations, Lean 4 formalization, computational verification scripts, and manuscript drafting under the author's direction, with **Google Antigravity** (`gemini-4-neon`, Google DeepMind) conducting an independent prior-art audit and **OpenAI Codex CLI** (`gpt-6.2-sol`, OpenAI) supporting read-only pre-submission AI editorial review of the repository package. Per Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list the human author while `automation` and `review` document the automated systems' roles.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
