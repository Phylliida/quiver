# Quiver mutation: results

As of 2026-11-29. One short entry per noteworthy result. Lean names are in `lean/QuiverMutation/`; prover rounds
(R1–R20) are in `docs/adjacent-descent/PROVER-INSIGHTS.md`.

## Headline

**Mutation-acyclicity is decidable in polynomial time, and the proof is verified in Lean.** For every
skew-symmetric integer matrix B with n vertices and largest entry of bit size s, `decidePoly B` returns true
exactly when B is mutation-acyclic, at cost at most (n + s + 3)^272 (`mutationAcyclic_in_P`, DecideFinal.lean,
commit 6afc763).

- **Axioms:** only propext, Classical.choice and Quot.sound. `lean/scripts/check_axioms.sh` passes (229
  checks, 290 files).
- **Structure:** split into connected components; on each, run the one-vertex extension algorithm (finite/affine
  type, cost 64(n+2)^9(s+1)), otherwise the wild decider `decidePW'`.
- **Where 272 comes from:** the ACCEL-R run in the wild branch (iteration cost Z^201 × budget Z^59 × choices
  Z^6), not the certificate stage.

## Headline update 8 (2026-12-02): cost (n+s+3)⁶⁵, or 1.89·10²⁸·(n+s+3)²⁸, in Lean, using Theorem X′

**`lean/QuiverMutation/E2E/A_XN6.lean`, standard axioms only, full library build OK.** For every skew B:
* `mutationAcyclic_in_P_N6X`: `(decidePolyN6 B).val = true ↔ MutationAcyclic B` and cost ≤ (n+s+3)^65;
* `mutationAcyclic_in_P_N6X_sharp`: the same with cost ≤ 189168·10²³·(n+s+3)^28.

**Theorem X′** (`E2E/A_XFrame.lean`: `wild_frame_X`, `caps_X`) is proved in Lean. At a δ-good point of the balanced
grid with maximizing adjugate rows, the height range is ≤ XN n β = 16n(n+1)(size β + size n + 2), which is
O(n²(s + log n)), replacing the old cap 103(n+1)⁵(s+1). The proof was found by the prover and checked here; one input
was repaired, and the formal proof does without the normalization of y±.
* adj(ρ⁻¹U₀ + U₀ᵀ) = D·y⁻(y⁺)ᵀ, with D bounded below by a directed matrix-tree inequality (Schur elimination).
* The balanced rows carry the same scalar ρ^{n−1}D.
* A single δ-comparison works through the first n Coxeter iterates (Cayley–Hamilton, y⁺ of full support).
* A projective section root gives the lower bound.

**decidePolyN6** is decidePolyN5 with the balanced grid, maximizing rows (exact comparisons) and the budget XN.
* Query size: 169·Z⁴, down from 61·Z⁷.
* Query cost: 4.9·10⁷·Z¹³.
* Macro-step: Z⁶ queries, so Z¹⁹ (the PSD test is a constant times Z¹²).
* Budget: 5.1·10⁸·Z⁸ macro-steps, so a run is Z²⁷; × components gives Z²⁸.

## Headline update 7 (2026-12-01): cost (n+s+3)⁶⁷, or 5.36·10²⁰·(n+s+3)⁴⁰, in Lean

**`lean/QuiverMutation/E2E/A_CompN5.lean`, standard axioms only, strict closure 328 modules, full library build OK.**
The decider is the same `decidePolyN5`; only the bound is sharper:
* `mutationAcyclic_in_P_N5_pow67`: cost ≤ (n+s+3)^67;
* `mutationAcyclic_in_P_N5_sharp40`: cost ≤ 536016·10¹⁵·(n+s+3)^40.

**Breakdown: 40 = 1 + 11 + 9 + 19.**
* 1: the components lemma gives Σ(2m+1) ≤ 3n grid choices in all.
* 11: budget NN ≤ 1.4·10⁸·Z¹¹ macro-steps per run.
* 9: 1310·Z⁹ queries per macro-step. This is the affine-jump bisection, about Z⁷ steps, the bit size of the entry cap.
* 19: each query costs 9·10⁶·Z¹⁹.
* The PSD test is a constant times Z¹² (≈ 3.07·10¹¹·Z²⁸ as bounded) and is not the bottleneck.

## Headline update 6 (2026-12-01): cost (n+s+3)⁶⁸, or 1.65·10¹⁸·(n+s+3)⁴⁴, in Lean

**`lean/QuiverMutation/E2E/A_ClosedFinal.lean`, standard axioms only, strict closure 326 modules.** For every skew B:
* `mutationAcyclic_in_P_N5`: `(decidePolyN5 B).val = true ↔ MutationAcyclic B` and cost ≤ (n+s+3)^68;
* `mutationAcyclic_in_P_N5_sharp`: the same with cost ≤ 165387·10¹³·(n+s+3)^44.

**Change from decidePolyN4:** once per run, the n basis values ψ(e_b) are computed at a point one bisection step finer
than the cached root and rounded to about 250·Z⁹ bits. Every query is then answered with O(n) rational products, and
the dead-zone decision is proved exact (`signY_spec`, `rawOA_*_val`).
* Per-query cost: 9·10⁶·Z¹⁹, down from 3.3·10⁸·Z²⁶.
* Macro-step: Z³¹. Run: Z⁴².

(The closed-form threshold searches were not used: the affine-jump states come from per-coordinate rounding, so they
are not affine in the search parameter.)

## Headline update 5 (2026-12-01): cost (n+s+3)⁷⁴, or 7.32·10²⁰·(n+s+3)⁴⁷, in Lean

**`lean/QuiverMutation/E2E/A_CompN4.lean`, standard axioms only, strict closure 324 modules.** The decider is the same
`decidePolyN4`; only the bound is sharper:
* `mutationAcyclic_in_P_N4_pow74`: cost ≤ (n+s+3)^74;
* `mutationAcyclic_in_P_N4_sharp47`: cost ≤ 731316·10¹⁵·(n+s+3)^47.

**Why one factor goes:** a component of size m costs ≤ (2m+1)·F + G, since the grid has 4(2m+1) choices. Summing over
the components gives Σ(2m+1) ≤ 3n instead of n·(2n+1). The generic lemma `cost_compRec_le` (`E2E/A_Comp.lean`) is
parametric in the per-component decider, together with `compRec_iff` for correctness.

## Headline update 4 (2026-12-01): cost (n+s+3)⁷⁵, or 4.88·10²⁰·(n+s+3)⁴⁸, in Lean

**`lean/QuiverMutation/E2E/A_CacheFinal.lean`, standard axioms only, strict closure 322 modules.** For every skew B:
* `mutationAcyclic_in_P_N4`: `(decidePolyN4 B).val = true ↔ MutationAcyclic B` and cost ≤ (n+s+3)^75;
* `mutationAcyclic_in_P_N4_sharp`: the same with cost ≤ 487547·10¹⁵·(n+s+3)^48.

**Change from decidePolyN3:** the root t is bisected once per candidate order, at a precision covering every runner
query (`rootN`). Runner queries are then answered by one evaluation at the cached point, and all other queries fall
back to the exact `signOf`. Answers are proved equal to the exact oracle's (`oracle_data_cache`, `rawOC_seed_val`).
* Per-query cost: 3.3·10⁸·Z²⁶, down from 6.4·10⁷·Z³³.
* The PSD-test constant is rebounded as `PH.constJ35`.
* Breakdown: macro-step 4.3·10¹¹·Z³⁵ × budget 1.4·10⁸·Z¹¹ = run 6.1·10¹⁹·Z⁴⁶; × 8Z choices × n components.

## Headline update 3 (2026-12-01): cost (n+s+3)⁸¹, or 9.41·10¹⁹·(n+s+3)⁵⁵, in Lean

**`lean/QuiverMutation/E2E/A_RowsFinal.lean`, standard axioms only, strict closure 318 modules.** For every skew B:
* `mutationAcyclic_in_P_N3`: `(decidePolyN3 B).val = true ↔ MutationAcyclic B` and cost ≤ (n+s+3)^81;
* `mutationAcyclic_in_P_N3_sharp`: the same with cost ≤ 9407·10¹⁶·(n+s+3)^55.

**Change from decidePolyN2:** the wild branch computes one pair of nonzero adjugate rows (2n² exact sign queries,
cost ≤ 262156·Z²¹) and tries only the 4(2n+1) sign/grid-step choices, instead of all 4n²(2n+1). Completeness works for
any nonzero rows (`wild_frame_rows`), and soundness is unchanged. Breakdown: run Z⁵³ × 8Z choices × n components.

## Headline update 2 (2026-11-30): cost (n+s+3)⁸³, or 1.06·10²⁰·(n+s+3)⁵⁷, in Lean

**`lean/QuiverMutation/E2E/A_TwoFinal.lean`, standard axioms only, strict closure 315 modules.** For every skew B:
* `mutationAcyclic_in_P_N2`: `(decidePolyN2 B).val = true ↔ MutationAcyclic B` and cost ≤ (n+s+3)^83;
* `mutationAcyclic_in_P_N2_sharp`: the same with cost ≤ 10585·10¹⁶·(n+s+3)^57.

**Changes from decidePolyN (k = 118):**
- **(1) The two-test certificate replaces the Speyer–Thomas certificate stage.** On the final basis it finds a
  triangular order (giving an acyclic Q), checks that Q is connected and wild, and applies the λ₊ sign test (n exact
  sign queries). Soundness follows from `two_test_sound`. Its cost is ≤ 1.3·10⁸·Z³⁴.
- **(2) The runner checks the descent invariants** (norms, height range, quotient bound) before every step, so an
  accepting certificate yields a genuine root frame on any input.
- **(3) Sharpened cost accounting (A_Sharp/A_SharpC).** A macro-step costs ≤ 8.4·10¹⁰·Z⁴², a descent run
  ≤ 1.2·10¹⁹·Z⁵³, and the wild branch ≤ 1.06·10²⁰·Z⁵⁶.

**Where the exponent 57 comes from:** macro-step 42 + step budget 11 + beacon grid 3 + components 1. The single-power
form adds 26 to absorb the constant.

**Next levers:**
- cache the root approximation once per run (~Z⁴⁶ per run);
- Theorem X (step budget and all bit sizes);
- a polynomial entry cap instead of n!·DWⁿ.

## Headline update (2026-11-30): mutation-acyclicity in cost (n+s+3)¹¹⁸, in Lean

**`lean/QuiverMutation/E2E/A_DecideFinal.lean` `mutationAcyclic_in_P_N`, standard axioms only, strict closure 303
modules.** For every skew-symmetric B, `(decidePolyN B).val = true ↔ MutationAcyclic B` and
`(decidePolyN B).cost ≤ (n + size(maxAbs B) + 3)^118`. The previous `decidePoly` had exponent 272.
- **The algorithm:**
  - split into components, answering YES directly when n ≤ 2;
  - try the finite/affine decider;
  - otherwise, for each SELECT candidate order and beacon grid point, run the n⁵ batched descent computably
    (`jumpC`: affine blocks as one closed-form "phantom node" jump), checking the entry cap at every step, with fuel
    NN+2 = O(n¹⁰·s);
  - finally, run the certificate stage on the final basis.
- **Soundness** comes from the certificate alone.
- **Completeness:** on YES inputs every run stays inside its invariants (`every_run_of_yes''`: valid states, cone
  caps, bounded Euclidean quotients), and `jumpC` computes `jumpN`, which halts within NN+2 macro-steps at a
  certifying basis.
- **Where the exponent sits:**
  - one descent run costs ≤ Z⁸⁸ (Z = n+s+3);
  - the certificate stage dominates, at ≤ 37·Z¹¹⁰, through the existing root-test bound `RP_capW_le`;
  - a sharper bit-size bound for `capW` should give k ≈ 100;
  - Theorem X (`PROVER-PROMPT-XBOUND.md`) would also cut the descent budget from O(n¹⁰·s) to O(n⁶·s).

## Accelerated root descent in 3·10⁷·n⁵·(X+1) macro-steps (2026-11-30, PROVED IN LEAN)

**`lean/QuiverMutation/LinN/FinalN.lean` `linN_main`, standard axioms only, strict closure 153 modules.**
- **Statement.** Assume the descent setting (B skew, a target chamber w₀, heights ≥ h_min > 0 on positive roots), n ≥ 1 and any start state with heights ≤ H₀. Then there is a run of the batched strategy that halts at Π_φ (up to order) with at most 3·10⁷·n⁵·(log₂(H₀/h_min)+1) counted steps.
- **Counted steps:** every batch firing, every finite-component firing, one step per affine block, and every Euclidean move.
- **The reset bound** (`resets_le`, ≤ 4·10⁶n³(X+1)) and **`counted_total`** hold for every run, not only the one produced.
- **Size:** about 8,000 lines in `LinN/`.
- **Uses** the R28 local layer (`Lin28/Local*`) and the R28 strategy and termination files.
- **End to end, step level (B), PROVED** (`lean/QuiverMutation/E2E/Decide.lean` `yesN_iff`, standard axioms).
  - For every skew B: YesN B ↔ MutationAcyclic B.
  - The rule YesN splits into components and handles finite/affine type with `decideUnitC`. A wild component is
    accepted when, for some SELECT candidate order and beacon grid point, a halted run of the n⁵ strategy from the
    start basis uses ≤ NN = 4·10⁹(n+1)¹⁰(s+2) counted steps and passes the existing certificate stage.
  - `every_run_of_yes`: on YES inputs, every run stays within NN and every halted run certifies.
  - Remaining for the costed version (A): a computable step function with exact arithmetic, a bound on the steps
    inside affine blocks, bit-size caps, and cost wiring (expected exponent about 185, versus 272).

**Update (same day):** the same algorithm is shown to take 3·10⁷·n⁵·(X+1) macro-steps, by grouping resets by reference time with overlap ≤ n (`PROVER-INSIGHTS.md` RN5). The n⁶ account below remains valid.

**The descent step of the polynomial-time algorithm takes O(n⁶·X) macro-steps** (prover proof in
`prover-logs/reduce-n-power.txt`, answering `docs/adjacent-descent/PROVER-PROMPT-NEXPONENT.md`). It improves the R28
bound of 10¹³·n¹⁷·(X+1) and ACCEL-R's n¹³X², which is in Lean.
- **The strategy:** height bins processed from low to high, with batched witnessed folding (each round fires all
  positive pivots) and Euclid moves on blocked pairs. It is deterministic and polynomial-time per step.
- **The proof:** a strengthened causal chain, groups indexed by (position, anchor, failure event), a discounted
  position-wise budget, and certificate propagation driven by fairness. Details in `PROVER-INSIGHTS.md` RN.
- **R28 in Lean:** `Lin28/Final.lean` `lin28_main`, with standard axioms only and no hypotheses beyond the setting.
  Every start state has a halting run that ends at Π_φ and uses at most 10¹³n¹⁷(X+1) macro-steps.
  - The macro-steps counted are PSD-macro selections plus Euclidean moves, the ACCEL-R unit. The firings inside a PSD
    block are not counted.
  - Converting to the four primitive step types needs the fold-cost tool (F), which is not formalized.
- **Formalization of n⁵/n⁶** (`lean/QuiverMutation/LinN/`, standard axioms):
  - **Proved:**
    - the ADE root count `card_S_le` (|Φ⁺| ≤ 4r² for positive definite matrices; a mod-2 argument for r ≤ 8 and an
      A/D structure theorem for r ≥ 9, so no E₈ count);
    - batched folding with `fairness`;
    - `phase_cost_six`;
    - the discounted budget;
    - `geometric_count`.
  - **Conditional on bundled interface hypotheses** that the strategy must supply: certificate propagation
    (`cert_count`) and the strengthened causal chain (`causal_chain_N`).
  - **Abstract totals:** `macro_total_n5`.
  - **Missing:** the state-level batched strategy and the group lemmas (assembly).
  - R28's local layer (`lean/QuiverMutation/Lin28/Local*`, hypothesis-free) carries over. The n⁶ proof
  additionally needs the ADE root count |Φ⁺| ≤ 4r².

## Decidability via frames modulo the Coxeter shift (2026-11-30, Lean + draft)

**Mutation-acyclicity is decidable by testing finitely many root frames on their whole Coxeter orbits**
(`framesYesAll_iff`, `Frames/DecideAll.lean`; draft `writeup/frames-decidability.tex`, 11 pp). The idea came from
prover round 26 (`prover-logs/prover-logs-26.txt`).
- **The procedure.** Box search with `|b_ij| ≤ 2`. Otherwise, for each order σ:
  - list the targets Q: upper labelled, connected and wild, with the same Coxeter polynomial, and with
    `Σ b² ≤ n + tr c` (the trace bound);
  - list the normalized frames L: `LᵀU(Q)L = U`, columns real roots, `ρ⁻¹ < Σ|ℓ⁺(Le_k)| ≤ 1`;
  - test whether some `gΦ^mL` passes Speyer–Thomas.
- **Proof.**
  - Soundness is `theoremA_core`.
  - **Completeness is trivial:** the seed's c-vector frame passes at m = 0 (`seed_frame`). There is no τ-shift.
  - Finiteness uses the slice-chamber height `φ_u` (`axis_chamber`) together with `ab = κ_Q` (`lemma_ab`).
  - **The window is effective:** the inversion set of Φ is {P_m} (`lemma_inv`, `lemma_stable`), so once the signs
    reach their eventual pattern they stay (`prop_window`).
- **Explicit bounds** are in `Frames/Effective.lean`: `thm_finite`, `cor_height` and `prop_window`, matching the paper
  one to one.
- **Dependencies.** 1,660 lines in total. All standard axioms. The closure contains no Select*, Wide, CAP or Term
  files. The logical dependencies exclude the τ-shift development (77 modules).

## A readable decidability proof (2026-11-29, Lean + draft)

**Mutation-acyclicity is decidable by testing finitely many "acyclic models"** (`readableYesAll_iff`,
`Readable/Decide.lean`; draft `writeup/readable-decidability.tex`).
- **The procedure.** Box search with `|b_ij| ≤ 2`, or: for some order σ, some candidate `(N, S)` compatible with the
  start family (a finite set, by `cand0_finite`) passes the Speyer–Thomas test at the first coherent Coxeter time
  `m*`.
- **Proof.** Soundness is `theoremA_core`. Completeness uses `select_exists_lambda_cls` (τ-shift), `axis_chamber`
  (the slice chamber, via the arrow inequality) and `window_plus`. Halting is `readable_halts`.
- **Light dependencies.** 678 new lines. No descent is used, and the import closure contains no Route A, CAP or
  termination files (`scripts/check_closure.py`).

## The simple-basis search rule (2026-11-29, Lean)

**A constant-free stopping rule that alone makes the adjacent program halt with correct answers.** The rule came from
prover round 25 and is formalized in `UserImpl/Search*.lean` (1,234 lines; blueprint `docs/lean-ug/SEARCH-RULE-BLUEPRINT.md`).
- **The rule.** It keeps the set of surviving candidates `(N, S)`: integral `S` with `Sᵀ(1−N)S = U`, where `N ≥ 0`
  is strictly upper triangular and `ψS⁻¹ > 0`, and every visited vector so far is nonnegative in the basis given by
  `S`. It answers NO when the set is empty.
- **Soundness:** `cand_of_obtuse`. The final simples survive, by `visited_lift`.
- **Halting:** `sRunsTo_halts`.
  - Finitely many candidates exist, by `cand0_finite`: the trace bound limits `N`, connectivity and wildness come
    from `EigenCheck`, and `d` is recovered from one row via Ringel's positive eigenvectors.
  - Each candidate dies on an infinite run (`cand_dies`).
- **End to end:**
  - `adjS_correct`: the program halts, and every YES answer is correct;
  - `adjS_false_of_cyclic`: on a mutation-cyclic input it answers NO;
  - `adjS_correct_best`: at the best class it answers YES and never NO, with the search rule alone or together
    with all the structural rules.

## Wild branch

**Connected inputs whose acyclic seed is wild are decided by `decidePW'` in polynomial time, sound and complete
(Lean).** Its cost is at most 2^19(n+1)^18(s+1)^3 + (n+s+3)^269 + (n+s+3)^122.

- **Order selection (SELECT).** At most one candidate order; cost ≤ 2^19(n+1)^18(s+1)^3, and every integer
  handled has ≤ 4(n+1)^3(s+1)+1 bits (SelectCost.lean).
- **Spectral data and grid.** Eigen-covectors λ± come from adjugate rows. The functionals
  ψ_j = s_jλ₊ + s_j⁻¹λ₋ with s_j = ρ^{j/(2n+1)}, times 4 sign choices, give 4(2n+1) runs. One run is
  guaranteed good (`psiF_phiU`, `exists_good_grid`).
- **Accelerated descent (ACCEL-R).** Pair and reduction macro-steps reach the simple system in
  nX + (nX+1)Σ_r U_r(X) macro-steps. Computable with exact sign oracles, with cost bounded on every input.
- **Uniform growth, classification-free.** Every non-PSD principal subset contains a witness with ≤ 10 nodes and
  weights ≤ 231 (`pattern_lemma`). That gives a polynomial reduction strategy without the Dynkin/affine
  classification.
- **Fueled affine macro.** Closed-form jumps through affine parabolics (alcove folding), with cost on every input.
- **Certificate stage.** The least exponent m with Coxeter-power sign coherence, then the exact Speyer–Thomas
  check (CertStage.lean).
- **Polynomial real-root test (R14).** It replaces the exponential descent in the checker.
  - Phases: T = {i : (Bx)_i ≤ (2+ε)x_i}, fold each PSD component of T, log potential.
  - The gap ε < 1/231 comes from the pattern lemma, so no classification is needed.
  - Cost ≤ (n+2)^57(n+s+2)^3 (`rootTestC_iff`, `cost_rootTestC_le`, RootTest*.lean).

## Finite/affine branch

**The one-vertex extension algorithm decides inputs of finite or affine type in at most 64(n+2)^9(s+1) steps,
with a classification-free proof (Lean, `decideUnitC`).** Soundness needs no theorem: a final acyclicity check
certifies YES.

- **Seven's companion facts, from Theorem P.** The c-vector Gram matrix is an admissible quasi-Cartan companion
  (`cGram_admissible`). It is PSD in finite/affine type, so every seed has |b_ij| ≤ 2 (`abs_B_le_two`).
- **Uniqueness without connectivity.** Admissible companions agree up to simultaneous sign changes
  (`admissible_unique`), via a mod-2 coboundary with one root per component.
- **Blocking cycles.** A positive vertex with a nonzero strict ancestor closes a non-oriented chordless cycle
  through the inserted vertex (`ancestor_cycle`). That cycle carries an isotropic vector (`blocking_radical`).
  This also fixed a gap in the original sketch: positive vertices below the blocking vertex.
- **Isotropic invariant.** "Every nonzero isotropic vector has nonzero v-coordinate" survives every mutation away
  from v (`rad_mutateSeq`). It gives PD off v, corank ≤ 1, and transfer to the pivot. It holds at some vertex of
  every finite/affine seed (`rad_base`).
- **Pivot.** At a block, the explicit companion Dmat is the true one up to signs (`pivot_aT`). This form survives
  the second source game (green keeps signs, red flips), which never blocks (`dform_mutate`, `game2_noblock`).
- **Restriction.** Intermediate games on proper vertex sets reduce to full games on restricted matrices. There
  the Cartan form of the acyclic part is PD (`cartan_restrict_pd`).
- **Linear independence of c-vectors** (`cvec_indep`), and full support of isotropic vectors of a connected PSD
  Cartan form (`isotropic_full_support`).

## Spectral and arithmetic results

**Every wild Coxeter transformation has spectral radius ρ ≥ 1 + 1/231, with a classification-free proof (Lean,
`SpectralData.rho_ge_gap`, WildGap.lean).** The pattern-lemma witness serves as a not-positive certificate for
A(t) = tU + Uᵀ at t = 1 + 1/231.

- **Polynomial certificate exponent.** The least exponent is ≤ 820(n+1)^3(size β + 1); before, it was
  exponential (`least_thr_le_mGap`, WildGapCert.lean). **Now in Lean (2026-12-11):** with the endpoint threshold
  H^{3n} < ρ^{2m}, the least certificate exponent is ≤ 7n⌈log₂H⌉ ≤ 7n²(size n + size β + 1), H = n!(2(β+1))^n
  (`CertStage.least_cert_exp`, SpecBounds/CertStageE.lean; the 7 uses McMullen's Lehmer gap; the paper's 241 is
  also proved). The library's original threshold exponent is Θ(n³ log β / log ρ) and cannot meet this bound.
- **Endpoint bounds (R15), in Lean** (`Endpoint.adj_eq`, `endpoint_upper/lower/ratio`, `mahlerProd_cox_le`).
  - adj(c − xI) = (−1)^{n−1}adj(Uᵀ + xU)U, so adjugate coefficients are ≤ H.
  - Nonzero values at ρ^{±1} lie in [H^{−2(n−1)}, H^n] (Mahler measure).
  - Entries of c^m have O(n²(L + log n)) bits.
- **General Perron gap (R15.2).** log₂ρ ≥ 1/(18n²) for any simple, strictly dominant real root ρ > 1 of a monic
  integer polynomial (Vandermonde and Frobenius argument).
- **Base-field sign tests (R16).** For odd q, sgn(u+v) = sgn(u^q + v^q), so every linear sign query is
  sgn F(ρ) for an integer polynomial F, in a field of degree ≤ n. The precision is unchanged; quadratic queries
  need a square root.
- **McMullen's bicolored bound** (Publ. IHÉS 2002, Thm 5.1). Combined with ν ≥ 2 + 1/231 it should give
  ρ ≥ 1.1406. One step is still to be verified.

## Descent analysis

**Accelerated root descent is linear in X = log₂(H₀/h_min) on four large classes; the general case is open (paper
proofs, R17–R20).** The proved general bound is about n^13 X^2, while the data show at most 1.62(X+1)
macro-steps.

- **Multiplicities in {0} ∪ ℤ_{≥3}:** plain largest-decrease descent takes ≤ n²(X+1) moves, by a depth
  certificate in which coordinates double.
- **No affine principal submatrix:** "first positive pair, reflect the taller vector" takes ≈ 355n⁴X single moves
  (gallery distance). This is close to the adjacent program's own rule.
- **Rank 3, affine included:** ≤ 62X + 11 macro-steps, using a repair move after each blocked reduction.
- **Positive semidefinite forms:** ≤ 6n³(X+1), via the finite-component lemma (≤ 4d⟨u_C,u_C⟩ firings per
  definite component).
- **Block bound (any form):** a simple-root descent has O(nX/log(513/512)) PSD stretches, with no factor for the
  number of witnesses.
- **Three global potentials:** height Ψ, weighted 𝓛 (firings keep F = Σb_ih_i fixed), and coordinate Q (no
  macro-step raises a coordinate). Together they pay for all but the triply small firings.
- **Lower bound for local charging:** a rank-3 forced reduction of L firings lowers Ψ by < 4^{−L}. So
  reductions must use credit from earlier steps.
- **Kronecker lower bound:** a rank-3 quiver needs ≈ M/2 single moves, so acceleration is unavoidable on affine
  pieces.

## The adjacent-descent program

**The user's first-found adjacent descent is proved sound on YES answers and correct at the best order class
(Lean). It is fast in practice but cannot be polynomial as written.**

- **Lean (UserImpl/, AdjDescent/).**
  - The capped program always halts (`adj_capped_halts`).
  - Its YES answers are always correct (`adj_yes_capped`).
  - The descent at the best class reaches the slice chamber (`adj_descent_correct`, `theoremB_at_adj`).
  - **The entry bound is now proved** (CAP M0–M11, 2026-11-29, `UserImpl/Cap/CapFinal.lean`):
    `entryBoundOK_capE` is unconditional, with `capE n β = (n(1+β))^⌈c(n)⌉`.
  - At Sage's default `s`, the capped program, with or without stopping rules, returns `True` and never `False`
    at the best class. The only hypotheses are definitional (`adjRunsWithRules_sage_capE_true`, `…_not_false`).
  - **Termination without a cap, proved in Lean (2026-11-29).** `adjFull_halts` (`UserImpl/TermFinal.lean`).
    * **Statement:** the program with all stopping rules (R1, Tri, Pair, Flip, J, `b < 0`, path shadow), no
      entry cap, and the eigenspace check halts for every `s > 0` and every eigen data Sage can return.
    * **Ingredients:**
      * the structure of infinite runs (WP5);
      * silent prefix rules exclude vanishing heights (WP6);
      * Flip soundness (WP2);
      * Lemma P, `|λ₊| > 1 > |λ₋|`, and Theorem C⁺ with the bounded-Gram induction (WP7).
    * **Hypotheses:** none on the beacon (no genericity needed).
    * **Correctness (T2), proved in Lean (2026-11-29)** (`UserImpl/TermCorrect.lean`):
      * `adjFull_correct`: on every input, the program halts, and every YES answer is correct.
      * `adjFull_false_of_cyclic`: on a mutation-cyclic input it answers NO.
      * `adjFull_correct_best`: at the best class (Sage's `s`, all rules, no cap) it answers YES and never NO.
      * `adjFullRunsWith_sage_iff_adj`: the answers agree with the original program.
      * The key input is Statement S, via wide subcategories (`Wide/`, about 2,550 lines; Theorem W,
        `visited_lift`, `shadow_of_visited`). With WP4, it makes J, `b < 0` and path shadow sound at every visited
        family.
- **Halting with structural rules (paper, insight rounds 3, 5, 6).** Every run halts on every input, with no cap.
  - Minimal complete set: Pair + the quotient rule on prefixes (with its `J ≤ 0`, `F < r` clauses) + Flip.
  - Equivalent set: Pair + ICC + J + path shadow.
  - The rules never change an answer of a halting run.
  - The only explicit step bound is tower-type.
- **Loop rules in practice.** Tri stops the Markov-type loops at step 0. The six certified infinite runs (ranks
  5–10) stop within 13 steps, and the 129 loop suspects within 25. The rules never fire on the 317 YES runs tested.
- **Rule soundness by dependency** (`docs/adjacent-descent/LOOP-RULES-LEAN-SCOPE.md`).
  - Tier 1 is self-contained: Lemma 6.1(a), R1, Tri, R2.
  - Tier 2 is elementary: the pair rule D ≤ 0, and the flip rule.
  - Tier 3 needs wide subcategories: J, path shadow, R3.
  - Tier 1 is being formalized (RulesRoots/R1/Tri.lean).
- **Lower bound.** U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]] needs k/2 + 1 moves under any move rule. So no
  move-by-move algorithm is polynomial in log M.
- **Practice.** ≤ 20 steps on random inputs with entries up to 4·10^12. Step counts track mutation distance, not
  entry size.
- **Beacon genericity.** s² = 2^{1/(n+1)} has degree n+1 > [ℚ(ρ):ℚ], so the beacon never lies on a wall.

## Structural theorems from earlier work

**The polynomial algorithm rests on a monotonicity theorem for the transjective component (Theorem M) and on
exact Speyer–Thomas certificates (Theorem A).** Details are in `writeup/acyclicity.tex`.

- **Theorem M (monotonicity).** For a connected wild acyclic Q₀ with Perron-functional ratio u = p/q: if X ≇ Y
  in the transjective component and Hom(X,Y) ≠ 0, then u(X) > u(Y). Hence every axis chamber is a slice chamber.
- **Theorem A (certificates).** A YES answer exhibits an acyclic Q_Γ with an exact integer certificate. Its
  validity rests only on Speyer–Thomas and the c-vector formula for exchange matrices. Formalized, with
  Speyer–Thomas itself in ST/.
- **Theorem B/B′ (completeness).** The idealized algorithm, and the axis walk, answer YES on every connected
  mutation-acyclic input.
- **Theorem P (proper orders suffice).** The closure of every seed order is the totally proper cyclic ordering
  of Fomin–Neville. So one order per class of Λ(B) suffices; this was formerly an axiom, now a Lean theorem.
- **Seven's signed cycle count.** On every chordless cycle the signed count of positive companion entries is 1,
  −1 or 0 for forward, backward or non-oriented cycles (`cntA_chordless`).
- **Selection.** For wild inputs exactly one class O⁺ of Λ(B) passes the λ₊ sign test, computable in
  polynomial time. Its failures are NO certificates that do not use Theorem M.
- **Theorem D (decidability).** A bounded axis walk decides in (n(1+β))^{8n^5} operations, improved to
  (n(1+β))^{6n^4} by a depth potential. Mutation equivalence is decidable when one quiver is mutation-acyclic
  (`decideME`).
- **Small seeds.** A mutation-acyclic B has an acyclic seed with entries ≤ n + n(1+β)^n (`smallSeed`).
- **Indefinite implies wild.** If the Cartan form is not PSD, the Coxeter polynomial has a root > 1, with no
  Perron–Frobenius needed (`isWild_of_bil_neg`).
- **Connectivity** is mutation-invariant (`isConnected_of_mutateSeq_eq`), and mutation-acyclicity splits over
  components (`mutationAcyclic_iff_split`).

## Open questions

**The main open question is a macro-step bound linear in X for the descent in every rank and type, which would
cut the exponent 272.** Prompts are in `docs/adjacent-descent/`.

| Question | Prompt | State |
| --- | --- | --- |
| Some descent strategy reaches Π_φ in c·n^k(X+1) macro-steps for every A | PROVER-PROMPT-DESCENT.md (v5) | Four classes settled; the triply small firings remain |
| A single input-computable parameter with log(1/δ) ≤ poly(n, L) replaces the grid | PROVER-PROMPT-SINGLE.md | Beacon is generic; margin open (transport L unknown) |
| The whole procedure in Õ(n^8 L^2) bit operations | PROVER-PROMPT-PRACTICAL.md (v3) | Exponent m and sign tests done; descent and entry sizes open |
| First-found adjacent descent with affine jumps is polynomial | not yet written | Linear in X without affine pieces (descent results) |
| Entry sizes along the descent: O(n²L) bits in place of 6n^5 L | not yet written | Bounds predate the spectral gap |
| Mutation equivalence in polynomial time (labelled), or via graph isomorphism (unlabelled) | paper planned | Reduction to certificates, reflection classes and GI |
| A classification-free ν ≥ ν(E₁₀) would give Lehmer's number as the exact gap | none | Proved: ν ≥ 2 + 1/231 |

## Update: loop rules in Lean (2026-11-29, commit ed2c154)

**The adjacent program's loop-detection rules R1 (isotropic pair) and Tri (rank-one triple) are proved sound in
Lean.**
* Lemma 6.1(a): an obtuse end makes ψ generic with finitely many real roots of bounded height
  (`psiFinite_of_obtuse`).
* The rule-augmented program `AdjRunsWithRules` returns the original answer whenever the original halts, and its
  YES answers are sound.
* At the best class and a good rational `s`, no rule fires on mutation-acyclic inputs.
