# Blueprint: the adjacent program halts on every input, with stopping rules and no cap (Lean)

2026-11-29. Paper proof: insight rounds 3–6 (`docs/adjacent-descent/PROVER-INSIGHTS.md`), summarized in
`docs/STOPPING-CONDITION.md` Part B. The CAP route (`CAP-LEAN-BLUEPRINT.md`, helper in progress) stays as a
separate, simpler path: halting by an explicit entry cap.

## Status: T1 AND T2 PROVED (2026-11-29)
T2 is `adjFull_correct`, `adjFull_false_of_cyclic` and `adjFull_correct_best` (`UserImpl/TermCorrect.lean`, commit
91cd294).

### T1
`adjFull_halts` (`UserImpl/TermFinal.lean`, commit fe00d06), with no genericity needed. Only T2 remains, waiting on
Statement S (Route A).

## T2 assembly recipe (do this when Route A's S2 lands)
* **Statement.** At the best class: `B` is mutation-equivalent to a connected wild acyclic upper-labelled `B0`,
  with `σ ∈ Λ(B)`, `SageSelected`, and `s = sageS n`. Then `AdjFullRunsWith (companionAt B σ) (sageS n) true`, and
  never `false`.
* **Pieces.**
  * **(a) The original loop returns `true`** with positive heights at visited families: `adj_sage_run`
    (`CapSage.lean`; see the proof of `adjRules_sage_noFire`).
  * **(b) No rule fires at a visited `C`.**
    * Use `allRules_contra` (`RulesGen.lean`), with `CT` the final obtuse family from `exists_final_of_true`.
    * `hprefix` is `prefix_silent_of_shadow` (`ShadowSound.lean`) applied to Route A's S2
      (`∀ S, Nonempty (Shadow U ψ (subFam C S rfl))`).
  * **(c)** `adjG_iff_of_noFire` turns the original `true` into `AdjGRunsTo … (AllRules …) true`.
  * **(d) `EigenCheck` at the best class** (one-dimensional `λ±` eigenlines). Derive it from the spectral data:
    `ρ` is simple. Check `eigenOK_unique`/`eigenOK_lambda` in `CapSage.lean`/`No.lean`; a small lemma may be
    needed.
  * **(e) "Never false".** The loop is deterministic, so it cannot return both answers.
  * **(f) Window.** `AdjWindowReturns` comes from `adj_sage_run`'s window part.

## Target theorems
* **(T1) Halting.** For every input in the program's domain, at Sage's beacon, the uncapped rule-augmented loop
  reaches `done b`. "In the program's domain" means the beacon is defined: `EigenOK`, echelon eigenvectors, and
  window data as in `AdjRunsWithRules`.
* **(T2) Correctness.**
  * `done true` implies mutation-acyclic. YES soundness is already in Lean.
  * At the best class, a mutation-acyclic input gets `true`: no rule fires, by soundness plus the best-class run
    ending obtuse (`adjRules_sage_noFire`-style).
  * With (T1), every input gets an answer, and NO answers come only from inputs that are not mutation-acyclic (at
    the best class).
* **Hypotheses:** only the definitional ones (`IsSkew`, …), as in `CapSage.lean`. No cap and no `EntryBoundOK`.

## Rule set to formalize
* **Choice:** **R = {Pair, Flip, J, path shadow (with its `b < 0` clause)}**, evaluated on height-sorted prefixes
  in state order.
* **Why this set:**
  * It is complete (rounds 5–6): `Z = ∅` is closed by Pair + Flip (R6.2), and `Z ≠ ∅` by J and path shadow
    (R4.1, R5.1).
  * Path shadow's soundness is elementary path counting, while the quotient rule (R6.1) needs singular values and
    AM–GM.
  * R1 and Tri are already in Lean, and may stay as cheap extras.

## Lean inventory (exists, standard axioms)
* **The loop.**
  * `AdjModel.lean`: `adjStep` (first-found move passing `AdjTest`), `loopBody`, `AdjRunsTo`, `adjFinal`.
  * `RulesProgram.lean`: `loopBodyR`, `AdjRulesRunsTo`, `RuleFires` (R1 ∨ Tri ∨ Pair), `rules_sim`,
    `adjRules_iff_of_noFire`, and soundness via the run's obtuse end (`ruleFires_contra`).
  * `RulesPair.lean`: `pair_pos_of_obtuse`, `pairFires_contra`.
* **Sage's beacon.** `CapGeneric.lean` and `CapSage.lean`: genericity (`sage_hgen`), and positive heights on
  visited families at the best class.
* **Representations** (`ST/`): representations of an acyclic quiver, `Hom`, `Ext¹`, the Euler formula, LES,
  subrepresentations, exceptional sequences `IsExcSeq` of shifted representations `SRep`, noncrossing families,
  Hurwitz transitivity, braid lifting, and **`speyerThomas'`** (c-vectors = classes of noncrossing families).
* **Order structure.** `neville_fn` and Theorem P (`ProperOrders.lean`), `IsTransport`, `isTransport_of_inLambda'`.
* **Roots and spectra.** `posSys_inv_finite` (finite inversion sets), sign-coherence of real roots, chain lemmas
  (`Accel.chain_not_allpos`), `coxeter_conj_of_gram`, `rho_eq_of_coxPoly_eq`, eigenvector uniqueness.

## Work packages

### WP1 Program extension (mechanical, ~250 lines)
* Add J and path shadow as state predicates on height-sorted prefixes (in state order), and add Flip as a
  predicate on the selected move. Flip needs `adjStep`'s pair, mover, pivot and `α`.
* Extend `loopBodyR`/`RuleFires`, and carry `rules_sim`, `adjRules_iff_of_noFire` and the best-class corollaries
  through.
* **Checked:** `Visited.reach` (`AdjModel.lean`) gives that every visited family is `AStep`-reachable with
  unitriangular Gram `gram U C`. A subset in state order is a principal submatrix, so `E_S` is unitriangular.

### WP2 Flip soundness (R6.2; elementary; ~600–1000 lines; previously queued)
* **Steps:**
  * `u = 2m − αp` and `p + k` lie in the positive cone between the null rays of a rank-2 subsystem with Gram
    `[[2,−b],[−b,2]]`, `b ≥ 2`.
  * Every Weyl translate has nonnegative simple coordinates (finite inversion sets plus limits of positive real
    roots).
  * Coordinate-sum descent gives `A(u, p+k) ≤ 0`.
* **Builds on:** `posSys_inv_finite` and the chain lemmas.

### WP3 Shadow existence (the key risk; decide the route first)
* **Statement S.** Take a run that ends obtuse with positive heights (a YES run at the best class). For every
  visited family `C` and every subset `S` (in state order) there are:
  * a lattice basis `σ_1,…,σ_k` of `ℤS` of target-positive roots, in some order, with
    `χ(σ_a,σ_b) = δ_ab − N_ab`, `N ≥ 0` integral and strictly upper triangular;
  * `S = Cσ` with `C ≥ 0` integral, and heights `d = ψ(σ) > 0`.
* **What uses it:** this is what J and path shadow need.
  * `J(S) = d(I−N)⁻¹dᵀ ≥ Σd² > 0`.
  * `b = tr(P₀Nᵀ) ≥ ΣN²`.
  * Path counts.
  * The `det C` matching `d_{π(i)} ≤ h_i`.
* **Route A (object level).**
  * Transport the visited families to c-vectors of seeds of the final acyclic quiver `Q_Σ`.
  * `speyerThomas'` (only if) gives noncrossing exceptional families. Positive heights force shift `0`
    (modules).
  * Then formalize the **wide subcategory generated by an exceptional sequence of modules** (Ringel/Schofield,
    Ingalls–Thomas): `k` simple modules forming a Hom-orthogonal exceptional sequence with acyclic `Ext¹`
    pattern, spanning the same lattice, with every `X_i` filtered by them.
  * **Large:** probably 1500–3000 lines on top of `ST/`.
* **Route B (root level, preferred if true).**
  * Prove directly that an exceptional sequence of target-positive roots, in the YES setting, is braid-equivalent
    (Hurwitz moves within `ℤS`, with signs) to an obtuse one, with a nonnegative change of basis.
  * Candidate proof: a height- or dimension-decreasing braid descent inside `S` that never gets stuck. Obtuse
    with unitriangular `E` gives `E = I − N`, `N ≥ 0`, automatically, and sign-coherence for the obtuse basis
    gives `C ≥ 0`.
  * Unknown whether an elementary proof exists: **a good single-goal prover target.**
* **Route C.** Prove `J(S) > 0`, `b(S) ≥ 0` and the path-shadow inequality directly, without a basis. No idea yet.
* **Decision (user, 2026-11-29): Route A.** Formalizing wide subcategories is worth having in its own right. Route
  B stays a possible shortcut if it turns up, but nothing waits on it.
* **Route A, written out in full:** `docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`. Summary below.
* **Route A sub-plan, on top of `ST/`.**
  * For an exceptional sequence of modules `(X_1,…,X_k)` (`IsExcSeq`, shift 0), define the wide subcategory
    `W(X)`: the smallest full subcategory closed under kernels, cokernels and extensions. Alternatively use the
    perpendicular-category description `W(X) = (X_{k+1},…,X_n)^⊥` for a completion.
  * Prove that `W(X)` has exactly `k` simples `σ_1,…,σ_k`, forming a Hom-orthogonal exceptional sequence whose
    `Ext¹` pattern is acyclic. So the Euler Gram is `I − N`, `N ≥ 0`, in a topological order.
  * Prove that their classes form a basis of `ℤ{[X_i]}`, and that each `X_i` has a filtration by the `σ`, so
    `C ≥ 0`.
  * Connect to the run: visited families are c-vectors of seeds of the final acyclic `Q_Σ` (transport), and
    positive heights mean modules (`speyerThomas'`, only if).
  * Plausible references: Ringel, *The braid group action on the set of exceptional sequences of a hereditary
    Artin algebra* (1994); Crawley-Boevey (1993); Schofield, *Semi-invariants of quivers* (1991, perpendicular
    categories); Ingalls–Thomas (2009).

### WP4 Path-shadow and J soundness given S (~400 lines)
* R5.1 verbatim:
  * `E⁻¹Eᵀ ∼ P₀(I−N)ᵀ`, so `b = tr(P₀Nᵀ) ≥ ΣN_ij²`, and so `N_ij ≤ m = ⌊√b⌋`;
  * `(P₀)_ij ≤ w = m(1+m)^{k−2}`;
  * a nonzero monomial of `det C` gives `d_{π(i)} ≤ h_i`;
  * hence `J ≤ Σh² + wΣh_ih_j`.
* J soundness: `J > 0` as above.

### WP5 Infinite-run structure (TERMINATION.md Thm 5.1 (a)–(c); elementary; ~500–800 lines)
* **(a) Limits.** A move lowers only the mover's height, so each particle's height is nonincreasing and has a
  limit `L_i`. Set `Z = {L_i = 0}`. Particles of `Z` move infinitely often, and their vectors go to infinity.
* **(b) Pivots.** Eventually, movers in `Z` pivot in `Z` (`αh_p < 2h_m`).
* **(c) Prefix.** Eventually the lattice `M = ℤ{γ_i : i ∈ Z}` is constant of rank `|Z|`, and `Z` is a
  height-sorted prefix.
* **Uses:** genericity of `ψ` (strict inequalities) and discreteness (finitely many roots of bounded height).

### WP6 `Z ≠ ∅` is caught (~300–500 lines)
* Once `M` is fixed, the `Z`-internal moves are unimodular basis changes of `M`.
  * `J(Z) = h_ZE_Z⁻¹h_Zᵀ` and `b(Z) = |Z| − tr(E_Z⁻¹E_Zᵀ)` are congruence invariants, hence constant.
  * Also `H(Z) = Σ_{Z}h² → 0`.
* So J fires (`J(Z) ≤ 0`), or the `b < 0` clause fires, or else the path-shadow right side
  `Σh² + wΣhh → 0 < J(Z)` and path shadow fires.
* No bound on growing pairings is needed.

### WP7 `Z = ∅` is caught by Pair + Flip (R6.2, round 3 C⁺, COMPLETENESS §20 steps 1–3; ~800–1500 lines)
* **Bounded Gram.** If Pair and Flip stay silent, descending induction bounds the full Gram:
  * at a flip with `α ≥ 2`, `A(m′,k) ≥ min(A(m,k), −2C)`;
  * at `α = 1`, the limit sum rises.
* **Lemma P.** `Aut(χ)` commutes with `c`, so it preserves the eigenlines: `λ₊Xᵀ = κλ₊`, `λ₋Xᵀ = κ⁻¹λ₋`.
* **Theorem C⁺.** If a run's χ-Gram takes finitely many values, pigeonhole gives a return `P` with `PEPᵀ = E`.
  Its scaling `κ ≠ 1` contradicts the positive limit heights (reciprocal scaling).
* **Uses:** `coxeter_conj_of_gram`, spectral uniqueness.

### Progress (2026-11-29)
* **Done.**
  * WP5 (`InfRun.lean`).
  * WP6 (`RuleInv.lean`, and `RulesGen.lean`: `silent_no_vanishing`).
  * WP1 prefix rules and the generic loop (`RulesGen.lean`).
  * WP7 Lemma P (`LemmaP.lean`).
* **In progress.**
  * WP2 Flip (CAP helper).
  * WP3 Route A (Route A helper).
* **Update.**
  * Also done: WP2 (`RulesFlip.lean`), the full rule set (`AllRules`), Lemma P's `λ±² ≠ 1` (`EigenBounds.lean`),
    WP4 (`ShadowSound.lean`: `prefix_silent_of_shadow`), and WP8 part 1 (`TermMain.lean`: `nonhalt_run`,
    `nonhalt_Zempty`).
  * **(T1) halting** = `nonhalt_Zempty` + WP7 (helper).
  * **(T2) correctness** = `allRules_contra` + `prefix_silent_of_shadow` + Statement S (Route A S2 + S0) + YES
    soundness.
  * Final glue still to do: the eigenspace check in the program definition, and genericity of Sage's beacon for
    every input that passes it.

**Open point for WP8: simplicity of `ρ`.** Lemma P is proved with two local hypotheses:
* the left `λ₊`- and `λ₋`-eigenspaces of `c` are one-dimensional;
* `λ±² ≠ 1`.

The Sage program does not check the first. Two identical disconnected rank-2 components already give a double
`ρ` with a two-dimensional eigenspace, which makes the beacon depend on Sage's basis choice. Options:
* **(a)** add a check "the `λ₊` and `λ₋` eigenspaces are one-dimensional" to the program, next to its other
  asserts, so that it is part of the program's definition rather than an explicit hypothesis;
* **(b)** restrict the halting theorem to inputs where it holds.

**Decision (user, 2026-11-29): option (a).** Add the eigenspace-simplicity check to the program model in WP8, and
ask before editing `adj.sage` itself.

`λ±² ≠ 1` should follow from `EigenOK` and `det c = ±1` (product of roots).

### WP8 Assembly (~300 lines)
* (T1): an infinite run would contradict WP5 together with WP6 or WP7.
* (T2): YES soundness, plus rules sound at the best class (Pair; Flip by WP2; J and path shadow by WP3 + WP4).
* Generic `ψ` at Sage's `s`: the M0 genericity argument (`sage_hgen`) is general. Check that it is not stated
  only at the best class.

## Order, size, risks
* **Order:**
  1. WP3 route decision, in parallel with WP5 and WP1 (independent).
  2. WP2 (helper, after CAP).
  3. WP6, WP7, WP4.
  4. WP8.
* **Size:** about 4000 lines without WP3. WP3 adds about 0–500 by route B, or 1500–3000 by route A.
* **Risks:**
  * WP3 (route).
  * WP7's descending induction (paper proof spread over three rounds; re-derive cleanly before Lean).
