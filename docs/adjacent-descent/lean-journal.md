# Lean journal — adjacent descent, PROOF.md steps 1–3 (started 2026-11-20)

## Plan
* `lean/QuiverMutation/AdjDescent/Wiggle.lean` (imports `ST.Ext1`): generic precedence for a
  "nonzero pairing" relation `R : Fin m → Fin m → Prop`:
  `precStep R x y := x < y ∧ R x y`, `Prec R := TransGen (precStep R)`,
  `WiggleAdj R a b := a < b ∧ ¬ ∃ r, Prec R a r ∧ Prec R r b`, congruence lemma.
  Milestone A: `exists_wiggleAdj_hom` for `R = modRel E` (`hom ≠ 0 ∨ ext ≠ 0`).
  Proof: Nat.find on the span `b - a`; links of a blocking chain have span `< b - a`, so they are
  Ext links (no L 4.1 needed at module level), reversed they are `homExtArrow`s; with `a → b`
  a cycle, contradicting `homExt_acyclic`.
* `AdjDescent/ClassLevel.lean` (imports `Wiggle`, `ST.Braid`): Milestone B.
  unitriangular Gram ⇒ `reflProd_eq_coxeter_of_gram` ⇒ `exists_isExcSeq_of_reflProd (k := ℚ)`;
  positive classes ⇒ `s = 0` (`SRep.cls_ne_zero`, `eq_zero_of_nonneg_of_nonpos`);
  `euler` + L 4.1 ⇒ class relation = module relation for `x < y`.
* Optional `AdjDescent/Step.lean` (imports `ClassLevel`, `NoStuck`): Milestone C.

## Log
* Read PROOF.md, ST PROGRESS (M1, M3, M5, M8, M9), Ext1/Rep/Braid/Prelim statements, NoStuck.
  Observation: at module level, L 4.1 is not needed for step 3 (the precedence already says
  `hom ≠ 0 ∨ ext ≠ 0`, minimality excludes `hom ≠ 0`). L 4.1 enters in step 2 (B).
* Milestone A done: `AdjDescent/Precedence.lean` builds; `exists_wiggleAdj_hom` axioms
  `[propext, Classical.choice, Quot.sound]`. (Named the file `Precedence.lean` to avoid confusion
  with the existing `QuiverMutation/Wiggle.lean`.)
* Next: `AdjDescent/ClassLevel.lean` (Milestone B).
* Milestone B done: `AdjDescent/ClassLevel.lean` builds first try; `exists_wiggleAdj_pos`,
  `exists_excSeq_of_gram`, `clsRel_iff_modRel` axioms `[propext, Classical.choice, Quot.sound]`.
  `#print axioms QuiverMutation.nostuck` is also clean (Dyer file has no axioms left).
* Next (C): `AdjDescent/Step.lean` importing `ClassLevel` + `NoStuck`. Plan: (C1) reflection form
  via `nostuck` (cartan pairing = companion pairing for `a < b` by `cartan_eq_companion_add` and
  the zero lower triangle); (C2) bring the pair adjacent by a linear extension of `≺` built by
  sorting on key `class(x)·n + x` (class 0: not after `a`; 1: `a`; 2: `b`; 3: after `a`, `≠ b`),
  via `ST.exists_perm_lt_iff_of_injective`; reordered Gram stays unitriangular; then state with
  `ST.hurwitz` at adjacent positions.
* Milestone C done: `AdjDescent/Step.lean` builds (one rewrite fix in `bil_cartan_eq`); all 12 main
  declarations `[propext, Classical.choice, Quot.sound]`. Contains `exists_linExt_adjacent`
  (wiggle combinatorics, linear-extension form), `isUnitri_comp_of_linExt`, `nostuck_pair`,
  `exists_wiggleAdj_step`, `exists_step` (with `ST.hurwitz` at consecutive positions).
* Next: survey `DescentT.lean`, `Functional.lean` (tits finiteness), `Axioms/Dyer.lean`
  (`dyer_simple_aux`) for the plan of the full algorithm; then PROOF.md "Lean status".
* Final: all three files build together; no forbidden tokens; axioms clean. Appended "Lean status"
  to PROOF.md. Plan for the full algorithm recorded in the final report (state `(Γ, τ)` = family +
  order so every adjacent step projects to `DStep (U + Uᵀ) ψ`; termination via
  `descent_terminates`/`dstep_transport` as in `TF.prop_descent`; endpoint via `exists_wiggleAdj_pos`
  in slice coordinates (`axis_chamber`, `SecFrame.sliceChamber`, `quiverOfGram`) + `nostuck` +
  `dyer_simple_system`; missing pieces: invariant 1 (Gram unitriangular after a Hurwitz move with
  sign flip) and real roots of `cartan B` ↦ real roots of `cartan B_Σ` under the frame matrix).

# Milestone D — full theorem at seed orders (started 2026-11-20, fresh session)

## Plan
* New file `AdjDescent/Descent.lean` (or split): `AStep U ψ` = reorder by `π` keeping the U-Gram
  unitriangular, Hurwitz move at positions `p, p+1` lowering the replaced height, `normPos`.
  Each `AStep` is a `DStep (U + Uᵀ) ψ` from `Γ ∘ (π * swap)` (positions p, p+1 of the reordered
  family). Reindexing: ReflTransGen AStep Γ0 Γ ⇒ ∃ Q, ReflTransGen DStep Γ0 (Γ ∘ Q).
* Termination: reuse `DStep.inv`, `DStep.sum_lt`, `tits`, `finite_posSys_le` with the bound
  `ev (Γ_k l) ≤ Σ ev(Γ_k) ≤ Σ ev(Γ_0)` (permutation-free), plus DInv permutation invariance.
* Obtuse: slice frame `M = w' P_σ'`; key facts `cartan B_Σ = Pᵀ (cartan B) P` (w' isometry),
  real roots reindex; apply `exists_wiggleAdj_pos` in Σ-coordinates, then `nostuck` in
  B-coordinates (no genericity needed in Σ-coordinates).
* Endpoint: from reindexed reachability, `TF.prop_descent` / `prop_descent_terminal`.

## Log
* Surveyed: `Descent.lean` (DStep, DInv, normPos, descent_terminates, dstep_transport),
  `DescentT.lean` (TF.prop_descent, axioms clean), `GenSection` (axis_chamber, SecFrame.sliceChamber
  with `quiverOfGram G_Σ = relabel σ' (secQ B k)`), `TheoremA` (quiverOfGram lemmas),
  `ST.hurwitz`. Key simplification: `cartan (secQ B k) = cartan B` (|secQ| = |B|), so
  `cartan B_Σ = (cartan B).submatrix σ' σ'` and slice coordinates of `v ∈ P = w'Δ⁺` are
  `(w'⁻¹ v) ∘ σ'`; real roots transfer by a reindexing lemma (no Π-generation argument needed).
  No genericity needed in Σ-coordinates: `nostuck` is applied in B-coordinates.
* Files planned: `AdjDescent/Moves.lean` (gram, AStep via `ST.hurwitz (U+Uᵀ)`, invariant 1,
  AStep ⇒ reindexed DStep, chain reindexing), `AdjDescent/Slice.lean` (slice coordinates),
  `AdjDescent/Correct.lean` (no stall at seed orders, `adj_descent_correct`).
* `AdjDescent/Moves.lean` builds, no warnings: `gram`, `AStep` (constructors `fwd`/`bwd`, literal
  `ST.hurwitz (U + Uᵀ) (b, p)` then `normPos` of the new vector), `isUnitri_comp_iff` (reorderings
  keeping the Gram unitriangular = linear extensions of `≺`), `isUnitri_gram_block`,
  `AStep.isUnitri` (invariant 1), `AStep.exists_dstep`, `dstep_comp_perm`, `reach_dstep`,
  `chain_dstep`. Fixes needed: `cases` on an indexed family drops the index name; `obtain rfl` with
  a proof mentioning the variable fails (destructure `Fin` instead).
* Next: `AdjDescent/Slice.lean` (isRealRoot_reindex, colMat_frame_mulVec, exists_slice_coords).
* `AdjDescent/Slice.lean` builds first try (after renaming `BΣ` → `Bs`, `Σ` is a token), no
  warnings: `isRealRoot_reindex`, `colMat_frame_mulVec`, `cartan_relabel_secQ`,
  `exists_slice_coords`.
* Next: `AdjDescent/Correct.lean`: `exists_astep_of_pos` (no stall at seed orders),
  `isUnitri_gram_start`, `reach_inv`, `terminal_obtuse_adj`, `dstep_terminal_of_obtuse`,
  `adj_descent_correct`, `exists_terminal`.
* `AdjDescent/Correct.lean` builds first try, no warnings. Main theorem `adj_descent_correct`
  (termination; terminal ⇒ unitriangular + obtuse, reindexed terminal state of the full descent,
  `L Γ i = w e_{π i}` with `P_φ = wΔ⁺`, `mutateSeq ks B = relabel π0 (quiverOfGram (gram U Γ))`),
  plus `exists_terminal`, `exists_astep_of_pos`, `reach_inv`, `terminal_obtuse_adj`,
  `dstep_terminal_of_obtuse`. All `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
  Milestone D done. Comments reworded to avoid the substring "admit".
* Optional next: `AdjDescent/Wiggles.lean` — reorderings keeping the Gram unitriangular are
  exactly the families reachable by wiggles (adjacent swaps with `G = 0`); measure
  `Σ_q q·π(q)` increases at each descent-swap (bubble sort). Closes the "stated but not proved"
  wiggle claim of PROOF.md.
* `AdjDescent/Wiggles.lean` builds (fixes: `∑ q : Fin n` binder ascription; data from `Exists`
  inside `induction`), no warnings, axioms clean: `Wiggle`, `wiggle_isUnitri`,
  `wiggles_of_isUnitri` (bubble sort, measure `Σ q·π q`), `reach_wiggle_iff`,
  `isUnitri_comp_iff_wiggles`. The step's reorderings are literally wiggle sequences.
* `isTransport_of_inLambda` (ProperOrders) is axiom-clean, so the Theorem extends to every order
  of `Λ(B^t)` exactly as `anyclass_lambda` extends `TF.prop_descent`. Next: `AdjDescent/AnyClass.lean`
  with `adj_descent_correct_lambda`.
* `AdjDescent/AnyClass.lean` builds, axioms clean: `adj_descent_correct_lambda`.
* PROOF.md "Lean status" rewritten (Theorem formalized; no gaps; notes on what the proof uses less
  of). Final check: `lake build` of Moves, Slice, Correct, Wiggles, AnyClass — success, no warnings
  from new files; no forbidden tokens; every main theorem `[propext, Classical.choice, Quot.sound]`.
  Milestone D complete. Not committed; not added to `QuiverMutation.lean`.
