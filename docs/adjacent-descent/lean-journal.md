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
