# Journal N5 (HNN.lean, Tower.lean)

- 2026-11-29: start. Reading BLUEPRINT-N.md §0, §2.8, §3 N5, §5, §6. Next: read Probe6.lean.
- Read blueprint + Probe6 + Mathlib HNNExtension. Plan for HNN.lean: skip letter words; use
  `Subgroup.closure_induction_left` directly to get B-normal form `bprod h l` (left mult by of b / t / t⁻¹
  is trivial on normal forms). Violation via `List.isChain_iff_forall_rel_of_append_cons_cons`; pinch via
  `Int.units_eq_one_or`; predecessor via `List.eq_nil_or_concat'`; strong induction on length.
  towerLift: define via subtype `{F // ∀ g, F (emb g) = f g}` so the lift obligation can use emb-property.
  Next: write lean/QuiverMutation/WordProblem/HNN.lean and compile.
- Wrote HNN.lean draft; compiling with lake env lean.
- fixed simpa/of_injective φ/push Not; recompiling
- HNN.lean compiles clean (lake env lean). Next: write Tower.lean.
- Wrote Tower.lean draft; building HNN olean via lake build, then compiling Tower.
- Tower compile errors: rw fails because `(E.ext d).P`/`(E.ext d).grp` vs HNNExtension instGroup mismatch
  at reducible transparency. Fix attempt: mark `Tower.ext` @[reducible], use `exact`-style term proofs
  for lift_t/lift_of, explicit list membership handling.
- Only towerLift_letter failing (placeholder hx / motive). Fix: rw [towerLift, towerLiftAux] + explicit letter-succ eq.
- hx placeholder unassigned (proof irrelevance in isDefEq). Restructure: towerLiftAux returns subtype with BOTH emb and letter properties, side condition named via term-mode have.
- Tower.lean compiles clean with lake env lean. Next: review file, lake build targeted, #print axioms.
- Running targeted lake build for HNN + Tower.
- lake build clean. Next: #print axioms scratch file lean/scratch-N5/Axioms.lean.
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.HNN QuiverMutation.WordProblem.Tower` clean,
  no warnings. `#print axioms` (scratch-N5/Axioms.lean) on t_comm_iff, of_mem_closure_iff_of_good,
  tower_good, towerLift_letter (+ others): [propext, Classical.choice, Quot.sound].
  Deviations: none in statements. Notes: names `transport_apply`, `closure_ext` are top-level in
  `WordProblem` (literal blueprint names, not `HNNData.`/`Tower.`-prefixed). `Tower.ext` is @[reducible]
  (needed so rw/simp see through `(E.ext d).P` instances). Extra helpers: `transport_apply'`, `tower_cons`,
  `Tower.letter_mem`, `Tower.ext_emb`, `Tower.ext_letter_zero`, `Tower.ext_letter_succ`, `towerLiftAux`
  (subtype carrying emb + letter properties), `HNNGood.{bprod, exists_bprod, pinch, mem_of_bprod_eq}`.
  Letter-word step of the blueprint replaced by `Subgroup.closure_induction_left` on normal forms.
