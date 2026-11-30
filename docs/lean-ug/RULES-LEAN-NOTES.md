# Loop-detection rules (Tier 1) Lean notes (2026-11-29)

Goals: Lemma 6.1(a) (obtuse state ⇒ finitely many real roots with bounded |ψ|, ψ ≠ 0 on real roots), rules R1
(isotropic pair) and Tri (rank-one triple) as decidable tests with soundness, and the rule-augmented program.

## Log
* Start: reading LOOP-RULES-LEAN-SCOPE.md, TERMINATION-PROOF.md §6, §10.1.
* RulesRoots.lean compiles: `PsiFinite S ψ`, `psiFinite_of_obtuse` (Lemma 6.1(a) for a reachable family, obtuse
  in some order, positive heights), `psiFinite_of_astep_obtuse`, `isRealRoot_of_astep`. Positivity of the heights
  at the obtuse state is a hypothesis (the Lean model allows height 0; the doc's states have positive heights).
* Next: RulesR1.lean (orbit of T = s_x s_y: ψ(T^k x) = ν^k ψ(x), ν = (aψx − ψy)/ψy, ν ν' = 1, |ν| ≠ 1),
  RulesTri.lean (translations by 2(w_p − w_q); bounded heights by rounding, no density), RulesProgram.lean.

## Done (std axioms; root builds; check_axioms parts 1–3 OK)

Files `lean/QuiverMutation/UserImpl/Rules{Roots,R1,Tri,Program}.lean`.
* Lemma 6.1(a): `psiFinite_of_obtuse` / `psiFinite_of_astep_obtuse` (hypothesis: positive heights at the obtuse
  state; the Lean model allows height 0).
* R1: `R1Fires U ψ C` (∃ i ≠ j, |A(C i, C j)| ≥ 3 ∧ D = 0, classical test on reals); `not_psiFinite_of_r1`
  (real roots x, y), `not_psiFinite_of_r1Fires` (AStep-reached state). Orbit T = s_x s_y, ψ(T^k x) = ν^k ψ(x).
* Tri: `TriFires U C` (decidable, integers); `not_psiFinite_of_tri` (needs ℤ-independence of the three vectors,
  `comb3_eq_zero` from det(colMat C) = ±1), `not_psiFinite_of_triFires`. Rounding instead of density/pigeonhole.
* Program: `loopBodyR` (cap test, then rules, then `descend_adjacent`), `AdjRulesRunsTo`, `AdjRunsWithRules`;
  `rules_sim`, `adjRules_true`, `adjRunsWithRules_yes` (YES sound), `adjRules_of_adjRunsTo` (same answers if
  visited heights ≠ 0), `adjRules_of_adjRunsTo_generic` / `adjRunsWithRules_of_adjRunsWith` (same answers if ψ ≠ 0
  on real roots), `adjRules_iff_of_noFire`, `adjRules_no_best_class(_capped)` (best class, good rational s: no rule
  fires on visited families and the augmented program returns True). Needed `adj_no_at_heights` /
  `adj_no_best_class_heights` (copies of `adj_no_at` / `adj_no_best_class` exporting positive heights).
* Formulation differences: (1) positivity of heights is a hypothesis of Lemma 6.1(a) and of "same answers";
  (2) NO soundness is stated as "at the best class some good rational s makes the augmented program answer True and
  no rule fire" (contrapositive of "a rule fires ⇒ not in scope"), mirroring `adj_no_best_class`; at Sage's default
  irrational s it is not covered (same gap as `adj_no_best_class`).
