# Journal: milestone Q3 (Tang/Core.lean, Prop 5.1 forward)

## 2026-11-29 start
- Plan: IsKp, v0; support lemmas (mulVec/budget of Kp-supported w reduce to sums over Kp); good_M6, sInc_M6;
  mates lemma (charge 0 at marker + Shape => equal coords, and equal budgets via opposite rows + budget_eq_neg);
  decomp by strong induction (base: markers force σ = 1, data => d = X; step: excess_mut, mates, pull_last, mut_mut,
  shape_pairMove / shape_pairMove' by the Bool of σ a); rowOrbit_of_reach5 via normalize_strict; reach5_iff_rowOrbit.
- Next: scratch-Q3/CoreDraft.lean.
- Draft written; compiling.
- First compile: linter section-var warnings, neg_neg in mates_budget_eq, error at line 177 (investigating).
- Fix: List.eq_nil_or_concat gives concat -> rw List.concat_eq_append; restructure section variables; neg_neg.
- Fix hτj (show + rw), step hcase at Kp level with rewrite inside pairMove result, omit lints.
- Draft compiles cleanly. Creating Tang/Core.lean, lake build.
- DONE 2026-11-29: Tang/Core.lean 315 lines; targeted build OK, warning-free; axioms standard; no sorry/axiom.
  Deviations: none in statements (IsKp/v0/good_M6/sInc_M6/decomp/rowOrbit_of_reach5/reach5_iff_rowOrbit as in blueprint;
  s0 added as abbrev; v0 defined by match). Extra: sum_I6_of_support, mulVec_of_support, budget_of_support, v0_support,
  v0_nonneg, sum_B0_row, sum_pos_B0_row, sum_mkRow_comp, mates_v_eq, mates_budget_eq, shape_source, mkRow_self_ne_zero.
