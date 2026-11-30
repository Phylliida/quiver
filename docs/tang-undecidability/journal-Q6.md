# Journal: milestone Q6 (Tang/QuiverReduction.lean)

## 2026-11-29 start
- Plan: scale + T9 (gmutate_scale, grelabel_scale, scale_injective, gmutateSeq_scale), mutEquivFix_scale (generic c, c=1 on inl);
  rowGcd + T10 (dvd one way + involution; grelabel via surjectivity), helper lemmas (dvd entry, eq via antisymm, pos/le);
  Kstar, PHyp, lam, M6s, I7, M7 (+ DecidableEq I7 instance if needed), M7 entry lemmas, gcds g1-g3, hold/hfr from gcds,
  gMutEquiv_M7_iff via unfreeze_forward/backward, rowOrbit_iff_gMutEquiv, rowOrbit_iff_mutEquiv.
- Do not touch Tang/Frame.lean (other agent). Next: probe API names.
- Probe OK (dvd_antisymm_of_normalize_eq, Int.nonneg_of_normalize_eq_self, Fintype.exists_ne_of_one_lt_card, Finset.exists_ne_zero_of_sum_ne_zero); DecidableEq I7 synthesizes. Writing draft.
- Draft written; compiling.
- Fixing rowGcd_congr, explicit args in g1 gadget case and in gMutEquiv_M7_iff, lint.
- No errors; fixing lints via script.
- Draft clean. Creating Tang/QuiverReduction.lean; lake build; axioms.
- DONE 2026-11-29: Tang/QuiverReduction.lean 386 lines; targeted build OK, warning-free; axioms standard.
  Deviation (blueprint statement false as written): mutEquivFix_scale_iff needs positivity of p (scale must be injective);
  stated with hp : PHyp E p. Others: M7 uses named weight Gw p := 4 * p^2; gcd lemmas (g1),(g2) take hE : EHyp E.
