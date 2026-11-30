import QuiverMutation

/-!
# Axioms used by the reported theorems, part 4: Route A (wide subcategories)

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`; files `QuiverMutation/Wide/`. Run with
`scripts/check_axioms.sh 4` from `lean/`. Every line below should print
`[propext, Classical.choice, Quot.sound]` (or a subset, or no axioms at all).
-/

open QuiverMutation.ST

-- Step A: perpendicular categories are wide
#print axioms isWide_rperp
#print axioms isWide_lperp
#print axioms isWide_rperpFam
#print axioms isWide_lperpFam
#print axioms isWide_wideGen
#print axioms WideGen.le
#print axioms IsWide.im
#print axioms IsWide.pow
-- Step B: simples, Schur, filtrations
#print axioms IsWSimple.injective_of_ne_zero
#print axioms IsWSimple.surjective_of_ne_zero
#print axioms IsWSimple.bijective_of_ne_zero
#print axioms IsWSimple.homDim_eq_zero_of_not_iso
#print axioms IsWSimple.isUnit_end
#print axioms IsWide.filt_wSimple
-- Step C: the projective generator kQ and the reflection into E^⊥
#print axioms finite_qpath
#print axioms homDim_regRep
#print axioms extDim1_regRep
#print axioms isZeroRep_of_homDim_regRep
#print axioms rperp_refl
#print axioms refl_adj
#print axioms homDim_refl
#print axioms rperp_reflKer
#print axioms dimv_refl
#print axioms IsWide.refl_mem
#print axioms IsWProj.refl
#print axioms IsWProjGen.refl
#print axioms IsWide.wideGen_refl
#print axioms isWProjGen_projGenPerp
#print axioms homDim_projGenPerp
#print axioms classLat_le_sup
#print axioms classLat_inf_rperp
#print axioms classLat_rperp
#print axioms isCompl_classLat_rperp
-- Step D′: Fitting, covers, simple systems
#print axioms IsIndec.nilpotent_or_bijective
#print axioms exists_indec_cover
#print axioms exists_cover
#print axioms IsIndec.cover_factor
#print axioms IsIndec.homDim_cover_of_not_iso
#print axioms IsIndec.homDim_cover_self
#print axioms IsIndec.tdim_le_of_cover
#print axioms tdim_lt_of_ext
#print axioms IsWSimple.homDim_dvd
#print axioms Filt.dimv_eq_sum
#print axioms linIndep_wSimple
#print axioms exists_wSimple_reps
#print axioms exists_simpleSystem
-- Steps D′–E: one-step lemma, generation, Theorem W
#print axioms IsSat.inf_rperp
#print axioms wRank_inf_rperp
#print axioms generate
#print axioms perp_props
#print axioms exists_moveFront
#print axioms theoremW
-- S0: lifting visited families
#print axioms IsExcSeq.comp_perm
#print axioms liftP_of_astep
#print axioms visited_lift
-- S2: Statement S (obtuse shadow) and soundness of J, b < 0, path shadow
#print axioms shadow_of_visited
#print axioms prefix_silent_of_visited
