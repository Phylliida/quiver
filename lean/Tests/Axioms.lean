import QuiverMutation
import QuiverMutation.UserImpl.No
import QuiverMutation.AdjDescent.Correct
import QuiverMutation.AdjDescent.AnyClass
import QuiverMutation.AdjDescent.Wiggles
import QuiverMutation.FK.Main

/-!
# Axioms used by the reported theorems

Run from `lean/`: `lake env lean Tests/Axioms.lean`. Since 2026-11-20 (axiom-removal milestone M-A8)
every line below should print `[propext, Classical.choice, Quot.sound]` (or no axioms at all).
The two checks at the end fail with an error otherwise:
* `#check_no_axioms`: no constant of a `QuiverMutation.*` module is an `axiom`, and the axioms
  reachable from all of them together are among Lean's standard three (the imports above cover
  every module of the library);
* the source scan: no line of a `.lean` file under `QuiverMutation/` starts with `axiom`.
-/

open QuiverMutation
#print axioms exchange_eq_cT_mul_mul_c
#print axioms Certificate.Valid.mutationAcyclic
#print axioms Certificate.check_sound
#print axioms Certificate.check_complete
#print axioms cert33_check
#print axioms B33_mutationAcyclic
#print axioms B33_mutationAcyclic'
#print axioms mutationAcyclic_of_decideMA
#print axioms decideMA_iff
#print axioms mul_reflProd_simple
#print axioms companion_mul_coxeter
#print axioms sum_sq_le_trace
#print axioms theoremA
#print axioms QuiverMutation.DerivedModel.theoremM
#print axioms QuiverMutation.DerivedModel.kronecker_lemma
#print axioms QuiverMutation.tits
#print axioms QuiverMutation.DerivedModel.theoremB
#print axioms QuiverMutation.cor_class
#print axioms QuiverMutation.DerivedModel.intermediate_section
#print axioms QuiverMutation.DerivedModel.intermediate_cross
#print axioms QuiverMutation.standard_axis
#print axioms QuiverMutation.TF.theoremBp
#print axioms QuiverMutation.lorentz
#print axioms QuiverMutation.nostuck
#print axioms QuiverMutation.DerivedModel.prop_descent
#print axioms QuiverMutation.wild_small
#print axioms QuiverMutation.smallSeed
#print axioms QuiverMutation.smallSeed_finite
#print axioms QuiverMutation.gstar
#print axioms QuiverMutation.gset
#print axioms QuiverMutation.Depth.depth_bound
#print axioms QuiverMutation.Depth.rays
#print axioms QuiverMutation.TF.theoremBp_reject
#print axioms QuiverMutation.DerivedModel.anyclass
#print axioms QuiverMutation.DerivedModel.depth_order
#print axioms QuiverMutation.weights_le_two_of_psd
#print axioms QuiverMutation.decideME_iff
#print axioms QuiverMutation.thmP
#print axioms QuiverMutation.lambda_nonempty
#print axioms QuiverMutation.InLambda.swap
#print axioms QuiverMutation.anyclass_lambda
#print axioms QuiverMutation.isTransport_of_inLambda'
#print axioms QuiverMutation.corR2
#print axioms QuiverMutation.triK_mutationAcyclic
#print axioms QuiverMutation.triK_descent_long
#print axioms QuiverMutation.lowerbound
#print axioms QuiverMutation.lowerbound_solver
#print axioms QuiverMutation.fn_wiggle
#print axioms QuiverMutation.IsPerronVec.rotO
#print axioms QuiverMutation.perron_rule
#print axioms QuiverMutation.perron_unique
#print axioms QuiverMutation.windingorder_sound
#print axioms QuiverMutation.windingorder_complete
#print axioms QuiverMutation.DerivedModel.generic_of_obtuse
#print axioms QuiverMutation.DerivedModel.lemR1
#print axioms QuiverMutation.triK_inLambda
#print axioms QuiverMutation.triK_transport
#print axioms QuiverMutation.gmat_transpose_mul_cmat
#print axioms QuiverMutation.dualBasis_spec
#print axioms QuiverMutation.seed_of_frame
#print axioms QuiverMutation.select_pass_cls
#print axioms QuiverMutation.perron_line
#print axioms QuiverMutation.select_unique_cls
#print axioms QuiverMutation.tauShift
#print axioms QuiverMutation.select_exists_cls
#print axioms QuiverMutation.signstable_plus_cls
#print axioms QuiverMutation.perronNO_cls
#print axioms QuiverMutation.select_exists'
#print axioms QuiverMutation.perronNO'
#print axioms QuiverMutation.perron_line_minus
#print axioms QuiverMutation.select_pass_minus_cls
#print axioms QuiverMutation.select_exists_minus_cls
#print axioms QuiverMutation.select_unique_minus_cls
#print axioms QuiverMutation.perronNO_minus_cls
#print axioms QuiverMutation.select_exists_minus'
#print axioms QuiverMutation.perronNO_minus'
#print axioms QuiverMutation.isWild_of_not_psd
#print axioms QuiverMutation.leftEnd
#print axioms QuiverMutation.dual_at_prefix
#print axioms QuiverMutation.chain_sub_cls
#print axioms QuiverMutation.chain_sup_cls
#print axioms QuiverMutation.deep_ratio_cls
#print axioms QuiverMutation.chain_minus_cls
#print axioms QuiverMutation.initSeg_card_le
#print axioms QuiverMutation.slopeRef_exists
#print axioms QuiverMutation.DerivedModel.gnon_iff_gnonI
#print axioms QuiverMutation.chain
#print axioms QuiverMutation.exists_normPair'
#print axioms QuiverMutation.neville_fn
#print axioms QuiverMutation.cntA_chordless
#print axioms QuiverMutation.igusaSchiffler_nondeg
#print axioms QuiverMutation.seedGram
#print axioms QuiverMutation.seedOrder
#print axioms QuiverMutation.thmP
#print axioms QuiverMutation.decideMA'_iff
#print axioms QuiverMutation.arrow_ineq
#print axioms QuiverMutation.secFrame_exists
#print axioms QuiverMutation.SecFrame.sliceChamber
#print axioms QuiverMutation.axis_chamber
#print axioms QuiverMutation.slice_pset'
#print axioms QuiverMutation.posSys_phiU'
#print axioms QuiverMutation.pq_ne_zero
#print axioms QuiverMutation.perron_regular'
#print axioms QuiverMutation.TF.prop_descent
#print axioms QuiverMutation.TF.walk_inc_reaches
#print axioms QuiverMutation.TF.standard_axis
#print axioms QuiverMutation.relSeed
#print axioms QuiverMutation.slopeRef_within
#print axioms QuiverMutation.wild_small_at
#print axioms QuiverMutation.tu_arrow
#print axioms QuiverMutation.theoremB'
#print axioms QuiverMutation.select_pass'
#print axioms QuiverMutation.select_unique'
#print axioms QuiverMutation.select_pass_minus'
#print axioms QuiverMutation.select_unique_minus'
#print axioms QuiverMutation.TF.anyclass
#print axioms QuiverMutation.TF.depth_order
#print axioms QuiverMutation.TF.lemR1
#print axioms QuiverMutation.TF.generic_of_obtuse
#print axioms QuiverMutation.hasGVecAt_init_unique
#print axioms QuiverMutation.hasGVecAt_init_gmat
#print axioms QuiverMutation.coherent_neg_round
#print axioms QuiverMutation.dvec_sign
#print axioms QuiverMutation.dvec_isRealRoot
#print axioms QuiverMutation.axisFacts
#print axioms QuiverMutation.perron_regClass
#print axioms QuiverMutation.TF.theoremB
#print axioms QuiverMutation.DerivedModel.T_cls_inj_of_classes
#print axioms QuiverMutation.DerivedModel.T_ne_sh_of_classes

-- headline theorems (M-A8 acceptance)
#print axioms QuiverMutation.speyerThomas
#print axioms QuiverMutation.decideSimpleC_iff
#print axioms QuiverMutation.tauShift_of_tclassSep
#print axioms QuiverMutation.UserImpl.yes
#print axioms QuiverMutation.UserImpl.no
#print axioms QuiverMutation.UserImpl.no_best_class
#print axioms QuiverMutation.AdjDescent.adj_descent_correct
#print axioms QuiverMutation.FK.fuKeller_gvec_mutation_of_SC
-- polynomial-time track (2026-11-28): Conjecture UG and ACCEL-R with honest macro-steps
#print axioms QuiverMutation.UGPattern.pattern_lemma
#print axioms QuiverMutation.UGPattern.ug_strategy_uncond
#print axioms QuiverMutation.UGFinite.play_length
#print axioms QuiverMutation.Accel.red_ug
#print axioms QuiverMutation.Accel.pd_play_length
#print axioms QuiverMutation.Accel.accel_run_poly
#print axioms QuiverMutation.Accel.accel_poly'
#print axioms QuiverMutation.Accel.accel_at_good'
#print axioms QuiverMutation.Accel.accelC_tr
#print axioms QuiverMutation.Accel.accel_input_run
#print axioms QuiverMutation.Accel.hcap_in
#print axioms QuiverMutation.Accel.accel_input_good
#print axioms QuiverMutation.Accel.cost_reduceC_le
#print axioms QuiverMutation.Accel.cost_accelC_le
#print axioms QuiverMutation.Exact.cost_lin_le
#print axioms QuiverMutation.Exact.cost_quad_le
#print axioms QuiverMutation.Affine.affMacro_affSpec
#print axioms QuiverMutation.Affine.affMacro_tr
#print axioms QuiverMutation.Accel.accel_input_affine
#print axioms QuiverMutation.Accel.accel_input_affineF
#print axioms QuiverMutation.Accel.cost_accelC_affF
#print axioms QuiverMutation.seed_oracle_inputs
#print axioms QuiverMutation.Caps.caps_closed_height
#print axioms QuiverMutation.Caps.size_BnC
#print axioms QuiverMutation.seed_run
#print axioms QuiverMutation.CertStage.cert_stage
#print axioms QuiverMutation.CertStage.cert_stage_plus
#print axioms QuiverMutation.CertStage.cert_stage_minus
#print axioms QuiverMutation.select_stage
#print axioms QuiverMutation.DecideW.decidePW_sound
#print axioms QuiverMutation.DecideW.decidePW_complete
#print axioms QuiverMutation.DecideW.cost_decidePW_poly
#print axioms QuiverMutation.SelC.cost_candidatesC_le_monomial
#print axioms QuiverMutation.SelC.cost_decidePWS_le
#print axioms QuiverMutation.Affine.cost_affMacroF_le_poly
#print axioms QuiverMutation.Affine.affMacroF_affSpecH_le
#print axioms QuiverMutation.psiF_phiU
#print axioms QuiverMutation.exists_good_grid

open Lean Elab Command in
/-- No `axiom` declaration in a `QuiverMutation.*` module, and only Lean's standard axioms are
reachable from its constants (union over all of them, by `collectAxioms`). -/
elab "#check_no_axioms" : command => do
  let env ← getEnv
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut own : Array Name := #[]
  let mut all : NameSet := {}
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (env.header.moduleNames[idx.toNat]!).getRoot == `QuiverMutation do continue
    count := count + 1
    if ci matches .axiomInfo _ then own := own.push n
    for a in (← collectAxioms n) do all := all.insert a
  unless own.isEmpty do throwError "axiom declarations in QuiverMutation: {own}"
  let axs := all.toArray.qsort Name.lt
  let bad := axs.filter (!std.contains ·)
  unless bad.isEmpty do throwError "non-standard axioms reachable from QuiverMutation: {bad}"
  logInfo m!"{count} QuiverMutation constants; axioms used by any of them: {axs.toList}"

#check_no_axioms

/- No line of a source file under `QuiverMutation/` starts with `axiom` (cf.
`grep -rn '^axiom\|^\s*axiom ' QuiverMutation/`). -/
#eval show IO Unit from do
  let dir : System.FilePath := "QuiverMutation"
  unless ← dir.isDir do throw <| IO.userError "run from lean/: QuiverMutation/ not found"
  let files ← dir.walkDir
  let mut nfiles := 0
  let mut bad : Array String := #[]
  for f in files do
    if f.extension == some "lean" then
      nfiles := nfiles + 1
      for l in ← IO.FS.lines f do
        if (l.dropWhile Char.isWhitespace).startsWith "axiom" then bad := bad.push s!"{f}: {l}"
  unless bad.isEmpty do throw <| IO.userError s!"lines starting with `axiom`: {bad}"
  IO.println s!"no line starts with `axiom` in the {nfiles} files under QuiverMutation/"
#print axioms QuiverMutation.RootTest.rootTestC_iff
#print axioms QuiverMutation.RootTest.cost_rootTestC_le
#print axioms QuiverMutation.RootTest.RP_le
#print axioms QuiverMutation.val_checkC'
#print axioms QuiverMutation.cost_checkC'_le
#print axioms QuiverMutation.decidePW'_sound
#print axioms QuiverMutation.decidePW'_complete
#print axioms QuiverMutation.cGram_admissible
#print axioms QuiverMutation.blocking_radical
#print axioms QuiverMutation.abs_B_le_two
#print axioms QuiverMutation.mutate_source_row
#print axioms QuiverMutation.admissible_unique
#print axioms QuiverMutation.source_game_count
#print axioms QuiverMutation.ancestor_cycle
#print axioms QuiverMutation.block_cycle
#print axioms QuiverMutation.ancestor_radical
#print axioms QuiverMutation.rad_mutateSeq
#print axioms QuiverMutation.RadAt.transfer
#print axioms QuiverMutation.cost_decidePW'_poly
#print axioms QuiverMutation.pivot_admissible
#print axioms QuiverMutation.pivot_aT
#print axioms QuiverMutation.dform_mutate
#print axioms QuiverMutation.game2_noblock
#print axioms QuiverMutation.admissible_conj
#print axioms QuiverMutation.rad_base
#print axioms QuiverMutation.cvec_indep
#print axioms QuiverMutation.isotropic_full_support
#print axioms QuiverMutation.cartan_restrict_pd
#print axioms QuiverMutation.posDefZ_cartanOff_of
#print axioms QuiverMutation.restrictM_mutateSeq
#print axioms QuiverMutation.compSys_of
#print axioms QuiverMutation.decideUnitC_sound
#print axioms QuiverMutation.decideUnitC_complete
#print axioms QuiverMutation.cost_decideUnitC_le
#print axioms QuiverMutation.PU_mono
#print axioms QuiverMutation.PU_le
#print axioms QuiverMutation.decideConnC_iff
#print axioms QuiverMutation.Comp.mutationAcyclic_iff_split
#print axioms QuiverMutation.Comp.decideCompC_iff
#print axioms QuiverMutation.Comp.cost_decideCompC_le
#print axioms QuiverMutation.final_block
#print axioms QuiverMutation.decidePoly_iff
#print axioms QuiverMutation.cost_decidePoly_le
#print axioms QuiverMutation.mutationAcyclic_in_P
