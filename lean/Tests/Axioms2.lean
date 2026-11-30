import QuiverMutation
import QuiverMutation.UserImpl.No
import QuiverMutation.AdjDescent.Correct
import QuiverMutation.AdjDescent.AnyClass
import QuiverMutation.AdjDescent.Wiggles
import QuiverMutation.FK.Main

/-!
# Axioms used by the reported theorems, part 2 of 3

Split of `Tests/Axioms.lean` (kept unchanged) into parts that each run in well under 90 s;
run all parts with `scripts/check_axioms.sh` from `lean/`. Every line below should print
`[propext, Classical.choice, Quot.sound]` (or a subset, or no axioms at all).
This part: headline theorems, the polynomial-time track and the later additions.
-/

open QuiverMutation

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
-- wild spectral gap (2026-11-29)
#print axioms QuiverMutation.coxRoot_ge_of_not_psd
#print axioms QuiverMutation.isWild_gap_of_not_psd
#print axioms QuiverMutation.not_psd_of_spectralData
#print axioms QuiverMutation.SpectralData.rho_ge_gap
#print axioms QuiverMutation.spectral_exists_gap
#print axioms QuiverMutation.wild_gap
#print axioms QuiverMutation.WildGap.thr_of_gap
#print axioms QuiverMutation.WildGap.least_thr_le_mGap
#print axioms QuiverMutation.WildGap.cert_thr_gap
#print axioms QuiverMutation.WildGap.mGap_le
-- loop-detection rules, Tier 1 (2026-11-29)
#print axioms QuiverMutation.UserImpl.psiFinite_of_obtuse
#print axioms QuiverMutation.UserImpl.psiFinite_of_astep_obtuse
#print axioms QuiverMutation.UserImpl.not_psiFinite_of_r1
#print axioms QuiverMutation.UserImpl.not_psiFinite_of_r1Fires
#print axioms QuiverMutation.UserImpl.not_psiFinite_of_tri
#print axioms QuiverMutation.UserImpl.not_psiFinite_of_triFires
#print axioms QuiverMutation.UserImpl.not_psiFinite_of_ruleFires
#print axioms QuiverMutation.UserImpl.adjRules_true
#print axioms QuiverMutation.UserImpl.adjRules_of_adjRunsTo
#print axioms QuiverMutation.UserImpl.adjRules_of_adjRunsTo_generic
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_yes
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_of_adjRunsWith
#print axioms QuiverMutation.UserImpl.adjRules_no_best_class
#print axioms QuiverMutation.UserImpl.adjRules_no_best_class_capped
-- runnable decidePoly (2026-11-29)
#print axioms QuiverMutation.arrMat_matArr
#print axioms QuiverMutation.UnitAlgo.mutG_eq_mutGFast
-- genericity at Sage's s (CAP M0), 2026-11-29
#print axioms QuiverMutation.UserImpl.eigvec_mem_adjoin
#print axioms QuiverMutation.UserImpl.finrank_adjoin_two_rpow
#print axioms QuiverMutation.UserImpl.sageS_sq_not_mem
#print axioms QuiverMutation.UserImpl.theoremB_at_adj_s
#print axioms QuiverMutation.UserImpl.sage_hgen
#print axioms QuiverMutation.UserImpl.adj_no_best_class_sage
#print axioms QuiverMutation.UserImpl.is_mutation_acyclic_adj_sage_true
#print axioms QuiverMutation.UserImpl.is_mutation_acyclic_adj_sage_not_false
#print axioms QuiverMutation.UserImpl.adjRules_sage_noFire
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_sage_true
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_sage_not_false
-- Tier 2 rule Pair (2026-11-29)
#print axioms QuiverMutation.UserImpl.pair_pos_of_obtuse
#print axioms QuiverMutation.UserImpl.pairFires_contra
#print axioms QuiverMutation.UserImpl.ruleFires_contra
-- CAP M4, M3.1 (2026-11-29)
#print axioms QuiverMutation.gstar_sec
#print axioms QuiverMutation.weights_le_sqrt
#print axioms QuiverMutation.secE_abs_le
#print axioms QuiverMutation.Kron.cyc_pow
#print axioms QuiverMutation.kron_liouville
-- Braid action on companions: rotation = tau (2026-11-29)
#print axioms QuiverMutation.braidRun_simple
#print axioms QuiverMutation.tau_companion
#print axioms QuiverMutation.upper_rot_mutate_zero
-- Canonical companions L2: reflection paths = section moves, section slopes, slope references in a reflection class (2026-11-29)
#print axioms QuiverMutation.reflPath_eq_secQ
#print axioms QuiverMutation.secQ_ratY
#print axioms QuiverMutation.ratY_relabel_upper
#print axioms QuiverMutation.window_levels
#print axioms QuiverMutation.slopeRef_refl_initial
#print axioms QuiverMutation.reflect_sorted
#print axioms QuiverMutation.slopeRef_refl_rotations
-- CAP M1, M2, M3.2, M5-M7 (2026-11-29)
#print axioms QuiverMutation.UserImpl.capSetup_exists
#print axioms QuiverMutation.UserImpl.CapSetup.weights
#print axioms QuiverMutation.UserImpl.CapSetup.visited_coords
#print axioms QuiverMutation.UserImpl.CapSetup.gvec_pos
#print axioms QuiverMutation.UserImpl.CapSetup.frame_G_le
#print axioms QuiverMutation.UserImpl.CapSetup.exists_good_aux
#print axioms QuiverMutation.UserImpl.sections_close
#print axioms QuiverMutation.UserImpl.coord_move_le
#print axioms QuiverMutation.UserImpl.coords_after_moves
#print axioms QuiverMutation.UserImpl.CapSetup.vp_le
#print axioms QuiverMutation.UserImpl.CapSetup.vm_le
#print axioms QuiverMutation.UserImpl.CapSetup.K_bound
#print axioms QuiverMutation.UserImpl.CapSetup.coord_aux_le
#print axioms QuiverMutation.UserImpl.CapSetup.frame_coords_le
#print axioms QuiverMutation.UserImpl.CapSetup.gvec_le
-- Termination WP5: structure of an infinite run (2026-11-29)
#print axioms QuiverMutation.InfRun.run_structure
#print axioms QuiverMutation.InfRun.step_after_gap
#print axioms QuiverMutation.InfRun.run_span
-- CAP M8.2, M9, M10 (2026-11-29)
#print axioms QuiverMutation.UserImpl.CapSetup.ratio_le
#print axioms QuiverMutation.UserImpl.CapSetup.visited_entries_le
#print axioms QuiverMutation.UserImpl.entryBoundOK_of_le
#print axioms QuiverMutation.capEL_le_big
#print axioms QuiverMutation.capEL_le_two
#print axioms QuiverMutation.UserImpl.capEL_le
#print axioms QuiverMutation.UserImpl.inScope_bounds
-- Termination WP6: J and b depend only on the lattice (2026-11-29)
#print axioms QuiverMutation.InfRun.jval_change
#print axioms QuiverMutation.InfRun.bval_change
#print axioms QuiverMutation.InfRun.exists_change_of_span_eq
#print axioms QuiverMutation.InfRun.jval_bval_eq_of_span_eq
#print axioms QuiverMutation.InfRun.run_jval_bval_const
-- CAP M11: EntryBoundOK for CAP's cap; capped programs at sageS (2026-11-29)
#print axioms QuiverMutation.UserImpl.entryBoundOK_capE
#print axioms QuiverMutation.UserImpl.is_mutation_acyclic_adj_capE_iff
#print axioms QuiverMutation.UserImpl.adj_sage_run_capE
#print axioms QuiverMutation.UserImpl.is_mutation_acyclic_adj_capE_true
#print axioms QuiverMutation.UserImpl.is_mutation_acyclic_adj_capE_not_false
#print axioms QuiverMutation.UserImpl.adjRulesRunsTo_sage_capE
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_sage_capE_true
#print axioms QuiverMutation.UserImpl.adjRunsWithRules_sage_capE_not_false
-- Termination WP1/WP6: generic rule loop, prefix rules J/b/path shadow, silent rules exclude vanishing (2026-11-29)
#print axioms QuiverMutation.UserImpl.adjG_true
#print axioms QuiverMutation.UserImpl.adjG_iff_of_noFire
#print axioms QuiverMutation.UserImpl.silent_no_vanishing
-- Termination WP7: Lemma P (2026-11-29)
#print axioms QuiverMutation.UserImpl.aut_comm
#print axioms QuiverMutation.UserImpl.bform_aut
#print axioms QuiverMutation.UserImpl.lemmaP
-- Tier 2 rule Flip (WP2, R6.2) (2026-11-29)
#print axioms QuiverMutation.UserImpl.rec_noninc
#print axioms QuiverMutation.UserImpl.rec_heights
#print axioms QuiverMutation.UserImpl.biChain_noninc
#print axioms QuiverMutation.UserImpl.wnn_bil_nonpos
#print axioms QuiverMutation.UserImpl.flip_core
#print axioms QuiverMutation.UserImpl.obtuse_frame
#print axioms QuiverMutation.UserImpl.flipFires_contra
#print axioms QuiverMutation.UserImpl.allRules_true
#print axioms QuiverMutation.UserImpl.allRules_contra
#print axioms QuiverMutation.UserImpl.eig_bounds
#print axioms QuiverMutation.UserImpl.eig_sq_ne_one
-- Termination WP8 part 1 (2026-11-29)
#print axioms QuiverMutation.UserImpl.linearIndependent_of_gram
#print axioms QuiverMutation.UserImpl.nonhalt_run
#print axioms QuiverMutation.UserImpl.nonhalt_Zempty
-- Termination WP4 part 1: J and b sound from an obtuse shadow (2026-11-29)
#print axioms QuiverMutation.UserImpl.Shadow.inv_props
#print axioms QuiverMutation.UserImpl.Shadow.jval_pos
#print axioms QuiverMutation.UserImpl.Shadow.bval_ge
#print axioms QuiverMutation.UserImpl.Shadow.P_le_paths
#print axioms QuiverMutation.UserImpl.Shadow.jval_le_psLhs
#print axioms QuiverMutation.UserImpl.prefix_silent_of_shadow
#print axioms QuiverMutation.UserImpl.adjFullRunsWith_yes
-- TERMINATION THEOREM T1 (2026-11-29): the full program halts on every input
#print axioms QuiverMutation.UserImpl.adjG_allRules_halts
#print axioms QuiverMutation.UserImpl.adjFull_halts
