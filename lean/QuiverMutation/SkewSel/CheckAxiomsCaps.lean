import QuiverMutation.SkewSel.CertStageS
import QuiverMutation.SkewSel.SizesS
import QuiverMutation.SkewSel.GsetS
import QuiverMutation.SkewSel.AdjBoundsS
import QuiverMutation.SkewSel.PsiLinkS
import QuiverMutation.SkewSel.NuBoundS
import QuiverMutation.SkewSel.GstarS
import QuiverMutation.SkewSel.CertStageAsmS
import QuiverMutation.SkewSel.CertSizeS

/-! Axiom checks for the SKEWCAPS layer (caps rows 18–20 and the species certificate stage). -/

#print axioms QuiverMutation.SkewSel.certStageCS_sound
#print axioms QuiverMutation.SkewSel.certStageCS_complete
#print axioms QuiverMutation.SkewSel.cost_certStageCS_le
#print axioms QuiverMutation.SkewSel.cCertS_le
#print axioms QuiverMutation.SkewSel.valid_reorderS
#print axioms QuiverMutation.SkewSel.triSolveS_eq
#print axioms QuiverMutation.SkewSel.theoremA_coreS_at
#print axioms QuiverMutation.SkewSel.coxUnitS_abs_le
#print axioms QuiverMutation.SkewSel.coxUnitS_eigenvalue_le
#print axioms QuiverMutation.SkewSel.coxUnitS_rho_sub_one_ge
#print axioms QuiverMutation.SkewSel.gset_coreS
#print axioms QuiverMutation.SkewSel.signs_gsetS
#print axioms QuiverMutation.SkewSel.adj_entry_boundsS
#print axioms QuiverMutation.SkewSel.rows_factsS
#print axioms QuiverMutation.SkewSel.charpoly_coxInvRS
#print axioms QuiverMutation.SkewSel.adj_coxeter_invS
#print axioms QuiverMutation.SkewSel.adj_rows_minusS
#print axioms QuiverMutation.SkewSel.exists_nonzero_rowsS
#print axioms QuiverMutation.SkewSel.rows_facts_minusS
#print axioms QuiverMutation.SkewSel.psiF_phiUS
#print axioms QuiverMutation.SkewSel.K_leS
#print axioms QuiverMutation.SkewSel.K_geS
#print axioms QuiverMutation.SkewSel.nu_lowerS
#print axioms QuiverMutation.SkewSel.K_transportS
#print axioms QuiverMutation.SkewSel.secFrameS_exists
#print axioms QuiverMutation.SkewSel.arrow_ineqS
#print axioms QuiverMutation.SkewSel.tu_arrowS
#print axioms QuiverMutation.SkewSel.axis_chamber_secS
#print axioms QuiverMutation.SkewSel.sliceChamberS
#print axioms QuiverMutation.SkewSel.secQ_mutEquivS
#print axioms QuiverMutation.SkewSel.sum_abs_mul_le_traceS
#print axioms QuiverMutation.SkewSel.weights_leS
#print axioms QuiverMutation.SkewSel.heightsS
#print axioms QuiverMutation.SkewSel.nu_transport_geS
#print axioms QuiverMutation.SkewSel.gstarS
#print axioms QuiverMutation.SkewSel.chamber_orderS
#print axioms QuiverMutation.SkewSel.descent_start_invS
#print axioms QuiverMutation.SkewSel.accel_input_good_atS
#print axioms QuiverMutation.SkewSel.exists_good_gridS
#print axioms QuiverMutation.SkewSel.seed_weightsS
#print axioms QuiverMutation.SkewSel.hBn_closedS
#print axioms QuiverMutation.SkewSel.caps_closedS
#print axioms QuiverMutation.SkewSel.cert_factsS
#print axioms QuiverMutation.SkewSel.cert_stageS
#print axioms QuiverMutation.SkewSel.bd_BnCS
#print axioms QuiverMutation.SkewSel.size_XcS
#print axioms QuiverMutation.SkewSel.fuelS_le
