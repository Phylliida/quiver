import QuiverMutation.BooneDeg.Prim9
import QuiverMutation.BooneDeg.PresIso
import QuiverMutation.BooneDeg.TowerBritton
import QuiverMutation.BooneDeg.BaseNF
import QuiverMutation.BooneDeg.TT
import QuiverMutation.BooneDeg.Main
import QuiverMutation.BooneDeg.IndexSet

/-! Axiom check for the BOONEDEG headlines (only `propext`, `Classical.choice`, `Quot.sound` allowed). -/

-- Part (B): the tame affine system on ℤ⁹
#print axioms BooneDeg.halting_iff
#print axioms BooneDeg.connected_iff
#print axioms BooneDeg.W_iff_connected
#print axioms BooneDeg.comp_le_W
#print axioms BooneDeg.W_le_comp

-- Part (A)
#print axioms BooneDeg.trivial_iff_model
#print axioms BooneDeg.britton_multi
#print axioms BooneDeg.tower_one_iff
#print axioms BooneDeg.junction
#print axioms BooneDeg.marked_eq
#print axioms BooneDeg.markPass_iff
#print axioms BooneDeg.kRun_iff
#print axioms BooneDeg.wp_iff_decideK
#print axioms BooneDeg.kRun_congr
#print axioms BooneDeg.turing_of_tt
#print axioms BooneDeg.wp_iff_HW
#print axioms BooneDeg.wp_le_comp_of_primrec
#print axioms BooneDeg.primrec_qsW
#print axioms BooneDeg.primrec_HW
#print axioms BooneDeg.wp_le_comp

-- Main: Boone's uniform degree theorem
#print axioms BooneDeg.boone_uniform_degree
#print axioms BooneDeg.boone_uniform
#print axioms BooneDeg.boone_every_ce_degree

-- Corollary S3: Σ⁰₃-completeness
#print axioms BooneDeg.computablePred_congr
#print axioms BooneDeg.rec_sigma3Complete
#print axioms BooneDeg.wp_sigma3Complete
#print axioms BooneDeg.ice_sigma3Complete
#print axioms BooneDeg.isTrivial_relsOf_iff
#print axioms BooneDeg.decWP_sigma3Complete
