import QuiverMutation.TLPRank4.Decide
import QuiverMutation.TLPRank4.DecideFastCost
import QuiverMutation.TLPRank4.TwoIndex

/-! Axiom check for the TLPRank4 headline theorems (only `propext`, `Classical.choice`,
`Quot.sound` may appear). -/

#print axioms QuiverMutation.TLP.fpok_of_twoIndex
#print axioms QuiverMutation.TLP.isRef_ftrans
#print axioms QuiverMutation.TLP.width
#print axioms QuiverMutation.TLP.allowed_edge_iff
#print axioms QuiverMutation.TLP.allowed_dir_iff
#print axioms QuiverMutation.TLP.tri_all
#print axioms QuiverMutation.TLP.extend
#print axioms QuiverMutation.TLP.tlp_rank4_iff
#print axioms QuiverMutation.TLP.tlp_rank4_iff_fpok
#print axioms QuiverMutation.TLP.tlpOnline_iff_tlp_rank4
#print axioms QuiverMutation.TLP.allowed_iff_finCond
#print axioms QuiverMutation.TLP.tlpRank4Test_iff
#print axioms QuiverMutation.TLP.decidable_tlp_rank4
#print axioms QuiverMutation.TLP.IsLine.jump
#print axioms QuiverMutation.TLP.IsLine.jump_back
#print axioms QuiverMutation.TLP.IsLine.lwalk_fwd
#print axioms QuiverMutation.TLP.IsLine.lwalk_bwd
#print axioms QuiverMutation.TLP.IsLine.window_good
#print axioms QuiverMutation.TLP.allowed_iff_lineOKFast
#print axioms QuiverMutation.TLP.tlpRank4Fast_eq
#print axioms QuiverMutation.TLP.tlpRank4Fast_iff
#print axioms QuiverMutation.TLP.walks_some
#print axioms QuiverMutation.TLP.val_tlpRank4FastC
#print axioms QuiverMutation.TLP.cost_tlpRank4FastC_le
#print axioms QuiverMutation.TLP.twoIndexOK_iff
#print axioms QuiverMutation.TLP.pairwise_feasible
#print axioms QuiverMutation.TLP.IsLine.sol_iff_wsol
#print axioms QuiverMutation.TLP.IsLine.wsol_of_cond
#print axioms QuiverMutation.TLP.IsLine.condW_of_tests
#print axioms QuiverMutation.TLP.cond_of_window
#print axioms QuiverMutation.TLP.IsLine.cond_of_condW_ge_two
#print axioms QuiverMutation.TLP.IsLine.period_ten
#print axioms QuiverMutation.TLP.IsLine.gauge_ten
#print axioms QuiverMutation.TLP.IsLine.cond_of_condW_one
#print axioms QuiverMutation.TLP.IsLine.period_four
#print axioms QuiverMutation.TLP.IsLine.gauge_four
#print axioms QuiverMutation.TLP.IsLine.wsol_of_short
