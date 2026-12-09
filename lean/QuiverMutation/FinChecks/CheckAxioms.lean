import QuiverMutation.FinChecks.Markov
import QuiverMutation.FinChecks.Register5
import QuiverMutation.FinChecks.Register11
import QuiverMutation.FinChecks.Register14
import QuiverMutation.FinChecks.Register16
import QuiverMutation.FinChecks.Register18
import QuiverMutation.FinChecks.Register23
import QuiverMutation.FinChecks.Rank4
import QuiverMutation.FinChecks.Baseline19
import QuiverMutation.FinChecks.Pfaffian
import QuiverMutation.FinChecks.PermCert
import QuiverMutation.FinChecks.SelfCancel
import QuiverMutation.FinChecks.Gadgets
import QuiverMutation.FinChecks.FlatRegister
import QuiverMutation.FinChecks.Cycle4

open FinChecks

-- C3 Markov register
#print axioms word31
#print axioms word32
#print axioms Phi_eq_iff
#print axioms shearRep_injective
#print axioms markov_register_faithful
-- C4 P₅
#print axioms ker_P5
#print axioms run_wU
#print axioms run_wV
#print axioms Qform_RU
#print axioms Qform_RV
#print axioms Qform_one
#print axioms signature_D
#print axioms regRep_injective
#print axioms register5_faithful
-- C5, C6
#print axioms complete_block_bfg
#print axioms complete_block5
#print axioms self_cancel5
#print axioms no_zero_sum5
#print axioms complete_block4
#print axioms no_zero_sum4
#print axioms uD5
#print axioms vD5
#print axioms uD4
#print axioms vD4
-- CONSTRUCTIONS rows
#print axioms gadget3
#print axioms gadget5
#print axioms radical8
#print axioms flat4
#print axioms lock4
#print axioms flat_register
#print axioms flatReach_iff
#print axioms run_Tpow
#print axioms charpoly_RT
#print axioms RT_pow_injective
#print axioms register11_faithful
#print axioms qrank_P14
#print axioms charpoly_M14
#print axioms qrank_P16
#print axioms hidden_w16
#print axioms TM_w16_visible
#print axioms qrank_B24
#print axioms det_E18
#print axioms qrank_P18
#print axioms qrank_B18
#print axioms ABAB_B18
#print axioms DABC_B18
#print axioms det_E10
#print axioms run23_u1
#print axioms run23_v2
#print axioms qrank_P3r
#print axioms charpoly_T3_factor
#print axioms expanding_T3
#print axioms expanding_w3
#print axioms negative_expanding_w3
#print axioms baseline_table
#print axioms baseline_closed
#print axioms det_E19
#print axioms det_Gamma
#print axioms det_S_add_one
#print axioms trace_identity
#print axioms charpoly_Sw
#print axioms charpoly_Sw2
#print axioms qrank_SwI
#print axioms four_point_certificate
#print axioms K8_conj_g
#print axioms s8_props
#print axioms K8_klein
