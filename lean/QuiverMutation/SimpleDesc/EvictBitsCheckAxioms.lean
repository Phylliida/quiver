import QuiverMutation.SimpleDesc.EvictBitsOrcMain
import QuiverMutation.SimpleDesc.EvictBitsOrcBLarge
import QuiverMutation.SimpleDesc.EvictBitsOrcBX

/-! Axiom check for the LEVICT bit-size headlines (LBITS). Only `propext`, `Classical.choice`, `Quot.sound`. -/

open QuiverMutation.SimpleDesc.Evict QuiverMutation.SimpleDesc.Phase

#print axioms ReachEv.bounds
#print axioms ReachEv.tau_le
#print axioms ReachEv.ctxK
#print axioms stepEv_bounds
#print axioms descendEv_reach
#print axioms loopEvL3_reach
#print axioms descendEvWK_reach
#print axioms CtxK.stp
#print axioms CtxK.fire_stp
#print axioms CtxK.fallbackS
#print axioms AffSitE.fold_w
#print axioms AffSitE.fold_t
#print axioms AffSitE.fold_corr
#print axioms AffSitE.fold_end
#print axioms pd_G_le
#print axioms corrReach_len
#print axioms CtxK.pdBulk
#print axioms RepR.stp
#print axioms repLoop_reach
#print axioms sel_sit
#print axioms esq_R_le
#print axioms evBits_outer
#print axioms evBits_pdiv
#print axioms evBits_callEnd
#print axioms evBits_state
#print axioms evBits_esq
#print axioms evBits_grow
#print axioms evBits_fold
#print axioms evBits_solve
#print axioms evBits_fallback
#print axioms evBits_pdBulk
#print axioms evBits_replay
#print axioms cnorm_bits
#print axioms evBits_cnorm
#print axioms evBits_budget
#print axioms DenB.bits
#print axioms totAff_denB
#print axioms lamAt_denB
#print axioms totAt_bits
#print axioms dtShift_le
#print axioms totDt_bits
#print axioms evBits_orc

-- LBITS2: the instrumented step-5 oracle (EvictBitsOrcB*.lean)
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms toC_sortBlockC2B
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms toC_largeCB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_totAtB2
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_totDtB2
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_totAB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_totDB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms gsolveB_mx
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_sortBlockCXB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_sortBlockC2B
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_largeCXB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms mx_largeCB
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms totA_bits
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms totD_bits
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms largeQ_at_gen
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms largeQ_dt_gen
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms largeQ_bitsAt
open QuiverMutation.SimpleDesc.EvictSort5 in
#print axioms largeQ_bitsDt
