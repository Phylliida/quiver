import QuiverMutation.IceComp.PrimBP
import QuiverMutation.IceComp.Growth
import QuiverMutation.IceComp.JComp
import QuiverMutation.IceComp.Upper

/-! Axiom check for the `IceComp` headlines (Theorem A complete: `IceComp.theoremA`; see the ICEC journal). -/

#print axioms IceComp.block_move
#print axioms IceComp.gram_gmutate
#print axioms IceComp.prin_gmutateSeq
#print axioms IceComp.four_ev
#print axioms IceComp.inv_base
#print axioms IceComp.inv_step
#print axioms IceComp.ev_sign
#print axioms IceComp.lp_inj
#print axioms IceComp.vw_unique
#print axioms IceComp.omega_act
#print axioms IceComp.inv_word
#print axioms IceComp.pair_sign
#print axioms IceComp.mat_run
#print axioms IceComp.mat_ne_zero
#print axioms IceComp.psl
#print axioms IceComp.cfg_pair
#print axioms IceComp.run_fire
#print axioms IceComp.einv_move
#print axioms IceComp.propP
#print axioms IceComp.einv_first
#print axioms IceComp.first_sep
#print axioms IceComp.ev_inv
#print axioms IceComp.ev_offblock
#print axioms IceComp.ev_ne_P0
#print axioms IceComp.compress
#print axioms IceComp.base_blockReach
-- ICEC3: construction, §7, §8 (lower bound), oracle, assembly
#print axioms IceComp.stab_dv
#print axioms IceComp.span
#print axioms IceComp.pairHyp
#print axioms IceComp.big
#print axioms IceComp.isOrient_oP
#print axioms IceComp.one_lt_mP
#print axioms IceComp.ev_prod
#print axioms IceComp.reach_of_N
#print axioms IceComp.N_of_reach
#print axioms IceComp.RJ_central
#print axioms IceComp.N_of_trivial
#print axioms IceComp.trivial_of_N
#print axioms IceComp.trivial_iff_reach
#print axioms IceComp.turing_of_or
#print axioms IceComp.primrec_queries
#print axioms IceComp.wp_le_iceReach
#print axioms IceComp.isSkew_BP
#print axioms IceComp.primrec_mP
#print axioms IceComp.primrec_BPf
#print axioms IceComp.theoremA_lower
#print axioms IceComp.turing_of_fold
#print axioms IceComp.same_arm_num
#print axioms IceComp.MoveHyp.i4
#print axioms IceComp.i4_first
#print axioms IceComp.MoveHyp.growth
#print axioms IceComp.ev_asum
#print axioms IceComp.search_bound
#print axioms IceComp.K_le_ker2
#print axioms IceComp.Wp_len
#print axioms IceComp.jalg_correct
#print axioms IceComp.kmem_le_wp
#print axioms IceComp.addSubgroup_dec
#print axioms IceComp.exists_expr
#print axioms IceComp.N_le_K
#print axioms IceComp.nmem_iff
#print axioms IceComp.nmem_le_kmem
#print axioms IceComp.len_le_snd
#print axioms IceComp.M_iff
#print axioms IceComp.inW_iff
#print axioms IceComp.inw_le_nmem
#print axioms IceComp.BRF_iff_acc
#print axioms IceComp.brf_le_inw
#print axioms IceComp.iceReach_iff_qs
#print axioms IceComp.iceReach_le_brf
#print axioms IceComp.iceReach_le_wp
#print axioms IceComp.theoremA
