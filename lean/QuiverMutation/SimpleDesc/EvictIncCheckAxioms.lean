import QuiverMutation.SimpleDesc.EvictIncTotal
import QuiverMutation.SimpleDesc.EvictRepInc

/-!
# LEVICT §7 (LEVICT4b): axiom check of the headlines

Allowed: `propext`, `Classical.choice`, `Quot.sound`.
-/

open QuiverMutation.SimpleDesc

-- the counted quantity and the incidence-limited rule (§8.3)
#print axioms Evict.descendEvL3Run_fit
#print axioms Evict.descendEvL3_cnt_le
#print axioms Evict.descendEvCnt3_fst
#print axioms Evict.loopEvCnt3_le_FIs
-- Lemma 7.2 (abstract and on the run)
#print axioms EvictInc.large_tot
#print axioms Evict.fold_large
-- Lemma 7.3
#print axioms Phase.valid_pe_anti
#print axioms Phase.valid_imag_anti
-- Lemma 7.5 along the run
#print axioms Evict.FoldW.deficit
-- Lemma 7.6
#print axioms EvictInc.box_norm
#print axioms Evict.consec_ab
#print axioms Evict.consec_c
-- Theorem 7.7, the count along one chain
#print axioms EvictInc.chain_count
-- groups for generic tracked items (§7 "Grouping")
#print axioms Evict.goverlap_le
#print axioms Evict.ganchor_ratio
#print axioms Evict.gsum_Dl
#print axioms Evict.gsum_lam
#print axioms Evict.gsum_Dd
#print axioms Evict.gslot_bound
-- Lemma 7.4 and the recorded values
#print axioms Evict.fnu_upper
#print axioms Evict.fnu_lower
#print axioms Evict.fht_anti
-- Theorem 7.7
#print axioms Evict.grp_label_count
#print axioms Evict.fis_inc_le
#print axioms Evict.descendEv_inc_le_exact
#print axioms Evict.descendEv_inc_le
-- Corollary 8.2 on valid inputs: the three-budget limited rule
#print axioms Evict.descendEvL3_valid
-- LEVB1: free PD replay order; worklist replay instance
#print axioms Evict.rp_play
#print axioms Evict.pdEvR_play
#print axioms Evict.descendEvR_inc_le
#print axioms Evict.descendEvW_inc_le
#print axioms Evict.descendEvW_inc_le_exact
#print axioms Evict.descendEvWL3_valid
#print axioms Evict.descendEvWL3_cnt_le
