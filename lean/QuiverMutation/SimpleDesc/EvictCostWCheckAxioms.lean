import QuiverMutation.SimpleDesc.EvictCostWMain

/-! # LEVB3: axiom check of the headlines (only `propext`, `Classical.choice`, `Quot.sound` allowed) -/

open QuiverMutation.SimpleDesc.Evict

-- headlines
#print axioms descendEvWKC_val
#print axioms descendEvWKC_val_std
#print axioms descendEvWKC_cost_le
#print axioms descendEvWK_valid
#print axioms descendEvWK_valid_std
-- the costed worklist replay
#print axioms repC_val
#print axioms repC_cost
#print axioms repC_cost_settled
#print axioms playLt_pd
#print axioms rp_cont
#print axioms rp_sortW
#print axioms rp_eq_corr
#print axioms isort_nbL
-- step 5, admission, selection, call, outer loop (any oracle)
#print axioms sortCW_val
#print axioms sortCW_cost
#print axioms admCW_val
#print axioms admCW_cost
#print axioms selCW_val
#print axioms selCW_cost
#print axioms evLoopCW_val
#print axioms callCW_val
#print axioms callCW_cost
#print axioms descendEvWKC_valO
#print axioms descendEvWKC_costO
-- counting
#print axioms incB_cube_le
#print axioms log_succ_le_incB
