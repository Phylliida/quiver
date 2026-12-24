import QuiverMutation.SimpleDesc.EvictOuter
import QuiverMutation.SimpleDesc.EvictSort
import QuiverMutation.SimpleDesc.EvictTotal
import QuiverMutation.SimpleDesc.EvictCountTotal
import QuiverMutation.SimpleDesc.EvictPoly
import QuiverMutation.SimpleDesc.EvictRepMain
import QuiverMutation.SimpleDesc.EvictRepEq

/-! Axiom check of the LEVICT development (Step 1: items 1–2 of Theorem LEVICT, Lemmas 2.1–2.3, 3.2;
Step 2: item 3 — event/admission counts, the counter-limited rule `descendEvL`, Lemmas 3.4, 3.5, 5.1, 5.2, 5.4–5.6). -/

open QuiverMutation.SimpleDesc.Evict

#print axioms descendEv_sound
#print axioms descendEv_valid
#print axioms descendEv_terminates
#print axioms descendEv_evFuel
#print axioms witnessSet_spec
#print axioms evCall_spec
#print axioms pd_sort_exists
#print axioms pd_posPlay_length_sq
#print axioms pd_sort_unique
#print axioms pd_pre_word
#print axioms pd_word_endpoint
#print axioms pdEv_eq_pdSort
#print axioms pdEv_sortedTotal
#print axioms service_guard
#print axioms entrant_service
#print axioms prune_spec

-- Step 2 (LEVICT3): Theorem LEVICT item 3 and the counter-limited rule
#print axioms descendEv_counts_le
#print axioms descendEvL_valid
#print axioms descendEvL_cnt_le
#print axioms descendEvLRun_fit
#print axioms descendEv_terminates_poly
#print axioms descendEv_evFuelP
#print axioms service
#print axioms evN_window
#print axioms nadm_le_events
#print axioms end_spec
#print axioms event_deficit
#print axioms event_payment
#print axioms resid_bound
#print axioms next_cut
#print axioms epropagate
#print axioms eregular_bound
#print axioms egrp_card
#print axioms ers_bound

-- LEVB1: free PD replay order (`EvFuel.rep`, spec `ReplayOK`) and the worklist replay `pdRepW`
#print axioms pdSort_replayOK
#print axioms pdRepW_ok
#print axioms rep_e
#print axioms pdEvR_e
#print axioms rp_ok
#print axioms rp_stop
#print axioms pdEvR_sortedTotal
#print axioms rp_of_corrLoop
#print axioms pdEvR_eq
#print axioms descendEv_eq_R
#print axioms descendEvR_sound
#print axioms descendEvR_valid
#print axioms descendEvR_terminates
#print axioms descendEvR_counts_le
#print axioms descendEvW_sound
#print axioms descendEvW_valid
#print axioms descendEvW_terminates
#print axioms descendEvW_evFuel
#print axioms descendEvW_counts_le
#print axioms descendEvWL_valid
#print axioms descendEvWL_cnt_le
#print axioms descendEvW_terminates_poly
#print axioms descendEvW_evFuelP
