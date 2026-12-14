import QuiverMutation.SimpleDesc.EvictOuter
import QuiverMutation.SimpleDesc.EvictSort
import QuiverMutation.SimpleDesc.EvictTotal

/-! Axiom check of the LEVICT development (Step 1: items 1–2 of Theorem LEVICT, Lemmas 2.1–2.3, 3.2). -/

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
