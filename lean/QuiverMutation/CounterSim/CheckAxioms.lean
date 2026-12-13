import QuiverMutation.CounterSim.Upper
import QuiverMutation.CounterSim.Persist
import QuiverMutation.CounterSim.NormLen
import QuiverMutation.CounterSim.Pairing
import QuiverMutation.CounterSim.StateWord
import QuiverMutation.CounterSim.Syllable
import QuiverMutation.CounterSim.Walk

/-! Axiom check for the CounterSim (P6) headlines proved so far. -/

#print axioms CounterSim.Machine.UWalk.haltsIn
#print axioms CounterSim.Machine.haltsIn_unique
#print axioms CounterSim.Machine.haltsIn_proj_iff
#print axioms CounterSim.Machine.LWalk.proj
#print axioms CounterSim.BrD.tval_enc
#print axioms CounterSim.Machine.Fm_enc
#print axioms CounterSim.Machine.exists_Fm_of_lstep
#print axioms CounterSim.blocks_of_legal
#print axioms CounterSim.gate_word_AB
#print axioms CounterSim.gate_word_BA
#print axioms CounterSim.smove_Msite
#print axioms CounterSim.fireList_Msite
#print axioms CounterSim.fireList_dbl
#print axioms CounterSim.Umat_col
#print axioms CounterSim.R_l
#print axioms CounterSim.Esite_skew
#print axioms CounterSim.fireX_xrow
#print axioms CounterSim.fireY_yrow
#print axioms CounterSim.gate_fire
#print axioms CounterSim.block_word
#print axioms CounterSim.upper_bound
#print axioms CounterSim.persist_step
#print axioms CounterSim.persist_list
#print axioms CounterSim.normalize_len
#print axioms CounterSim.normalize_strict_len
#print axioms CounterSim.pairInv_pair
#print axioms CounterSim.pairing
#print axioms CounterSim.foldl_smove_Msite
#print axioms CounterSim.smS_smS
#print axioms CounterSim.smS_comm
#print axioms CounterSim.foldl_smS_block
#print axioms CounterSim.reduceW_spec
#print axioms CounterSim.lemma9
#print axioms CounterSim.walk_of_states
