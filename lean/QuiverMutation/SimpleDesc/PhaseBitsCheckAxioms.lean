import QuiverMutation.SimpleDesc.PhaseBits

/-! Axiom check for the PHASE bit-size headlines (only `propext`, `Classical.choice`, `Quot.sound` allowed). -/

open QuiverMutation.SimpleDesc.Phase

#print axioms phaseBits_outer
#print axioms phaseBits_pdiv
#print axioms phaseBits_callEnd
#print axioms phaseBits_state
#print axioms phaseBits_grow
#print axioms phaseBits_fold
#print axioms phaseBits_fallback
#print axioms ReachPh.bounds
#print axioms ReachPh.tau_le
#print axioms ReachPh.ctxK
#print axioms stepPh_bounds
#print axioms CtxK.tp
#print axioms CtxK.fire_tp
#print axioms CtxK.fallback
#print axioms solve_bound
#print axioms AffSit.inj
#print axioms AffSit.fold_w
#print axioms AffSit.fold_t
#print axioms AffSit.fold_corr
#print axioms AffSit.fold_end
#print axioms loopPh_reach
#print axioms descendPh_reach
