import QuiverMutation.SimpleDesc.PhaseCostBound
import QuiverMutation.SimpleDesc.PhaseCostKBound2

/-! Axiom check of the PCOST headlines (only `propext`, `Classical.choice`, `Quot.sound` allowed). -/

open QuiverMutation.SimpleDesc.Phase

#print axioms descendPhC_val
#print axioms Ctx.cost_phaseC_le
#print axioms descendPhC_cost_le

-- (c): per-phase cut-offs
#print axioms compF_eq
#print axioms descendPhKC_val
#print axioms descendPhKLC_val
#print axioms Ctx.cost_phaseKC_le
#print axioms descendPhKC_cost_le
#print axioms descendPhKLC_cost_le
