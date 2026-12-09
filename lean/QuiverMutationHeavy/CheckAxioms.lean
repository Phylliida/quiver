import QuiverMutationHeavy.Elliptic

/-! Axiom check for the opt-in heavy library (kernel-checked certificates for FN Prop 16.12, elliptic types).
Build with `lake build QuiverMutationHeavy` (about 10 CPU-hours; ~17 min wall on 64 cores). -/

open QuiverMutation.COQ3

#print axioms fn_prop_16_12_E6_11
#print axioms fn_prop_16_12_E7_11
#print axioms fn_prop_16_12_E8_11
