import QuiverMutation.SimpleDesc.PhaseBitsSolve

/-! Axiom check for the `gsolve` bit-size results (PBITS2). Only `propext`, `Classical.choice`, `Quot.sound`. -/

open QuiverMutation.SimpleDesc.Phase

#print axioms chio
#print axioms MInv.base
#print axioms MInv.step
#print axioms MInv.sol
#print axioms GLevel.inv
#print axioms MInv.stepB
#print axioms gsolve_bits
#print axioms GLevel.find_some
#print axioms solve_gB_le
#print axioms phaseBits_solve
