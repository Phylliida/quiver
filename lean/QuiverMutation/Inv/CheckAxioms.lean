import QuiverMutation.Inv.Congruence
import QuiverMutation.Inv.Parity
import QuiverMutation.Inv.Subdivision
import QuiverMutation.Inv.Lipschitz

/-! Axiom audit for the `Inv/` headline theorems (expected: `propext`, `Classical.choice`,
`Quot.sound` only). -/

open QuiverMutation.Inv

-- Part 1: matrix invariants
#print axioms mutEquiv_congruence
#print axioms mutEquiv_det
#print axioms mutEquiv_rank
#print axioms mutEquiv_coker
-- Part 2: parity graph mod 4
#print axioms parity_mutate
#print axioms parity_mutateSeq
#print axioms parity_mutEquiv
#print axioms parity_mutEquiv_zmod
-- Part 3: GI subdivision half
#print axioms reflEquiv_abs
#print axioms quiverOfGraph_isSkew
#print axioms quiverOfGraph_isAcyclic
#print axioms quiverOfGraph_isConnected
#print axioms nonempty_iso_of_support
#print axioms reflEquiv_quiverOfGraph_iff
-- Part 4: Lipschitz obstruction
#print axioms frozenRow_gmutateSeq
#print axioms frozenMap_smul
#print axioms frozenMap_lipschitz
#print axioms frozenMap_lipschitzWith
#print axioms frozenMap_no_mul
#print axioms frozenMap_no_mul_single
#print axioms no_frozen_multiplication_unbounded
#print axioms no_frozen_multiplication
#print axioms frozenMap_no_mul_finite
#print axioms no_frozen_multiplication_finite
#print axioms frozenFrozen_mul
