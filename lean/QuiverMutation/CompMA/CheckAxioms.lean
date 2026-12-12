import QuiverMutation.CompMA.ME

/-! Axiom check for the headline theorems of `CompMA` (only `propext`, `Classical.choice`, `Quot.sound`). -/

/-- The instance is the library's `Tang.instPrimcodableMat` (`Primcodable.finArrow`). -/
example (n : ℕ) : @ComputablePred (QuiverMutation.Mat n) (Tang.instPrimcodableMat n)
    fun B => QuiverMutation.IsSkew B ∧ QuiverMutation.MutationAcyclic B :=
  CompMA.computablePred_mutationAcyclic n

#print axioms CompMA.primrecPred_mutationAcyclic
#print axioms CompMA.computablePred_mutationAcyclic
#print axioms CompMA.mutationAcyclic_iff_maSearch
#print axioms CompMA.primrecPred_mutEquiv_mutationAcyclic
#print axioms CompMA.computablePred_mutEquiv_mutationAcyclic
#print axioms CompMA.mutationAcyclic_mutEquiv_iff_meSearch
