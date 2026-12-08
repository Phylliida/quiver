import QuiverMutation.GIUp.EndToEnd

/-!
# PAPER-DRAFT main theorem: both directions in one statement

`meq_polyEquiv_GI`: mutation equivalence of skew `B, B'` with `B` mutation-acyclic is polynomial-time equivalent to
graph isomorphism, in the cost model of `DecideCost.lean`:
1. (upper bound) for every correct GI oracle `gi`, `meqViaGI gi` decides "`B` mutation-acyclic and `B ~ B'`" with at
   most `(n + s + 3)^275` steps outside the oracle and at most `n²` GI calls on adjacency matrices of size at most
   `(n + s + 3)^22`;
2. (lower bound) `giToMeqC` maps any two graphs on `Fin p` to skew `B, B'` with `B` acyclic, on at most
   `p + 4 + (p + 4)²` vertices, entries `≤ 3`, in at most `(p + 5)^9` steps, with `G ≅ H ↔ B ~ B'`.
-/

namespace QuiverMutation

namespace GIUp

/-- **Mutation equivalence with a mutation-acyclic side is polynomial-time equivalent to graph isomorphism**
(PAPER-DRAFT, main theorem; both reductions, with correctness and polynomial bounds). -/
theorem meq_polyEquiv_GI :
    (∀ (gi : (m : ℕ) → Mat m → Mat m → Bool), GIOracle gi → ∀ (n : ℕ) (B B' : Mat n), IsSkew B → IsSkew B' →
      ((meqViaGI gi B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B') ∧
      (meqViaGI gi B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 275 ∧
      (meqViaGI gi B B').queries.length ≤ n ^ 2 ∧
      ∀ g ∈ (meqViaGI gi B B').queries, g.1 ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 22 ∧
        IsAdjMat g.2.1 ∧ IsAdjMat g.2.2) ∧
    (∀ (p : ℕ) (A A' : Mat p),
      (Nonempty (sgOf A ≃g sgOf A') ↔ MutEquiv (giToMeqC A A').val.2.1 (giToMeqC A A').val.2.2) ∧
      IsSkew (giToMeqC A A').val.2.1 ∧ IsSkew (giToMeqC A A').val.2.2 ∧
      IsAcyclic (giToMeqC A A').val.2.1 ∧
      (giToMeqC A A').val.1 ≤ p + 4 + (p + 4) * (p + 4) ∧
      (∀ i j, |(giToMeqC A A').val.2.1 i j| ≤ 3) ∧ (∀ i j, |(giToMeqC A A').val.2.2 i j| ≤ 3) ∧
      (giToMeqC A A').cost ≤ (p + 5) ^ 9) :=
  ⟨fun _ hgi _ _ _ hB hB' => meq_le_GI hgi hB hB', fun _ A A' => GI_le_meq A A'⟩

end GIUp

end QuiverMutation
