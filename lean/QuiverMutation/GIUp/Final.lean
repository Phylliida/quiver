import QuiverMutation.GIUp.Cost

/-!
# The upper bound of PAPER-DRAFT, in one statement

`docs/mutation-equivalence/PAPER-DRAFT.md`, main theorem: for skew `B, B'` with `B` mutation-acyclic, deciding
`MutEquiv B B'` is polynomial-time equivalent to graph isomorphism. The lower bound is `CK.mutEquiv_quiverOfGraph_iff`.
This file states the **upper bound** as an oracle reduction to isomorphism of weighted quivers (skew-symmetric
integer matrices up to relabelling; the reduction of weighted quiver isomorphism to graph isomorphism by edge
gadgets is not formalized here).
-/

namespace QuiverMutation

namespace GIUp

variable {n : ℕ}

/-- **Mutation equivalence of mutation-acyclic quivers reduces to quiver isomorphism in polynomial time**
(PAPER-DRAFT, main theorem, upper bound). For skew `B, B'` with `s` the bit size of their largest entry and an
oracle `iso` deciding isomorphism of weighted quivers (`IsoOracle iso`, the specification of the oracle):
1. `meqViaIso iso B B'` answers YES iff `B` is mutation-acyclic and `B ~ B'` (so it decides `MutEquiv B B'`
   whenever `B` is mutation-acyclic, and answers NO whenever `B'` is not);
2. it takes at most `(n + s + 3)^274` steps outside the oracle (cost model of `DecideCost.lean`);
3. it makes at most `n³` oracle calls;
4. each oracle query is a pair of skew-symmetric matrices of size at most `n` whose entries have bit size at
   most `(n + 1)(s + 2)`. -/
theorem mutEquiv_reduces_to_iso {iso : (m : ℕ) → Mat m → Mat m → Bool} (hiso : IsoOracle iso)
    {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') :
    ((meqViaIso iso B B').val = true ↔ MutationAcyclic B ∧ MutEquiv B B') ∧
      (meqViaIso iso B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 274 ∧
      (meqViaIso iso B B').queries.length ≤ n ^ 3 ∧
      ∀ q ∈ (meqViaIso iso B B').queries, q.1 ≤ n ∧ IsSkew q.2.1 ∧ IsSkew q.2.2 ∧
        (∀ i j, Nat.size (q.2.1 i j).natAbs ≤ (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2)) ∧
        (∀ i j, Nat.size (q.2.2 i j).natAbs ≤ (n + 1) * (Nat.size (max (maxAbs B) (maxAbs B')) + 2)) :=
  ⟨meqViaIso_iff hiso hB hB', meqViaIso_cost iso B B',
    (meqViaIso_queries_length iso B B').trans (le_of_eq (by ring)), meqViaIso_queries_size iso hB hB'⟩

end GIUp

end QuiverMutation
