import QuiverMutation.DecideP
import QuiverMutation.UnitAlgoComplete
import QuiverMutation.UnitAlgoCost
import QuiverMutation.UnitAlgoSound

/-!
# Mutation-acyclicity is in P

The one-vertex extension algorithm (`decideUnitC`: sound, complete on inputs with a companion system, cost
`PU n s = 64 (n+2)^9 (s+1)`) is the finite/affine decider (`unitDecider`). With it, `decidePoly` decides
mutation-acyclicity of every skew-symmetric integer matrix (`decidePoly_iff`) in at most
`(n + s + 3)^272` steps, where `s` is the bit size of the largest entry (`cost_decidePoly_le`).
-/

namespace QuiverMutation

open Matrix Costed

/-- The finite/affine decider: the one-vertex extension algorithm. -/
def unitDecider : FADecider where
  D := fun B => decideUnitC B
  sound := fun B hB h => decideUnitC_sound B hB h
  complete := fun B hB C => decideUnitC_complete B hB C
  P := PU
  cost_le := fun B => cost_decideUnitC_le B
  mono := fun hm hs => PU_mono hm hs

/-- **The polynomial-time decision procedure for mutation-acyclicity.** -/
def decidePoly {n : ℕ} (B : Mat n) : Costed Bool := decideP unitDecider B

/-- **Correctness.** -/
theorem decidePoly_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePoly B).val = true ↔ MutationAcyclic B :=
  decideP_iff unitDecider hB

set_option exponentiation.threshold 300 in
/-- **Polynomial cost.** -/
theorem cost_decidePoly_le {n : ℕ} (B : Mat n) :
    (decidePoly B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 272 :=
  cost_decideP_le unitDecider (K := 269) le_rfl
    (fun m s => (PU_le m s).trans (Nat.pow_le_pow_right (by omega) (by norm_num))) B

/-- **Mutation-acyclicity is decidable in polynomial time.** -/
theorem mutationAcyclic_in_P {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePoly B).val = true ↔ MutationAcyclic B) ∧
      (decidePoly B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 272 :=
  ⟨decidePoly_iff hB, cost_decidePoly_le B⟩

end QuiverMutation
