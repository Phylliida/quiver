import QuiverMutation.TLPRank4.Frozen
namespace QuiverMutation.TLP
open Matrix QuiverMutation QuiverMutation.COQ
variable {n : ℕ}
instance (B : Mat n) (g : Fin n → Fin n → ℤ) (i j : Fin n) (δ : ℤ) : Decidable (PTest B g i j δ) := by
  unfold PTest
  have : ∀ v : Fin n, Decidable (v ≠ i → v ≠ j →
    (0 < B i v → 0 < B v j → 0 ≤ g i v + g v j - δ ∧ g i v + g v j - δ ≤ 1) ∧
    (0 < B j v → 0 < B v i → 0 ≤ g j v + g v i + δ ∧ g j v + g v i + δ ≤ 1) ∧
    (B i v ≠ 0 → B j v ≠ 0 →
      -1 ≤ δ - (cost B g i v - cost B g j v) ∧ δ - (cost B g i v - cost B g j v) ≤ 1)) :=
    fun v => by
      have h1 : Decidable (0 < B i v → 0 < B v j → 0 ≤ g i v + g v j - δ ∧ g i v + g v j - δ ≤ 1) := inferInstance
      have h2 : Decidable (0 < B j v → 0 < B v i → 0 ≤ g j v + g v i + δ ∧ g j v + g v i + δ ≤ 1) := inferInstance
      have h3 : Decidable (B i v ≠ 0 → B j v ≠ 0 →
        -1 ≤ δ - (cost B g i v - cost B g j v) ∧ δ - (cost B g i v - cost B g j v) ≤ 1) := inferInstance
      infer_instance
  infer_instance
end QuiverMutation.TLP
