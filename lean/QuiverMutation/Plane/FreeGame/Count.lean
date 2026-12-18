import QuiverMutation.Plane.FreeGame.Settle

/-! The one-game extension with structural tests. Adapted from the project's
`UnitAlgo` proofs; all uses of its fuelled game are in proofs only. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ}
def total (n : ℕ) := (n+2)*bill n + 3*n + cCheck n

lemma cost_settle_le (v : Fin n) :
    ∀ us (I : Finset (Fin n)) (M : Mat n) ms,
      (settle v us I M ms).cost ≤ us.length * (bill n + 1) := by
  intro us
  induction us with
  | nil => intro I M ms; simp [settle]
  | cons u us ih =>
    intro I M ms
    have hX : bill n + 1 + us.length * (bill n + 1) =
        (us.length + 1) * (bill n + 1) := by
      ring
    simp only [settle, List.length_cons, cost_bind, cost_tick]
    split_ifs
    · have := ih I M ms; nlinarith
    · simp only [cost_bind]
      have h1 := checked_cost I u M ms
      split
      · rename_i M' ms' _
        have := ih (insert u I) M' ms'; omega
      · simp only [cost_pure]; omega

lemma cost_retry_le (M : Mat n) (ms : List (Fin n)) (v : Fin n) :
    (retry M ms v).cost ≤ 2 * n + bill n + cCheck n := by
  simp only [retry, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; omega
  · rename_i p _
    simp only [cost_bind]
    have h1 := checked_cost (Finset.univ.erase p) p M ms
    split
    · rw [UnitAlgo.cost_checkC]; omega
    · simp only [cost_pure]; omega

lemma cost_extendC_le (B : Mat n) (v : Fin n) : (extendC B v).cost ≤ total n := by
  have h0 := cost_settle_le v (List.finRange n) ∅ B []
  rw [List.length_finRange] at h0
  have hX : n * (bill n + 1) + bill n + bill n =
      (n + 2) * (bill n) + n := by ring
  unfold total
  simp only [extendC, cost_bind]
  split
  · simp only [cost_pure]; omega
  · rename_i M ms _
    simp only [cost_bind]
    have h1 := checked_cost (Finset.univ.erase v) v M ms
    split
    · rw [UnitAlgo.cost_checkC]; omega
    · rename_i M' ms' _
      have := cost_retry_le M' ms' v; omega
    · simp only [cost_pure]; omega


end QuiverMutation.Plane.FreeGame
