import QuiverMutation.Positivity.ThetaConj

/-!
# Mutation of the extended matrix

`mutate_extB`: mutating `extB B0 μ` at a non-frozen vertex `k` gives `extB (mutate k B0) (muMut B0 k μ)`, where the
frozen column evolves by the (tropical) rule `μ'_k = -μ_k`, `μ'_i = μ_i + [B0_{ik}]₊[μ_k]₊ - [-B0_{ik}]₊[-μ_k]₊`.
-/

namespace QuiverMutation.Positivity

open QuiverMutation.SignCoh

variable {n : ℕ}

/-- The mutation of the frozen column. -/
def muMut (B0 : Mat n) (k : Fin n) (μ : Fin n → ℤ) : Fin n → ℤ := fun i =>
  if i = k then -μ k else μ i + pos (B0 i k) * pos (μ k) - pos (-B0 i k) * pos (-μ k)

theorem mutate_extB {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (μ : Fin n → ℤ) :
    mutate k.castSucc (extB B0 μ) = extB (mutate k B0) (muMut B0 k μ) := by
  have hl : Fin.last n ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [mutate, Fin.castSucc_ne_last, hl]; ring
    | cast j =>
      by_cases hj : j = k
      · subst hj; simp [mutate, muMut, Fin.castSucc_ne_last, hl]
      · have hjk : B0 j k = -B0 k j := by rw [hB0 k j]
        simp [mutate, muMut, hj, Fin.castSucc_ne_last, Fin.castSucc_inj, hjk, hl]
        ring
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      by_cases hi : i = k
      · subst hi; simp [mutate, muMut, Fin.castSucc_ne_last, hl]
      · simp [mutate, muMut, hi, Fin.castSucc_ne_last, Fin.castSucc_inj, hl]
    | cast j =>
      simp [mutate, Fin.castSucc_inj]

end QuiverMutation.Positivity
