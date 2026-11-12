import QuiverMutation.Basic

/-!
# Boxes of bounded integer matrices
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The integers in `[-K, K]` (computably). -/
def intBox (K : ℕ) : Finset ℤ := ((List.range (2 * K + 1)).map fun i : ℕ => (i : ℤ) - K).toFinset

lemma mem_intBox {K : ℕ} {x : ℤ} : x ∈ intBox K ↔ |x| ≤ K := by
  simp only [intBox, List.mem_toFinset, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(x + K).toNat, by omega, by omega⟩

/-- Integer matrices with entries in `[-K, K]`. -/
def matBox (n K : ℕ) : Finset (Fin n → Fin n → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => intBox K

lemma mem_matBox {K : ℕ} {M : Fin n → Fin n → ℤ} : M ∈ matBox n K ↔ ∀ i j, |M i j| ≤ K := by
  simp [matBox, Fintype.mem_piFinset, mem_intBox]

lemma card_intBox_le (K : ℕ) : (intBox K).card ≤ 2 * K + 1 := by
  unfold intBox
  exact (List.toFinset_card_le _).trans (by simp)

lemma card_matBox_le (n K : ℕ) : (matBox n K).card ≤ (2 * K + 1) ^ (n * n) := by
  unfold matBox
  rw [Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_left (card_intBox_le K) _

end QuiverMutation
