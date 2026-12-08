import QuiverMutation.CKFin.Flip
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Underlying graphs and cycle quivers (CKFin, definitions)

* `ugraph B`: the underlying simple graph (`i — j` iff `i ≠ j` and `b_ij ≠ 0` or `b_ji ≠ 0`). A quiver is a
  *forest* if `(ugraph B).IsAcyclic`.
* `cycQ n s`: the quiver on `Fin n` whose underlying graph is the `n`-cycle `0 — 1 — ⋯ — (n-1) — 0` with all
  weights `1`; the edge `k — k+1` is oriented `k → k+1` iff `s k`. `pcount s` is the number of arrows
  oriented in the direction of `finRotate`, `n − pcount s` the number in the other direction.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- The underlying simple graph of a quiver. -/
def ugraph (B : Mat n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (B i j ≠ 0 ∨ B j i ≠ 0)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma ugraph_adj_iff {B : Mat n} (hB : IsSkew B) {i j : Fin n} : (ugraph B).Adj i j ↔ B i j ≠ 0 := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rw [hB] at h; exact neg_ne_zero.1 h
  · intro h
    refine ⟨fun e => ?_, Or.inl h⟩
    subst e; have := hB i i; omega

/-- The oriented `n`-cycle with orientation `s`. -/
def cycQ (n : ℕ) (s : Fin n → Bool) : Mat n := fun i j =>
  if j = finRotate n i then (if s i then 1 else -1)
  else if i = finRotate n j then (if s j then -1 else 1)
  else 0

/-- The number of arrows oriented like `finRotate`. -/
def pcount (s : Fin n → Bool) : ℕ := (Finset.univ.filter fun k => s k = true).card

lemma pcount_le (s : Fin n → Bool) : pcount s ≤ n := by
  unfold pcount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma finRotate_finRotate_ne (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [finRotate_apply, finRotate_apply]
  intro h
  have h2 := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add, Fin.val_one'] at h2
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) (m+1) with h3 | h3
  · rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega), Nat.mod_eq_of_lt h3] at h2
    rcases Nat.lt_or_ge (i.val + 1 + 1) (m+1) with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h2; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h2; omega
  · have : i.val + 1 = m + 1 := by omega
    rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega), this, Nat.mod_self] at h2
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < m + 1 by omega)] at h2; omega

lemma finRotate_ne_self (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [finRotate_apply]
  intro h
  have h2 := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one'] at h2
  have hi := i.isLt
  rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)] at h2
  rcases Nat.lt_or_ge (i.val + 1) (m+1) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · have : i.val + 1 = m + 1 := by omega
    rw [this, Nat.mod_self] at h2; omega

/-- Both neighbours relations cannot hold at once. -/
lemma not_both_adj (hn : 3 ≤ n) {i j : Fin n} (h1 : j = finRotate n i) (h2 : i = finRotate n j) :
    False := by
  apply finRotate_finRotate_ne hn i
  rw [← h1, ← h2]

lemma cycQ_isSkew (hn : 3 ≤ n) (s : Fin n → Bool) : IsSkew (cycQ n s) := by
  intro i j
  unfold cycQ
  by_cases h1 : j = finRotate n i
  · have h2 : ¬ i = finRotate n j := fun h => not_both_adj hn h1 h
    rw [if_neg h2, if_pos h1, if_pos h1]
    cases s i <;> simp
  · by_cases h2 : i = finRotate n j
    · rw [if_pos h2, if_neg h1, if_pos h2]; cases s j <;> simp
    · simp only [h1, h2, if_false, neg_zero]

lemma abs_cycQ (hn : 3 ≤ n) (s : Fin n → Bool) (i j : Fin n) :
    |cycQ n s i j| = if j = finRotate n i ∨ i = finRotate n j then 1 else 0 := by
  simp only [cycQ]
  by_cases h1 : j = finRotate n i
  · rw [if_pos h1, if_pos (Or.inl h1)]; cases s i <;> simp
  · by_cases h2 : i = finRotate n j
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; cases s j <;> simp
    · rw [if_neg h1, if_neg h2, if_neg (by tauto)]; simp

end CKFin

end QuiverMutation
