import QuiverMutation.Plane.Fuel

/-! # Correctness of the exact contact-two shortcut, allowing zero remainder -/
namespace QuiverMutation.Plane
variable {n : ℕ} {sg : Query n} {φ : Fin n → ℝ} {v d : Vec n} {J : ℕ}

lemma div_test (h : ExactHeight sg φ) (hd : 0 < ev φ d) (k : ℤ) :
    decide (sg (v - k • d) ≠ -1) = true ↔ k ≤ ⌊ev φ v / ev φ d⌋ := by
  rw [decide_eq_true_eq, h.sub, ev_smul, Int.le_floor, le_div_iff₀ hd]

/-- Every returned answer is the floor. No assumption that the floor fits. -/
theorem divide_sound (h : ExactHeight sg φ) (hd : 0 < ev φ d) {k : ℕ}
    (ok : divide sg v d J = some k) :
    1 ≤ k ∧ k ≤ 2*J ∧ (k:ℤ) = ⌊ev φ v / ev φ d⌋ := by
  unfold divide at ok
  dsimp only at ok
  split at ok
  · rename_i ht
    obtain ⟨hl,hu,hf,hn⟩ := ht
    rw [div_test h hd] at hf
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, div_test h hd] at hn
    cases ok; omega
  · cases ok

/-- If the quotient fits, binary search using `size (2*J)` iterations
suffices. `x / d` may be an exact integer. -/
theorem divide_complete (h : ExactHeight sg φ) (hd : 0 < ev φ d) (ha : ev φ d ≤ ev φ v)
    (cap : ⌊ev φ v / ev φ d⌋ ≤ 2*(J:ℤ)) :
    divide sg v d J = some ⌊ev φ v / ev φ d⌋.toNat := by
  let k := ⌊ev φ v / ev φ d⌋
  have hk : (1:ℤ) ≤ k := Int.le_floor.mpr (by push_cast; exact (one_le_div hd).mpr ha)
  have hw : (2:ℤ)*J - 1 < 2^Nat.size (2*J) := by
    have hl : (2:ℤ)*J < 2^Nat.size (2*J) := by exact_mod_cast Nat.lt_size_self (2*J)
    omega
  unfold divide
  dsimp only
  rw [Exact.floorSearch_log (fun i => div_test (v := v) h hd i) _ _ _ hk cap hw]
  simp only [div_test h hd, Bool.not_eq_true', ← Bool.not_eq_true]
  split
  · rfl
  · rename_i bad; exfalso; apply bad; exact ⟨hk, cap, le_rfl, by omega⟩

end QuiverMutation.Plane
