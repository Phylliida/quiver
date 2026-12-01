import QuiverMutation.Ren.Compat
open scoped commutatorElement
variable {G : Type*} [Group G] {g₁ g₂ g₃ g : G}


theorem conj_eq_commutatorElement_mul : MulAut.conj g₁ g₂ = ⁅g₁, g₂⁆ * g₂ := by
  simp [commutatorElement_def]

theorem commutatorElement_mul_left_eq_conj_mul (a b c : G) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_right_eq_mul_conj (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * b * ⁅a, c⁆ * b⁻¹ := by
  simp [mul_assoc, commutatorElement_def]


theorem Commute.commutatorElement_pow_left {a b : G} (h : Commute a ⁅a, b⁆) (n : ℕ) :
    ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', commutatorElement_mul_left_eq_conj_mul, ← ih,
      (h.pow_right n).eq, mul_inv_cancel_right]


theorem Commute.commutatorElement_pow_right {a b : G} (h : Commute b ⁅a, b⁆) (n : ℕ) :
    ⁅a, b⁆ ^ n = ⁅a, b ^ n⁆ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', commutatorElement_mul_right_eq_mul_conj, ← ih,
        (h.pow_right n).right_comm, mul_inv_cancel_right]


theorem commutatorElement_inv_left (a b : G) : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅b, a⁆ * a := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_inv_right (a b : G) : ⁅a, b⁻¹⁆ = b⁻¹ * ⁅b, a⁆ * b := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem conj_commutatorElement_left_commutatorElement_mul (a b c : G) :
    a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹ * c * ⁅⁅c⁻¹, a⁆, b⁆ * c⁻¹ * b * ⁅⁅b⁻¹, c⁆, a⁆ * b⁻¹ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem conj_commutatorElement_right_commutatorElement_mul (a b c : G) :
    b * ⁅a, ⁅b⁻¹, c⁆⁆ * b⁻¹ * c * ⁅b, ⁅c⁻¹, a⁆⁆ * c⁻¹ * a * ⁅c, ⁅a⁻¹, b⁆⁆ * a⁻¹ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem commutatorElement_commutatorElement_conj_mul (a b c : G) :
    ⁅⁅a, b⁆, b * c * b⁻¹⁆ * ⁅⁅b, c⁆, c * a * c⁻¹⁆ * ⁅⁅c, a⁆, a * b * a⁻¹⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem commutatorElement_conj_commutatorElement_mul (a b c : G) :
    ⁅a * b * a⁻¹, ⁅c, a⁆⁆ * ⁅c * a * c⁻¹, ⁅b, c⁆⁆ * ⁅b * c * b⁻¹, ⁅a, b⁆⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_left_mul (a b c : G) : ⁅a * b, c⁆ * ⁅c * a, b⁆ * ⁅b * c, a⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_right_mul (a b c : G) : ⁅a, b * c⁆ * ⁅b, c * a⁆ * ⁅c, a * b⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]

namespace Subgroup
variable {H K H₁ H₂ K₁ K₂ : Subgroup G}
theorem commutator_mono_left (h : H₁ ≤ H₂) : ⁅H₁, K⁆ ≤ ⁅H₂, K⁆ := commutator_mono h le_rfl
theorem commutator_mono_right (h : K₁ ≤ K₂) : ⁅H, K₁⁆ ≤ ⁅H, K₂⁆ := commutator_mono le_rfl h
theorem commutator_top_left_eq_bot_iff_le_center : ⁅(⊤ : Subgroup G), H⁆ = ⊥ ↔ H ≤ center G := by
  rw [commutator_comm, commutator_top_right_eq_bot_iff_le_center]
theorem commutator_center_right (H : Subgroup G) : ⁅H, center G⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr fun h _ ↦
    Subgroup.mem_centralizer_iff.mpr fun z hz ↦ (Subgroup.mem_center_iff.mp hz h).symm
theorem commutator_le_of_le {K : Subgroup G} (h₁ : K₁ ≤ K) (h₂ : K₂ ≤ K) : ⁅K₁, K₂⁆ ≤ K :=
  commutator_le.mpr fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem (h₁ ha) (h₂ hb)) (K.inv_mem (h₁ ha))) (K.inv_mem (h₂ hb))
end Subgroup
