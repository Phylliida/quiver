import QuiverMutation.Paper.Heights.SizesM

/-!
# Paper §6.3: the trial intervals

With `ρ̂ ≤ ρ` rational, `ρ - ρ̂ ≤ 𝓗^{-n}/(2D)`, `δ̂ = (ρ̂² - 1)/(2n + 2)`, `t_j = 1 + (2j - 1)δ̂`:
the open intervals `(t_j - δ̂, t_j + δ̂)` (`j = 1, …, n + 1`) are disjoint and lie in `(1, ρ²)`;
`ρ² - 1 ≥ 2(ρ - 1) ≥ 2𝓗^{1-n}`, `ρ² - ρ̂² ≤ 𝓗^{-n}`, and `δ̂ ≥ 𝓗^{-n}` (`Paper.text_6_3`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### Arithmetic -/

lemma add_two_le_Dn {n β : ℕ} (hn : 1 ≤ n) : n + 2 ≤ Dn n β := by
  unfold Dn
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ (β + 2) ^ n := Nat.pow_le_pow_left (by omega) n
  have h3 : (β + 2) ^ n ≤ n.factorial * (β + 2) ^ n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  omega

lemma sq_le_Hn {n β : ℕ} (hn : 1 ≤ n) : (n * Dn n β) ^ 2 ≤ Hn n β := by
  unfold Hn
  have hD := two_le_Dn n β
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by nlinarith)

lemma Hn_pos (n β : ℕ) : (0 : ℝ) < Hn n β := by exact_mod_cast one_le_Hn n β

lemma zpow_one_sub (H : ℝ) (hH : H ≠ 0) (n : ℕ) : H ^ (1 - (n : ℤ)) = H * H ^ (-(n : ℤ)) := by
  rw [sub_eq_add_neg, zpow_add₀ hH, zpow_one]

lemma cast_dhat (n : ℕ) (ρh : ℚ) : ((dhat n ρh : ℚ) : ℝ) = ((ρh : ℝ) ^ 2 - 1) / (2 * n + 2) := by
  simp [dhat]

lemma cast_tj (n : ℕ) (ρh : ℚ) (j : ℕ) : ((tj n ρh j : ℚ) : ℝ) = 1 + (2 * j - 1) * (dhat n ρh : ℝ) := by
  simp [tj]

section Trial

variable {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
  {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ)
include h6 hβ hρ

lemma rho_le_D : ρ ≤ Dn n β := by
  have hz : ((fU U).map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    rw [isRoot_map_iff_aeval, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ.1, Complex.ofReal_zero]
  have := roots_le_D h6.unitri hβ hz
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self ρ).trans this

lemma rho_sq_le_H : ρ ^ 2 ≤ Hn n β := by
  have h1 := rho_le_D h6 hβ hρ
  have h0 : 0 < ρ := by linarith [one_lt_of_setting h6 hρ]
  have hn : 1 ≤ n := by have := h6.stand.two_le; omega
  have h2 : ((Dn n β : ℕ) : ℝ) ^ 2 ≤ Hn n β := by
    have : Dn n β ^ 2 ≤ Hn n β := by
      have := sq_le_Hn (β := β) hn
      have : Dn n β ^ 2 ≤ (n * Dn n β) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hn) 2
      omega
    exact_mod_cast this
  nlinarith

variable {ρh : ℚ} (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
include hρh hρh'

lemma rho_sq_sub_le : ρ ^ 2 - (ρh : ℝ) ^ 2 ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) := by
  have h1 := rho_le_D h6 hβ hρ
  have hD : (0 : ℝ) < Dn n β := by exact_mod_cast (by have := two_le_Dn n β; omega : 0 < Dn n β)
  have hρ0 : 0 < ρ := by linarith [one_lt_of_setting h6 hρ]
  have h2 : ρ ^ 2 - (ρh : ℝ) ^ 2 ≤ (ρ - ρh) * (2 * Dn n β) := by nlinarith
  calc ρ ^ 2 - (ρh : ℝ) ^ 2 ≤ (ρ - ρh) * (2 * Dn n β) := h2
    _ ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β) * (2 * Dn n β) :=
        mul_le_mul_of_nonneg_right hρh' (by positivity)
    _ = (Hn n β : ℝ) ^ (-(n : ℤ)) := by field_simp

lemma dhat_ge : (Hn n β : ℝ) ^ (-(n : ℤ)) ≤ (dhat n ρh : ℝ) := by
  have hn := h6.stand.two_le
  have hH0 := Hn_pos n β
  have h1 := rho_sub_one_ge_H h6 hβ hρ
  rw [zpow_one_sub _ hH0.ne'] at h1
  have h2 := rho_sq_sub_le h6 hβ hρ hρh hρh'
  set e := (Hn n β : ℝ) ^ (-(n : ℤ))
  have he : 0 < e := zpow_pos hH0 _
  have hHn : ((n : ℝ) + 3) ≤ Hn n β := by
    have h := D_add_one_le_Hn (β := β) hn
    have h' := add_two_le_Dn (β := β) (by omega : 1 ≤ n)
    have : n + 3 ≤ Hn n β := by omega
    exact_mod_cast this
  have h4 : ((n : ℝ) + 3) * e ≤ (Hn n β : ℝ) * e := mul_le_mul_of_nonneg_right hHn he.le
  rw [cast_dhat, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ρ - 1)]

lemma dhat_pos : (0 : ℝ) < dhat n ρh :=
  (zpow_pos (Hn_pos n β) _).trans_le (dhat_ge h6 hβ hρ hρh hρh')

lemma rhoh_pos : (0 : ℝ) < ρh := by
  have hρ1 := one_lt_of_setting h6 hρ
  have h1 : (Hn n β : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast one_le_Hn n β) (by omega)
  have h2D : (1 : ℝ) ≤ 2 * Dn n β := by
    have := two_le_Dn n β
    have : (2 : ℝ) ≤ Dn n β := by exact_mod_cast this
    linarith
  have h3 : (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β) ≤ 1 :=
    (div_le_self (zpow_pos (Hn_pos n β) _).le h2D).trans h1
  linarith

lemma rhoh_sq_le : ((ρh : ℝ)) ^ 2 ≤ ρ ^ 2 := by
  have h0 := rhoh_pos h6 hβ hρ hρh hρh'
  nlinarith

/-- The `j`-th trial interval lies in `(1, ρ²)` (`1 ≤ j ≤ n + 1`). -/
lemma trial_sub (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh) ⊆ Set.Ioo 1 (ρ ^ 2) := by
  have hd := dhat_pos h6 hβ hρ hρh hρh'
  have hsq := rhoh_sq_le h6 hβ hρ hρh hρh'
  have hdd : (2 * n + 2) * (dhat n ρh : ℝ) = (ρh : ℝ) ^ 2 - 1 := by
    rw [cast_dhat]; field_simp
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj2
  intro t ⟨ht1, ht2⟩
  rw [cast_tj] at ht1 ht2
  constructor
  · nlinarith
  · nlinarith

/-- The trial intervals are pairwise disjoint. -/
lemma trial_disjoint (j k : ℕ) (hjk : j ≠ k) :
    Disjoint (Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh))
      (Set.Ioo ((tj n ρh k : ℝ) - dhat n ρh) ((tj n ρh k : ℝ) + dhat n ρh)) := by
  have hd := dhat_pos h6 hβ hρ hρh hρh'
  rw [Set.disjoint_iff]
  rintro t ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [cast_tj] at h1 h2 h3 h4
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith

/-- **Paper §6.3 (the trial rows).** The open intervals `(t_j - δ̂, t_j + δ̂)`, `j = 1, …, n + 1`, are disjoint and lie
in `(1, ρ²)`. Moreover `ρ² - 1 ≥ 2(ρ - 1) ≥ 2𝓗^{1-n}` and `ρ² - ρ̂² ≤ 𝓗^{-n}`, so `δ̂ ≥ 𝓗^{-n}`. -/
theorem text_6_3 :
    (∀ j k : ℕ, j ≠ k →
      Disjoint (Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh))
        (Set.Ioo ((tj n ρh k : ℝ) - dhat n ρh) ((tj n ρh k : ℝ) + dhat n ρh))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh) ⊆ Set.Ioo 1 (ρ ^ 2)) ∧
    2 * (ρ - 1) ≤ ρ ^ 2 - 1 ∧ 2 * (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ 2 * (ρ - 1) ∧
    ρ ^ 2 - (ρh : ℝ) ^ 2 ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) ∧
    (Hn n β : ℝ) ^ (-(n : ℤ)) ≤ (dhat n ρh : ℝ) :=
  ⟨fun j k hjk => trial_disjoint h6 hβ hρ hρh hρh' j k hjk,
    fun j hj1 hj2 => trial_sub h6 hβ hρ hρh hρh' j hj1 hj2,
    by nlinarith [sq_nonneg (ρ - 1)],
    by linarith [rho_sub_one_ge_H h6 hβ hρ],
    rho_sq_sub_le h6 hβ hρ hρh hρh', dhat_ge h6 hβ hρ hρh hρh'⟩

end Trial

end QuiverMutation.Paper
