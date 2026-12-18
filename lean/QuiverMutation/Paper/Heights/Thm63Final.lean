import QuiverMutation.Paper.Heights.Thm63Main

/-!
# Paper Theorem 6.3 (thm:heights) and the bit counts of §6.2–6.3

* `Paper.thm_6_3`: for at least one `j ∈ {1, …, n+1}` the row `w_j` satisfies Hypothesis (H); every entry of every
  `w_j` is at most `3𝓗^{4n+6}` in absolute value (the explicit bound proved in the appendix).
* `Paper.thm_6_3_bits`: every entry of every `w_j` has at most `2 + (4n+6)·2n²·(n+1)·S` bits,
  `S = size(n) + size(β) + 2` (`O(n⁴ log(nβ))`).
* `Paper.text_6_2_bits`: `D` and `𝓗` have at most `(n+1)S + 1` and `2n²(n+1)S + 1` bits (`O(n³ log(nβ))`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-- **Theorem 6.3 (thm:heights).** In the setting of §6 (`U` the companion with a frame `(E, L)`, `E` connected with
`G_E` indefinite, `|U_ij| ≤ β` off the diagonal, `ρ` the largest real root of `f`), let `ρ̂ ≤ ρ` be rational with
`ρ - ρ̂ ≤ 𝓗^{-n}/(2D)`, `t_j = 1 + (2j-1)δ̂`, `𝓜 = 𝓗^{4n+4}`, and let `w_j` (`j = 1, …, n+1`) be integer rows with
`|w_j - 𝓜(x - t_j y)| ≤ 1` entrywise (6.3). For at least one `j`, the row `w_j` satisfies Hypothesis (H) of §5 for
`U`. Every entry of every `w_j` satisfies `|w_j| ≤ 3𝓗^{4n+6}` (so it has `O(n⁴ log(nβ))` bits, `thm_6_3_bits`). -/
theorem thm_6_3 [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
    (w : ℕ → Vec n)
    (hw : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      |(w j i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    (∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ HypH U (w j)) ∧
    ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i, |w j i| ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := by
  obtain ⟨η, ξ, hP⟩ := exists_perron_at h6 hρ
  have hq : 0 < |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0| :=
    abs_pos.2 (div_ne_zero (aL_ne_zero h6 hP 0) (bL_ne_zero h6 hP 0))
  obtain ⟨j, hj1, hj2, hfree⟩ := exists_free h6 hβ hρ hρh hρh' hP hq
  refine ⟨⟨j, hj1, hj2, hypH_of_free h6 hβ hρ hρh hρh' hP hj1 hj2 hfree (hw j hj1 hj2)⟩, ?_⟩
  intro j hj1 hj2 i
  have hn := h6.stand.two_le
  set H : ℝ := (Hn n β : ℝ) with hHdef
  have hH2 : (2 : ℝ) ≤ H := two_le_Hn hn
  have hδ := dhat_pos h6 hβ hρ hρh hρh'
  have ht := trial_sub h6 hβ hρ hρh hρh' j hj1 hj2 (show ((tj n ρh j : ℚ) : ℝ) ∈ Set.Ioo _ _ from
    ⟨by linarith, by linarith⟩)
  have hρH := rho_sq_le_H h6 hβ hρ
  have htH : ((tj n ρh j : ℚ) : ℝ) ≤ H := by linarith [ht.2]
  have ht0 : (0 : ℝ) < (tj n ρh j : ℚ) := by linarith [ht.1]
  have hx := abs_KU_le h6 hβ hρ i 0
  have hy : |yRow U ρ i| ≤ H := by
    simp only [yRow, abs_mul, abs_neg]
    calc |(SignType.sign (KU U ρ 0 0) : ℝ)| * |KU U ρ 0 i| ≤ 1 * H :=
          mul_le_mul (abs_sign_le _) (abs_KU_le h6 hβ hρ 0 i) (abs_nonneg _) zero_le_one
      _ = H := one_mul H
  have hxy : |xRow U ρ i - (tj n ρh j : ℝ) * yRow U ρ i| ≤ 2 * H ^ 2 := by
    calc |xRow U ρ i - (tj n ρh j : ℝ) * yRow U ρ i|
        ≤ |xRow U ρ i| + |(tj n ρh j : ℝ) * yRow U ρ i| := abs_sub _ _
      _ = |xRow U ρ i| + (tj n ρh j : ℝ) * |yRow U ρ i| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ H + H * H := by gcongr; exact hx
      _ ≤ 2 * H ^ 2 := by
          have : H ≤ H ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          linarith [show H * H = H ^ 2 by ring]
  have hM : (Mn n β : ℝ) = H ^ (4 * n + 4) := by simp [Mn, hHdef]
  have hwi := hw j hj1 hj2 i
  have hbound : |(w j i : ℝ)| ≤ 3 * H ^ (4 * n + 6) := by
    have h1 : |(w j i : ℝ)| ≤ 1 + Mn n β * |xRow U ρ i - (tj n ρh j : ℝ) * yRow U ρ i| := by
      have := abs_sub_abs_le_abs_sub (w j i : ℝ) (Mn n β * (xRow U ρ i - (tj n ρh j : ℝ) * yRow U ρ i))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Mn n β)] at this
      linarith
    have h2 : (Mn n β : ℝ) * |xRow U ρ i - (tj n ρh j : ℝ) * yRow U ρ i| ≤ H ^ (4 * n + 4) * (2 * H ^ 2) := by
      rw [hM]; exact mul_le_mul_of_nonneg_left hxy (by positivity)
    have h3 : (1 : ℝ) ≤ H ^ (4 * n + 6) := one_le_pow₀ (by linarith)
    have h4 : H ^ (4 * n + 4) * (2 * H ^ 2) = 2 * H ^ (4 * n + 6) := by ring
    linarith
  have : ((|w j i| : ℤ) : ℝ) ≤ ((3 * (Hn n β : ℤ) ^ (4 * n + 6) : ℤ) : ℝ) := by
    push_cast; rw [← hHdef]; exact hbound
  exact_mod_cast this

/-! ### Bit counts -/

/-- `2n(β + 2) ≤ 2^S` with `S = size(n) + size(β) + 2`. -/
lemma two_n_beta_le (n β : ℕ) : 2 * n * (β + 2) ≤ 2 ^ (Nat.size n + Nat.size β + 2) := by
  have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h2 : β < 2 ^ Nat.size β := Nat.lt_size_self β
  have h3 : 1 ≤ 2 ^ Nat.size β := Nat.one_le_two_pow
  have h4 : β + 2 ≤ 2 ^ (Nat.size β + 1) := by rw [pow_succ]; omega
  calc 2 * n * (β + 2) ≤ 2 * 2 ^ Nat.size n * 2 ^ (Nat.size β + 1) := by
        gcongr <;> omega
    _ = 2 ^ (Nat.size n + Nat.size β + 2) := by ring

/-- `nD ≤ (2n(β+2))^{n+1}`. -/
lemma nD_le (n β : ℕ) : n * Dn n β ≤ (2 * n * (β + 2)) ^ (n + 1) := by
  unfold Dn
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : 1 ≤ (β + 2) ^ n := Nat.one_le_pow _ _ (by omega)
  have h3 : n.factorial * (β + 2) ^ n + 1 ≤ 2 * (n ^ n * (β + 2) ^ n) := by
    have : n.factorial * (β + 2) ^ n ≤ n ^ n * (β + 2) ^ n := Nat.mul_le_mul_right _ h1
    have : 1 ≤ n.factorial * (β + 2) ^ n := Nat.mul_pos (Nat.factorial_pos n) h2
    omega
  calc n * (n.factorial * (β + 2) ^ n + 1) ≤ n * (2 * (n ^ n * (β + 2) ^ n)) := Nat.mul_le_mul_left _ h3
    _ = 2 * n ^ (n + 1) * (β + 2) ^ n := by ring
    _ ≤ 2 ^ (n + 1) * n ^ (n + 1) * (β + 2) ^ (n + 1) := by
        gcongr
        · exact Nat.le_self_pow (by omega) 2
        · omega
        · omega
    _ = (2 * n * (β + 2)) ^ (n + 1) := by rw [mul_pow, mul_pow]

lemma Hn_le_two_pow (n β : ℕ) :
    Hn n β ≤ 2 ^ (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := by
  unfold Hn
  calc (n * Dn n β) ^ (2 * n ^ 2) ≤ ((2 * n * (β + 2)) ^ (n + 1)) ^ (2 * n ^ 2) :=
        Nat.pow_le_pow_left (nD_le n β) _
    _ ≤ ((2 ^ (Nat.size n + Nat.size β + 2)) ^ (n + 1)) ^ (2 * n ^ 2) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (two_n_beta_le n β) _) _
    _ = 2 ^ (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := by
        rw [← pow_mul, ← pow_mul]; ring_nf

/-- **Paper §6.2**: `D` and `𝓗` have `O(n³ log(nβ))` bits: with `S = size(n) + size(β) + 2`,
`size D ≤ (n+1)S + 1` and `size 𝓗 ≤ 2n²(n+1)S + 1`. -/
theorem text_6_2_bits (n β : ℕ) (hn : 1 ≤ n) :
    Nat.size (Dn n β) ≤ (n + 1) * (Nat.size n + Nat.size β + 2) + 1 ∧
    Nat.size (Hn n β) ≤ 2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2)) + 1 := by
  constructor
  · rw [Nat.size_le]
    have h1 : Dn n β ≤ n * Dn n β := Nat.le_mul_of_pos_left _ hn
    have h2 := nD_le n β
    have h3 : (2 * n * (β + 2)) ^ (n + 1) ≤ (2 ^ (Nat.size n + Nat.size β + 2)) ^ (n + 1) :=
      Nat.pow_le_pow_left (two_n_beta_le n β) _
    rw [← pow_mul] at h3
    rw [pow_succ]
    have : 0 < 2 ^ ((Nat.size n + Nat.size β + 2) * (n + 1)) := by positivity
    rw [mul_comm (n + 1)]
    omega
  · rw [Nat.size_le, pow_succ]
    have := Hn_le_two_pow n β
    have : 0 < 2 ^ (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := by positivity
    omega

/-- **Theorem 6.3, bit count**: every entry of every `w_j` has at most
`2 + (4n+6)·2n²·(n+1)·(size(n) + size(β) + 2)` bits, i.e. `O(n⁴ log(nβ))`. -/
theorem thm_6_3_bits [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
    (w : ℕ → Vec n)
    (hw : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      |(w j i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      Nat.size (w j i).natAbs ≤ 2 + (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := by
  intro j hj1 hj2 i
  have h1 := (thm_6_3 h6 hβ hρ hρh hρh' w hw).2 j hj1 hj2 i
  set K := 2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))
  have h2 : (w j i).natAbs ≤ 3 * Hn n β ^ (4 * n + 6) := by
    have : ((w j i).natAbs : ℤ) ≤ ((3 * Hn n β ^ (4 * n + 6) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact h1
    exact_mod_cast this
  have h3 : Hn n β ^ (4 * n + 6) ≤ (2 ^ K) ^ (4 * n + 6) := Nat.pow_le_pow_left (Hn_le_two_pow n β) _
  rw [Nat.size_le]
  rw [← pow_mul] at h3
  have : 2 ^ (2 + (4 * n + 6) * K) = 4 * 2 ^ (K * (4 * n + 6)) := by
    rw [pow_add, mul_comm (4 * n + 6) K]; norm_num
  rw [this]
  have : 0 < 2 ^ (K * (4 * n + 6)) := by positivity
  omega

end QuiverMutation.Paper
