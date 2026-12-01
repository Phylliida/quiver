import Mathlib

/-!
# Theorem N, Lemma 7.1 (n⁶) / §6 (n⁵): geometric counting of good resets charged to one position

`docs/lean-ug/LINN-BLUEPRINT.md` §6. Discounted amplitudes `u_0, …, u_{m−1} > 0` with tails
`Σ_{r>k} u_r ≤ 9240 u_k` (from the future-amplitude budget (4.3)), a first bound `u_0 ≤ 4⁹M/Q₀` (good resets, Lemma
6.2, and `Q` nondecreasing) and a last bound `u_{m−1} ≥ 1/Q₁` (integer amplitudes):

* `geometric_count`: `m ≤ 9241(32 + log₂ M + log₂(Q₁/Q₀)) + 1`;
* `geometric_count'`: for `M ≥ 1`, `Q₀ ≤ Q₁`: `m ≤ 300000(1 + log₂ M + log₂(Q₁/Q₀))`.
-/

namespace QuiverMutation.LinN

open Finset

lemma tail_contract {m : ℕ} {u : ℕ → ℝ} (htail : ∀ k < m, ∑ r ∈ Ico (k + 1) m, u r ≤ 9240 * u k) {k : ℕ}
    (hk : k < m) : 9241 * ∑ r ∈ Ico (k + 1) m, u r ≤ 9240 * ∑ r ∈ Ico k m, u r := by
  rw [sum_eq_sum_Ico_succ_bot hk]
  have := htail k hk
  linarith

/-- **Lemma 7.1.** -/
theorem geometric_count {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℝ} (hpos : ∀ k < m, 0 < u k)
    (htail : ∀ k < m, ∑ r ∈ Ico (k + 1) m, u r ≤ 9240 * u k) {M Q0 Q1 : ℝ} (hM : 0 < M) (hQ0 : 0 < Q0)
    (hQ1 : 0 < Q1) (hfirst : u 0 ≤ 4 ^ 9 * M / Q0) (hlast : 1 / Q1 ≤ u (m - 1)) :
    (m : ℝ) ≤ 9241 * (32 + Real.logb 2 M + Real.logb 2 (Q1 / Q0)) + 1 := by
  set V : ℕ → ℝ := fun k => ∑ r ∈ Ico k m, u r with hV
  have hVpos : ∀ k < m, 0 < V k := fun k hk => by
    simp only [hV]; rw [sum_eq_sum_Ico_succ_bot hk]
    have : 0 ≤ ∑ r ∈ Ico (k + 1) m, u r := sum_nonneg fun r hr => (hpos r (mem_Ico.1 hr).2).le
    linarith [hpos k hk]
  -- `(9241/9240)^k V_k ≤ V_0`
  have hgeo : ∀ k, k < m → (9241 / 9240 : ℝ) ^ k * V k ≤ V 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := tail_contract htail (k := k) (by omega)
      have h2 := ih (by omega)
      rw [pow_succ]
      have hp : (0 : ℝ) ≤ (9241 / 9240) ^ k := by positivity
      have : (9241 / 9240 : ℝ) * V (k + 1) ≤ V k := by simp only [hV]; linarith
      calc (9241 / 9240 : ℝ) ^ k * (9241 / 9240) * V (k + 1) = (9241 / 9240) ^ k * ((9241 / 9240) * V (k + 1)) := by ring
        _ ≤ (9241 / 9240) ^ k * V k := mul_le_mul_of_nonneg_left this hp
        _ ≤ V 0 := h2
  have hV0 : V 0 ≤ 9241 * u 0 := by
    have := htail 0 (by omega)
    simp only [hV]; rw [sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]; linarith
  have hVm : V (m - 1) = u (m - 1) := by
    simp only [hV]; rw [show m = (m - 1) + 1 by omega, Nat.add_sub_cancel, Nat.Ico_succ_singleton, sum_singleton]
  -- `(9241/9240)^(m−1) ≤ 9241 · 4⁹ · M · Q₁/Q₀`
  have hbound : (9241 / 9240 : ℝ) ^ (m - 1) ≤ 9241 * 4 ^ 9 * M * (Q1 / Q0) := by
    have h1 := hgeo (m - 1) (by omega)
    rw [hVm] at h1
    have hum : 0 < u (m - 1) := hpos _ (by omega)
    have h2 : (9241 / 9240 : ℝ) ^ (m - 1) ≤ V 0 / u (m - 1) := by rw [le_div_iff₀ hum]; exact h1
    have h3 : V 0 / u (m - 1) ≤ V 0 * Q1 := by
      rw [div_le_iff₀ hum]
      have : 1 ≤ u (m - 1) * Q1 := by rw [div_le_iff₀ hQ1] at hlast; linarith
      have := hVpos 0 (by omega)
      nlinarith
    have h4 : V 0 * Q1 ≤ 9241 * 4 ^ 9 * M * (Q1 / Q0) := by
      have : u 0 * Q0 ≤ 4 ^ 9 * M := by rw [le_div_iff₀ hQ0] at hfirst; exact hfirst
      rw [show 9241 * 4 ^ 9 * M * (Q1 / Q0) = 9241 * (4 ^ 9 * M) * Q1 / Q0 by ring, le_div_iff₀ hQ0]
      have hu0 : V 0 * Q0 ≤ 9241 * (u 0 * Q0) := by nlinarith
      nlinarith
    linarith
  -- logarithms
  have hlog : ((m - 1 : ℕ) : ℝ) * Real.log (9241 / 9240) ≤
      Real.log (9241 * 4 ^ 9) + Real.log M + Real.log (Q1 / Q0) := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) hM.ne', ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hbound
  have hl1 : 1 / 9241 ≤ Real.log (9241 / 9240) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9241 / 9240 by norm_num)
    norm_num at this ⊢; linarith
  have hl2 : Real.log (9241 * 4 ^ 9) < 32 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hmc] at hlog
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by rw [← hmc]; positivity
  have hR : Real.log 2 * (32 + Real.logb 2 M + Real.logb 2 (Q1 / Q0)) =
      32 * Real.log 2 + Real.log M + Real.log (Q1 / Q0) := by
    simp only [Real.logb]; field_simp
  generalize 32 + Real.logb 2 M + Real.logb 2 (Q1 / Q0) = R at hR ⊢
  have key : ((m : ℝ) - 1) / 9241 ≤ Real.log 2 * R := by
    have h1 : ((m : ℝ) - 1) / 9241 ≤ ((m : ℝ) - 1) * Real.log (9241 / 9240) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hl1 hm1
    calc ((m : ℝ) - 1) / 9241 ≤ ((m : ℝ) - 1) * Real.log (9241 / 9240) := h1
      _ ≤ Real.log (9241 * 4 ^ 9) + Real.log M + Real.log (Q1 / Q0) := hlog
      _ ≤ 32 * Real.log 2 + Real.log M + Real.log (Q1 / Q0) := by
          gcongr
      _ = Real.log 2 * R := hR.symm
  have hR0 : 0 ≤ R := by
    by_contra hneg; push Not at hneg
    have : Real.log 2 * R < 0 := mul_neg_of_pos_of_neg hlog2 hneg
    have : 0 ≤ ((m : ℝ) - 1) / 9241 := by positivity
    linarith
  have : Real.log 2 * R ≤ R := by nlinarith
  linarith

/-- **Lemma 7.1, final form**: `m ≤ 300000 (1 + log₂ M + q)` for `M ≥ 1`, `Q₀ ≤ Q₁`. -/
theorem geometric_count' {m : ℕ} {u : ℕ → ℝ} (hpos : ∀ k < m, 0 < u k)
    (htail : ∀ k < m, ∑ r ∈ Ico (k + 1) m, u r ≤ 9240 * u k) {M Q0 Q1 : ℝ} (hM : 1 ≤ M) (hQ0 : 0 < Q0)
    (hQ01 : Q0 ≤ Q1) (hfirst : 1 ≤ m → u 0 ≤ 4 ^ 9 * M / Q0) (hlast : 1 ≤ m → 1 / Q1 ≤ u (m - 1)) :
    (m : ℝ) ≤ 300000 * (1 + Real.logb 2 M + Real.logb 2 (Q1 / Q0)) := by
  have hL : 0 ≤ Real.logb 2 M := Real.logb_nonneg one_lt_two hM
  have hq : 0 ≤ Real.logb 2 (Q1 / Q0) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hQ0]; linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; positivity
  have := geometric_count hm hpos htail (by linarith) hQ0 (by linarith) (hfirst hm) (hlast hm)
  linarith

end QuiverMutation.LinN
