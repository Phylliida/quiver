import QuiverMutation.Paper.Time.Lip

/-!
# Numerical inequalities between `D`, `𝓗`, the precision and the Lipschitz constants

With `n ≥ 2`, `β ≥ 1`, `D = n!(β+2)ⁿ + 1`, `𝓗 = (nD)^{2n²}` and `p = ⌈(4n+8) log₂ 𝓗⌉`:
* `delta_le`: the bisection width `2/2^{p+1}` is at most `𝓗^{-(4n+8)}`;
* `LK_le`, `LM_le`: the Lipschitz constants of `K(U)(t)` and `adj M(t)` on `[1, D]` are at most `𝓗³`;
* `small_of_lip`: `L ≤ 𝓗³` and `|ρ - ρ̂| ≤ 2/2^{p+1}` give `L|ρ - ρ̂| < 𝓗^{1-n}/2`.
-/

namespace QuiverMutation.Paper

variable {n : ℕ}

lemma Dn_ge (n β : ℕ) (hn : 1 ≤ n) : (β : ℝ) + 2 ≤ Dn n β := by
  have h1 : β + 2 ≤ (β + 2) ^ n := Nat.le_self_pow (by omega) _
  have h2 : 1 ≤ n.factorial := Nat.factorial_pos n
  have : β + 2 ≤ Dn n β := by unfold Dn; nlinarith
  exact_mod_cast this

lemma Hn_real (n β : ℕ) : (Hn n β : ℝ) = ((n : ℝ) * Dn n β) ^ (2 * n ^ 2) := by
  unfold Hn; push_cast; ring

lemma factorial_le_real (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n

/-- `x^a ≤ x^b` for `1 ≤ x`, `a ≤ b`. -/
lemma pow_mono' {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (h : a ≤ b) : x ^ a ≤ x ^ b := pow_le_pow_right₀ hx h

lemma one_le_nD {n β : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) * Dn n β := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Dn_ge n β hn
  nlinarith

/-- **The Lipschitz constant of `K(U)(t)`** on `[0, D]` is at most `𝓗³`. -/
theorem LK_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 1 ≤ β) : LK n β (Dn n β) ≤ (Hn n β : ℝ) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hD : (β : ℝ) + 2 ≤ (Dn (k + 2) β : ℝ) := Dn_ge (k + 2) β (by omega)
  set K : ℝ := ((k + 2 : ℕ) : ℝ)
  set D : ℝ := (Dn (k + 2) β : ℝ)
  have hK : 1 ≤ K := by simp only [K]; push_cast; linarith
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hD2 : 2 ≤ D := by linarith
  have hbD : (β : ℝ) ≤ D := by linarith
  have hKD : 1 ≤ K * D := by nlinarith
  have hfac := factorial_le_real (k + 2)
  have h1 : (β : ℝ) * (1 + D) ≤ D ^ 3 := by
    have : (β : ℝ) * (1 + D) ≤ D * (1 + D) := mul_le_mul_of_nonneg_right hbD (by linarith)
    have h2 : 1 + D ≤ D ^ 2 := by nlinarith
    have h3 : D * (1 + D) ≤ D * D ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
    calc (β : ℝ) * (1 + D) ≤ D * D ^ 2 := this.trans h3
      _ = D ^ 3 := by ring
  have hsub : k + 2 - 1 = k + 1 := by omega
  unfold LK
  rw [hsub]
  calc K ^ 2 * (β : ℝ) ^ 2 * ((k + 2).factorial * (K * ((β : ℝ) * (1 + D)) ^ (k + 1) * β))
      ≤ K ^ 2 * D ^ 2 * (K ^ (k + 2) * (K * (D ^ 3) ^ (k + 1) * D)) := by gcongr
    _ = K ^ (k + 5) * D ^ (3 * k + 6) := by rw [← pow_mul]; ring
    _ ≤ (K * D) ^ (k + 5) * (K * D) ^ (3 * k + 6) := by
        gcongr
        · exact le_mul_of_one_le_right (by linarith) (by linarith)
        · exact le_mul_of_one_le_left (by linarith) hK
    _ = (K * D) ^ (4 * k + 11) := by rw [← pow_add]; ring_nf
    _ ≤ (K * D) ^ (3 * (2 * (k + 2) ^ 2)) := pow_mono' hKD (by nlinarith)
    _ = (Hn (k + 2) β : ℝ) ^ 3 := by rw [Hn_real, ← pow_mul, mul_comm (2 * (k + 2) ^ 2) 3]

/-- **The Lipschitz constant of `adj M(t)`** on `[1, D]` is at most `𝓗³`. -/
theorem LM_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 1 ≤ β) : LM n β (Dn n β) ≤ (Hn n β : ℝ) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hD : (β : ℝ) + 2 ≤ (Dn (k + 2) β : ℝ) := Dn_ge (k + 2) β (by omega)
  set K : ℝ := ((k + 2 : ℕ) : ℝ)
  set D : ℝ := (Dn (k + 2) β : ℝ)
  have hK : 1 ≤ K := by simp only [K]; push_cast; linarith
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hD2 : 2 ≤ D := by linarith
  have hKD : 1 ≤ K * D := by nlinarith
  have hfac := factorial_le_real (k + 2)
  have hsub : k + 2 - 1 = k + 1 := by omega
  have hEM : EM (k + 2) β D ≤ D ^ (k + 2) := by
    unfold EM; rw [hsub]
    have : D * D ^ (k + 1) = D ^ (k + 2) := by rw [← pow_succ']
    nlinarith [pow_pos (show (0 : ℝ) < D by linarith) (k + 1)]
  have hEM0 : 0 ≤ EM (k + 2) β D := by unfold EM; positivity
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ K := by simp only [K]; push_cast; linarith
  unfold LM
  rw [hsub]
  have h3 : ((β : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) * D ^ (k + 1) ≤ D * K * D ^ (k + 1) := by
    have : (β : ℝ) + 1 ≤ D := by linarith
    gcongr
  calc ((k + 2).factorial : ℝ) * (K * EM (k + 2) β D ^ (k + 1) * (((β : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) * D ^ (k + 1)))
      ≤ K ^ (k + 2) * (K * (D ^ (k + 2)) ^ (k + 1) * (D * K * D ^ (k + 1))) := by gcongr
    _ = K ^ (k + 4) * D ^ ((k + 2) * (k + 1) + (k + 2)) := by rw [← pow_mul]; ring
    _ ≤ (K * D) ^ (k + 4) * (K * D) ^ ((k + 2) * (k + 1) + (k + 2)) := by
        gcongr
        · exact le_mul_of_one_le_right (by linarith) (by linarith)
        · exact le_mul_of_one_le_left (by linarith) hK
    _ = (K * D) ^ (k + 4 + ((k + 2) * (k + 1) + (k + 2))) := by rw [← pow_add]
    _ ≤ (K * D) ^ (3 * (2 * (k + 2) ^ 2)) := pow_mono' hKD (by nlinarith)
    _ = (Hn (k + 2) β : ℝ) ^ 3 := by rw [Hn_real, ← pow_mul, mul_comm (2 * (k + 2) ^ 2) 3]

/-- **The bisection width.** -/
theorem delta_le (n β : ℕ) : (2 : ℝ) / 2 ^ (gridP n β) ≤ ((Hn n β : ℝ) ^ (4 * n + 8))⁻¹ := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (Hn n β ^ (4 * n + 8))
  have hH : (0 : ℝ) < (Hn n β : ℝ) ^ (4 * n + 8) := by
    have := one_le_Hn n β
    have : (0 : ℝ) < Hn n β := by exact_mod_cast (show 0 < Hn n β by omega)
    positivity
  have h' : ((Hn n β : ℝ) ^ (4 * n + 8)) ≤ 2 ^ precP n β := by
    unfold precP; exact_mod_cast h
  rw [gridP, pow_succ, div_mul_eq_div_div_swap, div_self (by norm_num : (2 : ℝ) ≠ 0), one_div]
  exact inv_anti₀ hH h'

/-- **A Lipschitz bound `L ≤ 𝓗³` over the bisection width is below the margin.** -/
theorem small_of_lip {n β : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : L ≤ (Hn n β : ℝ) ^ 3) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 2 / 2 ^ (gridP n β)) :
    L * d ≤ ((Hn n β : ℝ) ^ (4 * n + 5))⁻¹ := by
  have hH := two_le_Hn (β := β) hn
  have hH0 : (0 : ℝ) < Hn n β := by linarith
  have h1 := (hd.trans (delta_le n β))
  calc L * d ≤ (Hn n β : ℝ) ^ 3 * ((Hn n β : ℝ) ^ (4 * n + 8))⁻¹ :=
        mul_le_mul hL h1 hd0 (by positivity)
    _ = ((Hn n β : ℝ) ^ (4 * n + 5))⁻¹ := by
        rw [show 4 * n + 8 = 3 + (4 * n + 5) by ring, pow_add]
        field_simp

/-- `𝓗^{-(4n+5)} < 𝓗^{1-n}/2`. -/
theorem margin_gap {n β : ℕ} (hn : 2 ≤ n) :
    ((Hn n β : ℝ) ^ (4 * n + 5))⁻¹ < (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 2 := by
  have hH := two_le_Hn (β := β) hn
  have hH0 : (0 : ℝ) < Hn n β := by linarith
  have e : (Hn n β : ℝ) ^ (1 - (n : ℤ)) = ((Hn n β : ℝ) ^ (n - 1))⁻¹ := by
    rw [show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring,
      zpow_neg, zpow_natCast]
  rw [e, div_eq_mul_inv, ← mul_inv]
  apply inv_strictAnti₀ (by positivity)
  have h1 : (Hn n β : ℝ) ^ (4 * n + 5) = (Hn n β : ℝ) ^ (n - 1) * (Hn n β : ℝ) ^ (3 * n + 6) := by
    rw [← pow_add]; congr 1; omega
  rw [h1]
  have h2 : (2 : ℝ) < (Hn n β : ℝ) ^ (3 * n + 6) := by
    have : (2 : ℝ) ^ 2 ≤ (Hn n β : ℝ) ^ (3 * n + 6) :=
      (pow_le_pow_left₀ (by norm_num) hH 2).trans (pow_mono' (by linarith) (by omega))
    nlinarith
  have hpos : 0 < (Hn n β : ℝ) ^ (n - 1) := by positivity
  exact mul_lt_mul_of_pos_left h2 hpos

end QuiverMutation.Paper
