import QuiverMutation.UserImpl.Cap.CapConst
import QuiverMutation.SmallWild

/-!
# The closed form for `n ≥ 3` (CAP-LEAN-BLUEPRINT M10, Lemma 9′)

With `N = n(1+β)` (`capN`) and `ℓ = log N` (`capL`), for `n ≥ 3` and `β ≥ 1` every constant of the chain is
bounded in log form:
`log capCB ≤ nℓ`, `log capX1 ≤ (n²+n)ℓ`, `log capXv ≤ (n³+n²)ℓ`, `log Kc ≤ (n³+n²+n)ℓ`, `log(1+β₀) ≤ (n/2)ℓ`,
`−log ν ≤ (n⁴/2 + 5n²/2 + n/2)ℓ`, `−log capDelta ≤ (n²−n+2)ℓ`, `log capHt ≤ (n⁴/4+n³+13n²/4+3n/4+2)ℓ`,
`log capRfr ≤ (n⁴/4+n³+15n²/4+3n/4+2)ℓ`, `log capG ≤ g ℓ` with `g = n⁴/4+n³+15n²/4+9n/4+1`, and
`log capEL ≤ e ℓ`, `4e = n⁶+5n⁵+27n⁴+40n³+29n²+12n−4 ≤ 4⌈c(n)⌉`.

`capEL_le_big`: `capEL n β ≤ (n(1+β))^⌈c(n)⌉` for `n ≥ 3`, `β ≥ 1`.
-/

namespace QuiverMutation

open Real

/-- `N = n(1+β)`. -/
noncomputable def capN (n β : ℕ) : ℝ := n * (1 + β)

/-- `ℓ = log N`. -/
noncomputable def capL (n β : ℕ) : ℝ := Real.log (capN n β)

lemma log_le_of_le_pow {x N : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ N ^ k) :
    Real.log x ≤ k * Real.log N := by
  calc Real.log x ≤ Real.log (N ^ k) := Real.log_le_log hx h
    _ = k * Real.log N := by rw [Real.log_pow]

lemma one_le_capB0' {n β : ℕ} (hn : 0 < n) : 1 ≤ capB0 n β := by
  unfold capB0
  rw [Nat.le_sqrt]
  nlinarith [Nat.one_le_pow n (1 + β) (by omega)]

lemma capB0_sq_le (n β : ℕ) : ((capB0 n β : ℕ) : ℝ) ^ 2 ≤ n + n * (1 + β) ^ n := by
  have := Nat.sqrt_le' (n + n * (1 + β) ^ n)
  unfold capB0; exact_mod_cast this

lemma capDelta_le_two (n β : ℕ) : capDelta n β ≤ 2 := by
  unfold capDelta
  have h1 : (1 : ℝ) ≤ (capTheta n β + 1) ^ (n - 1) :=
    one_le_pow₀ (by linarith [capTheta_nonneg n β])
  have h2 : (4 : ℝ) ≤ 4 * (2 * n + 1) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma Kc_pos {n β : ℕ} (hn : 0 < n) : 0 < Kc n β := by
  unfold Kc
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < cBound n β := by unfold cBound; positivity
  have hm : (0 : ℝ) < max 1 (n * (n.factorial * cBound n β ^ n)) := lt_max_of_lt_left one_pos
  positivity

lemma capHt_pos {n β : ℕ} (hn : 0 < n) : 0 < capHt n β := by
  unfold capHt
  have h1 := capTheta_nonneg n β
  have h2 := Kc_pos (β := β) hn
  have h3 : 0 < capXv n β := lt_of_lt_of_le one_pos (one_le_capXv n β)
  have h4 : 0 < nuLow n (capB0 n β) := nuLow_pos _ _ hn
  have h5 : 0 < min (capDelta n β) 2 := lt_min (capDelta_pos n β) (by norm_num)
  have h6 : 0 < Real.sqrt (capXv n β * Kc n β) := Real.sqrt_pos.2 (mul_pos h3 h2)
  have h7 : 0 < Real.sqrt (nuLow n (capB0 n β)) := Real.sqrt_pos.2 h4
  positivity

lemma capG_pos {n β : ℕ} (hn : 0 < n) : 0 < capG n β := by
  unfold capG capRfr
  have := capHt_pos (β := β) hn
  have hb : (1 : ℝ) ≤ capB0 n β := by exact_mod_cast one_le_capB0' (β := β) hn
  have : (0 : ℝ) < capB0 n β := by linarith
  positivity

lemma capEL_pos {n β : ℕ} (hn : 0 < n) : 0 < capEL n β := by
  unfold capEL capRbar
  have := capG_pos (β := β) hn
  have := one_le_capX1 n β
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < capX1 n β := by linarith
  positivity

lemma capExp_ge (n : ℕ) :
    (2 * (n : ℝ) ^ 6 + 6 * n ^ 5 + 30 * n ^ 4 + 15 * n ^ 3) ≤ 4 * capExp n := by
  have h3 : 2 * n ^ 6 + 6 * n ^ 5 + 30 * n ^ 4 + 15 * n ^ 3 ≤ 4 * capExp n := by
    unfold capExp
    generalize 2 * n ^ 6 + 6 * n ^ 5 + 30 * n ^ 4 + 15 * n ^ 3 = M
    omega
  exact_mod_cast h3

section Big

variable {n β : ℕ}

lemma big_n (hn : 3 ≤ n) : (3 : ℝ) ≤ n := by exact_mod_cast hn

lemma big_A (hβ : 1 ≤ β) : (2 : ℝ) ≤ 1 + β := by
  have : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  linarith

lemma capN_ge (hn : 3 ≤ n) (hβ : 1 ≤ β) : 2 * (n : ℝ) ≤ capN n β := by
  unfold capN; have := big_A hβ; have := big_n hn; nlinarith

lemma capN_pos (hn : 3 ≤ n) (hβ : 1 ≤ β) : 0 < capN n β := by
  have := capN_ge hn hβ; have := big_n hn; linarith

lemma capL_pos (hn : 3 ≤ n) (hβ : 1 ≤ β) : 0 < capL n β :=
  Real.log_pos (by have := capN_ge hn hβ; have := big_n hn; linarith)

lemma log_n_le (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log n ≤ capL n β :=
  Real.log_le_log (by have := big_n hn; linarith) (by have := capN_ge hn hβ; have := big_n hn; linarith)

lemma log_A_le (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log (1 + β) ≤ capL n β := by
  apply Real.log_le_log (by have := big_A hβ; linarith)
  unfold capN; have := big_A hβ; have := big_n hn; nlinarith

lemma log_three_le (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log 3 ≤ capL n β :=
  Real.log_le_log (by norm_num) (by have := capN_ge hn hβ; have := big_n hn; linarith)

lemma n_pow_ge (hn : 3 ≤ n) : 9 * (n : ℝ) ≤ (n : ℝ) ^ n := by
  have h3 := big_n hn
  have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
  have h2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : 9 * (n : ℝ) ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith [show (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 by ring]

lemma log_le_capL {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ capN n β ^ k) :
    Real.log x ≤ k * capL n β :=
  log_le_of_le_pow hx h

lemma capCB_le (hn : 3 ≤ n) (hβ : 1 ≤ β) : capCB n β ≤ capN n β ^ n := by
  have h9 := n_pow_ge hn
  have hA := big_A hβ
  have h3 := big_n hn
  have hAn : (1 : ℝ) ≤ (1 + β) ^ n := one_le_pow₀ (by linarith)
  have key : 9 * (n : ℝ) * (1 + β) ^ n ≤ (n : ℝ) ^ n * (1 + β) ^ n :=
    mul_le_mul_of_nonneg_right h9 (by positivity)
  have h4 : (1 : ℝ) ≤ n * (1 + β) ^ n := by nlinarith
  unfold capCB capN; rw [mul_pow]
  nlinarith

lemma capCB_pos (n β : ℕ) : 0 < capCB n β := lt_of_lt_of_le one_pos (one_le_capCB n β)

lemma log_capCB (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log (capCB n β) ≤ n * capL n β :=
  log_le_capL (capCB_pos n β) (capCB_le hn hβ)

lemma fact_pos (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n

lemma log_fact (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log (n.factorial : ℝ) ≤ n * capL n β := by
  apply log_le_capL (fact_pos n)
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  have := capN_ge hn hβ; have := big_n hn; linarith

lemma log_fact_mul_le {c : ℝ} (hc : 0 < c) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (hlc : Real.log c ≤ n * capL n β) :
    Real.log ((n.factorial : ℝ) * c ^ n) ≤ ((n : ℝ) ^ 2 + n) * capL n β := by
  rw [Real.log_mul (fact_pos n).ne' (pow_pos hc n).ne', Real.log_pow]
  have h1 := log_fact hn hβ
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc Real.log (n.factorial : ℝ) + n * Real.log c ≤ n * capL n β + n * (n * capL n β) := by gcongr
    _ = ((n : ℝ) ^ 2 + n) * capL n β := by ring

lemma log_capX1 (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capX1 n β) ≤ ((n : ℝ) ^ 2 + n) * capL n β :=
  log_fact_mul_le (capCB_pos n β) hn hβ (log_capCB hn hβ)

lemma log_capXv (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capXv n β) ≤ ((n : ℝ) ^ 3 + n ^ 2) * capL n β := by
  unfold capXv
  rw [Real.log_pow]
  have h := log_capX1 hn hβ
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * Real.log (capX1 n β) ≤ n * (((n : ℝ) ^ 2 + n) * capL n β) := by gcongr
    _ = _ := by ring

lemma cBound_le (n β : ℕ) (hn : 1 ≤ n) : cBound n β ≤ capCB n β := by
  unfold cBound capCB
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) ≤ (1 + β) ^ n := by positivity
  nlinarith

lemma one_le_cBound' (n β : ℕ) : 1 ≤ cBound n β := by
  unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
  linarith

lemma log_Kc (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (Kc n β) ≤ ((n : ℝ) ^ 3 + n ^ 2 + n) * capL n β := by
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (n.factorial : ℝ) * cBound n β ^ n := ⟨_, rfl⟩
  have hc1 := one_le_cBound' n β
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)) (one_le_pow₀ hc1)
  have h3 := big_n hn
  have hnY : 1 ≤ (n : ℝ) * Y := one_le_mul_of_one_le_of_one_le (by linarith) hY1
  have hK : Kc n β = capN n β * Y * ((n : ℝ) * Y) ^ (n - 1) := by
    unfold Kc capN; rw [← hYdef, max_eq_right hnY]
  have hYl : Real.log Y ≤ ((n : ℝ) ^ 2 + n) * capL n β := by
    rw [hYdef]
    exact log_fact_mul_le (by linarith) hn hβ
      ((Real.log_le_log (by linarith) (cBound_le n β (by omega))).trans (log_capCB hn hβ))
  have hNpos := capN_pos hn hβ
  have hY0 : 0 < Y := by linarith
  have e : Real.log (Kc n β) =
      capL n β + Real.log Y + ((n - 1 : ℕ) : ℝ) * (Real.log n + Real.log Y) := by
    rw [hK, Real.log_mul (mul_pos hNpos hY0).ne' (pow_pos (by linarith) _).ne',
      Real.log_mul hNpos.ne' hY0.ne', Real.log_pow, Real.log_mul (by positivity) hY0.ne']
    rfl
  rw [e]
  have hnl := log_n_le hn hβ
  have hn1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have step : capL n β + Real.log Y + ((n - 1 : ℕ) : ℝ) * (Real.log n + Real.log Y)
      ≤ capL n β + ((n : ℝ) ^ 2 + n) * capL n β +
          ((n - 1 : ℕ) : ℝ) * (capL n β + ((n : ℝ) ^ 2 + n) * capL n β) := by gcongr
  refine step.trans (le_of_eq ?_)
  rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma one_add_b0_sq (hn : 3 ≤ n) (hβ : 1 ≤ β) : (1 + (capB0 n β : ℝ)) ^ 2 ≤ capN n β ^ n := by
  have hb1 : (1 : ℝ) ≤ capB0 n β := by exact_mod_cast one_le_capB0' (β := β) (by omega : 0 < n)
  have hsq := capB0_sq_le n β
  set b := (capB0 n β : ℝ)
  have h9 := n_pow_ge hn
  have hA := big_A hβ
  have h3 := big_n hn
  have hAn : (1 : ℝ) ≤ (1 + β) ^ n := one_le_pow₀ (by linarith)
  have key : 9 * (n : ℝ) * (1 + β) ^ n ≤ (n : ℝ) ^ n * (1 + β) ^ n :=
    mul_le_mul_of_nonneg_right h9 (by positivity)
  have h4 : (n : ℝ) ≤ n * (1 + β) ^ n := le_mul_of_one_le_right (by positivity) hAn
  rw [capN, mul_pow]
  nlinarith

lemma log_one_add_b0 (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (1 + (capB0 n β : ℝ)) ≤ (n / 2) * capL n β := by
  have hb : (0 : ℝ) < 1 + (capB0 n β : ℝ) := by positivity
  have h := log_le_capL (pow_pos hb 2) (one_add_b0_sq hn hβ)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

lemma log_b0 (hn : 3 ≤ n) (hβ : 1 ≤ β) : Real.log (capB0 n β : ℝ) ≤ (n / 2) * capL n β := by
  have hb1 : (1 : ℝ) ≤ capB0 n β := by exact_mod_cast one_le_capB0' (β := β) (by omega : 0 < n)
  exact (Real.log_le_log (by linarith) (by linarith)).trans (log_one_add_b0 hn hβ)

lemma log_inv_nu (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    -Real.log (nuLow n (capB0 n β)) ≤ ((n : ℝ) ^ 4 / 2 + 5 * n ^ 2 / 2 + n / 2) * capL n β := by
  have hb1 : (1 : ℝ) ≤ capB0 n β := by exact_mod_cast one_le_capB0' (β := β) (by omega : 0 < n)
  obtain ⟨cB0, hcB0def⟩ : ∃ c, c = cBound n (capB0 n β) := ⟨_, rfl⟩
  obtain ⟨Y0, hY0def⟩ : ∃ Y, Y = (n.factorial : ℝ) * cB0 ^ n := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = (n : ℝ) * (1 + (capB0 n β : ℝ)) * Y0 := ⟨_, rfl⟩
  have h3 := big_n hn
  have hA := big_A hβ
  have hNpos := capN_pos hn hβ
  have hcB0 : cB0 ≤ capN n β * (1 + (capB0 n β : ℝ)) ^ n := by
    have h1 : cB0 = (n + 1) * (1 + (capB0 n β : ℝ)) ^ n + 1 := by rw [hcB0def, cBound]; ring
    have h2 : (1 : ℝ) ≤ (1 + (capB0 n β : ℝ)) ^ n := one_le_pow₀ (by linarith)
    have h4 : (n : ℝ) + 2 ≤ capN n β := by have := capN_ge hn hβ; linarith
    rw [h1]
    nlinarith
  have hc1 : 1 ≤ cB0 := by rw [hcB0def]; exact one_le_cBound' _ _
  have hb0 : (0 : ℝ) < 1 + (capB0 n β : ℝ) := by linarith
  have hlcB0 : Real.log cB0 ≤ (1 + (n : ℝ) ^ 2 / 2) * capL n β := by
    have h1 := Real.log_le_log (by linarith) hcB0
    rw [Real.log_mul hNpos.ne' (pow_pos hb0 _).ne', Real.log_pow] at h1
    have h2 := log_one_add_b0 hn hβ
    have h0 : (0 : ℝ) ≤ n := by linarith
    have step : capL n β + n * Real.log (1 + (capB0 n β : ℝ)) ≤ capL n β + n * ((n / 2) * capL n β) := by
      gcongr
    have e : capL n β + n * ((n / 2) * capL n β) = (1 + (n : ℝ) ^ 2 / 2) * capL n β := by ring
    exact h1.trans (step.trans (le_of_eq e))
  have hY1 : 1 ≤ Y0 := by
    rw [hY0def]
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)) (one_le_pow₀ hc1)
  have hlY0 : Real.log Y0 ≤ ((n : ℝ) ^ 3 / 2 + 2 * n) * capL n β := by
    rw [hY0def, Real.log_mul (fact_pos n).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 := log_fact hn hβ
    have h0 : (0 : ℝ) ≤ n := by linarith
    have step : Real.log (n.factorial : ℝ) + n * Real.log cB0 ≤
        n * capL n β + n * ((1 + (n : ℝ) ^ 2 / 2) * capL n β) := by gcongr
    exact step.trans (le_of_eq (by ring))
  have hZ1 : 1 ≤ Z := by
    rw [hZdef]
    have : (1 : ℝ) ≤ n * (1 + (capB0 n β : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le this hY1
  have hY0p : 0 < Y0 := by linarith
  have hlZ : Real.log Z ≤ ((n : ℝ) ^ 3 / 2 + 5 * n / 2 + 1) * capL n β := by
    rw [hZdef, Real.log_mul (by positivity) hY0p.ne', Real.log_mul (by positivity) hb0.ne']
    have h1 := log_n_le hn hβ
    have h2 := log_one_add_b0 hn hβ
    linarith
  have hν : nuLow n (capB0 n β) = 1 / (Z ^ (n - 1) * (n * Y0)) := by
    unfold nuLow; rw [← hcB0def, ← hY0def, ← hZdef, max_eq_right hZ1]
  have hZp : 0 < Z := by linarith
  rw [hν, one_div, Real.log_inv, neg_neg, Real.log_mul (pow_pos hZp _).ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hY0p.ne']
  have hnl := log_n_le hn hβ
  have hn1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have step : ((n - 1 : ℕ) : ℝ) * Real.log Z + (Real.log n + Real.log Y0)
      ≤ ((n - 1 : ℕ) : ℝ) * (((n : ℝ) ^ 3 / 2 + 5 * n / 2 + 1) * capL n β) +
          (capL n β + ((n : ℝ) ^ 3 / 2 + 2 * n) * capL n β) := by gcongr
  refine step.trans (le_of_eq ?_)
  rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma log_inv_delta (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    -Real.log (capDelta n β) ≤ ((n : ℝ) ^ 2 - n + 2) * capL n β := by
  have h3 := big_n hn
  have hT : 0 < capTheta n β + 1 := by linarith [capTheta_nonneg n β]
  have hT1 : capTheta n β + 1 ≤ capN n β ^ n := by
    refine le_trans ?_ (capCB_le hn hβ)
    unfold capCB capTheta; have : (0 : ℝ) ≤ n * (1 + β) ^ n := by positivity
    linarith
  have hlT := log_le_capL hT hT1
  have h4 : 4 * (2 * (n : ℝ) + 1) ≤ capN n β ^ 2 := by
    have := capN_ge hn hβ
    nlinarith
  have hl4 := log_le_capL (by positivity) h4
  push_cast at hl4
  unfold capDelta
  rw [one_div, Real.log_inv, neg_neg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hn1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((n - 1 : ℕ) : ℝ) * Real.log (capTheta n β + 1) + Real.log (4 * (2 * n + 1))
      ≤ ((n - 1 : ℕ) : ℝ) * (n * capL n β) + 2 * capL n β := by gcongr
    _ = _ := by rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma log_P (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (2 ^ ((1 : ℝ) / 6) * capTheta n β + 1) ≤ n * capL n β := by
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hT := capTheta_nonneg n β
  have hP : 0 < 2 ^ ((1 : ℝ) / 6) * capTheta n β + 1 := by positivity
  refine (Real.log_le_log hP ?_).trans (log_capCB hn hβ)
  unfold capCB; unfold capTheta at hT ⊢
  nlinarith

lemma log_capHt (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capHt n β) ≤ ((n : ℝ) ^ 4 / 4 + n ^ 3 + 13 * n ^ 2 / 4 + 3 * n / 4 + 2) * capL n β := by
  have hn0 : 0 < n := by omega
  have hδ : min (capDelta n β) 2 = capDelta n β := min_eq_left (capDelta_le_two n β)
  have hT := capTheta_nonneg n β
  have hP : 0 < 2 ^ ((1 : ℝ) / 6) * capTheta n β + 1 := by positivity
  have hXv : 0 < capXv n β := lt_of_lt_of_le one_pos (one_le_capXv n β)
  have hKc := Kc_pos (β := β) hn0
  have hδp := capDelta_pos n β
  have hν : 0 < nuLow n (capB0 n β) := nuLow_pos _ _ hn0
  unfold capHt; rw [hδ]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hP.ne' (by positivity),
    Real.log_mul hδp.ne' (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt hν.le,
    Real.log_mul hXv.ne' hKc.ne']
  have h1 := log_P hn hβ
  have h2 := log_capXv hn hβ
  have h3 := log_Kc hn hβ
  have h4 := log_inv_delta hn hβ
  have h5 := log_inv_nu hn hβ
  linarith

lemma log_capRfr (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capRfr n β) ≤ ((n : ℝ) ^ 4 / 4 + n ^ 3 + 15 * n ^ 2 / 4 + 3 * n / 4 + 2) * capL n β := by
  have hHt := capHt_pos (β := β) (by omega : 0 < n)
  unfold capRfr
  rw [Real.log_mul (by positivity) hHt.ne', Real.log_pow]
  have h1 := log_one_add_b0 hn hβ
  have h2 := log_capHt hn hβ
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * Real.log (1 + (capB0 n β : ℝ)) + Real.log (capHt n β)
      ≤ n * ((n / 2) * capL n β) +
          ((n : ℝ) ^ 4 / 4 + n ^ 3 + 13 * n ^ 2 / 4 + 3 * n / 4 + 2) * capL n β := by gcongr
    _ = _ := by ring

lemma log_capG (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capG n β) ≤ ((n : ℝ) ^ 4 / 4 + n ^ 3 + 15 * n ^ 2 / 4 + 9 * n / 4 + 1) * capL n β := by
  have hHt := capHt_pos (β := β) (by omega : 0 < n)
  have hb1 : (1 : ℝ) ≤ capB0 n β := by exact_mod_cast one_le_capB0' (β := β) (by omega : 0 < n)
  have hA := big_A hβ
  have hR : 0 < capRfr n β := by unfold capRfr; positivity
  unfold capG
  rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) hR.ne', Real.log_pow]
  have h1 := log_A_le hn hβ
  have h2 := log_capRfr hn hβ
  have h3 := log_b0 hn hβ
  have hn1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((n - 1 : ℕ) : ℝ) * Real.log (1 + β) + Real.log (capRfr n β) + Real.log (capB0 n β : ℝ)
      ≤ ((n - 1 : ℕ) : ℝ) * capL n β +
          ((n : ℝ) ^ 4 / 4 + n ^ 3 + 15 * n ^ 2 / 4 + 3 * n / 4 + 2) * capL n β +
          (n / 2) * capL n β := by gcongr
    _ = _ := by rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma log_capEL (hn : 3 ≤ n) (hβ : 1 ≤ β) :
    Real.log (capEL n β) ≤ ((n : ℝ) ^ 6 + 5 * n ^ 5 + 27 * n ^ 4 + 40 * n ^ 3 + 29 * n ^ 2 + 12 * n - 4) / 4 *
      capL n β := by
  have hn0 : 0 < n := by omega
  have hG := capG_pos (β := β) hn0
  have hX1 : 0 < capX1 n β := lt_of_lt_of_le one_pos (one_le_capX1 n β)
  have h3 := big_n hn
  have hnp : (0 : ℝ) < n := by linarith
  have e1 : Real.log (3 * capX1 n β ^ 2) = Real.log 3 + 2 * Real.log (capX1 n β) := by
    rw [Real.log_mul (by norm_num) (pow_pos hX1 2).ne', Real.log_pow]; push_cast; ring
  have e2 : Real.log (3 * n * capG n β * capX1 n β ^ 2) =
      Real.log 3 + Real.log n + Real.log (capG n β) + 2 * Real.log (capX1 n β) := by
    rw [Real.log_mul (by positivity) (pow_pos hX1 2).ne', Real.log_mul (by positivity) hG.ne',
      Real.log_mul (by norm_num) hnp.ne', Real.log_pow]; push_cast; ring
  have e : Real.log (capEL n β) = Real.log 3 + 2 * Real.log (capX1 n β) +
      (((n * (n + 1) - 1 : ℕ)) : ℝ) * (Real.log 3 + Real.log n + Real.log (capG n β) +
        2 * Real.log (capX1 n β)) + Real.log (capG n β) := by
    unfold capEL capRbar
    rw [Real.log_mul (by positivity) hG.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, e1, e2]
  have hd : (((n * (n + 1) - 1 : ℕ)) : ℝ) = (n : ℝ) ^ 2 + n - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [e, hd]
  have hl3 := log_three_le hn hβ
  have hln := log_n_le hn hβ
  have hlX := log_capX1 hn hβ
  have hlG := log_capG hn hβ
  have hd0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n - 1 := by nlinarith
  have step : Real.log 3 + 2 * Real.log (capX1 n β) + ((n : ℝ) ^ 2 + n - 1) *
        (Real.log 3 + Real.log n + Real.log (capG n β) + 2 * Real.log (capX1 n β)) +
        Real.log (capG n β)
      ≤ capL n β + 2 * (((n : ℝ) ^ 2 + n) * capL n β) + ((n : ℝ) ^ 2 + n - 1) *
        (capL n β + capL n β + ((n : ℝ) ^ 4 / 4 + n ^ 3 + 15 * n ^ 2 / 4 + 9 * n / 4 + 1) * capL n β +
          2 * (((n : ℝ) ^ 2 + n) * capL n β)) +
        ((n : ℝ) ^ 4 / 4 + n ^ 3 + 15 * n ^ 2 / 4 + 9 * n / 4 + 1) * capL n β := by gcongr
  exact step.trans (le_of_eq (by ring))

/-- **The closed form for `n ≥ 3`** (Lemma 9′). -/
theorem capEL_le_big (hn : 3 ≤ n) (hβ : 1 ≤ β) : capEL n β ≤ capN n β ^ capExp n := by
  have hE := capEL_pos (β := β) (by omega : 0 < n)
  have hN := capN_pos hn hβ
  rw [← Real.log_le_log_iff hE (pow_pos hN _), Real.log_pow]
  refine (log_capEL hn hβ).trans (mul_le_mul_of_nonneg_right ?_ (capL_pos hn hβ).le)
  have hc := capExp_ge n
  have h3 := big_n hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hn2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3 : (27 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have := mul_le_mul hn2 h3 (by norm_num) (by positivity)
    linarith [show (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 by ring]
  have h1 : 27 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := by
    have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    linarith [show (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 6 by ring]
  have h2 : 9 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
    have := mul_le_mul_of_nonneg_right hn2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 3 = (n : ℝ) ^ 5 by ring]
  have h4 : 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
  have h5 : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 hn0
    linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have h6 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
  linarith

end Big

end QuiverMutation
