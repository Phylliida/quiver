import QuiverMutation.UserImpl.Cap.CapClosed3

/-!
# The closed form for `n = 2` (CAP-LEAN-BLUEPRINT M10, `n = 2`)

For `n = 2` the margin is small at `β = 1` (about 20 nats out of 319), so the constants are bounded factor by
factor, each bound exact at `A = 1 + β = 2` except for `β₀ = ⌊√(2 + 2A²)⌋ ≤ 1.59 A` and `2^{1/6} ≤ 1.1225`:
`capEL 2 β = 3·6⁵·capX1¹²·(capG²)³ ≤ C·A¹⁷⁴` with an explicit rational `C ≤ 2²⁸⁶`, and
`C·A¹⁷⁴ ≤ (2A)²³⁰ = (n(1+β))^⌈c(2)⌉` since `A ≥ 2`.
-/

namespace QuiverMutation

open Real

lemma two_rpow_sixth_le : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 11225 / 10000 := by
  have h : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra hc; push_neg at hc
  have : (11225 / 10000 : ℝ) ^ 6 < ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 :=
    pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h] at this; norm_num at this

lemma capExp_two : capExp 2 = 230 := by unfold capExp; norm_num

section Two

variable {β : ℕ}

/-- `capHt² = P²·Xv·Kc·(1/δ)²·(1/ν)`. -/
lemma capHt_sq (n β : ℕ) (hn : 0 < n) :
    capHt n β ^ 2 = (2 ^ ((1 : ℝ) / 6) * capTheta n β + 1) ^ 2 * capXv n β * Kc n β *
      (1 / capDelta n β) ^ 2 * (1 / nuLow n (capB0 n β)) := by
  have hδ : min (capDelta n β) 2 = capDelta n β := min_eq_left (capDelta_le_two n β)
  have hXv : 0 < capXv n β := lt_of_lt_of_le one_pos (one_le_capXv n β)
  have hKc := Kc_pos (β := β) hn
  have hν : 0 < nuLow n (capB0 n β) := nuLow_pos _ _ hn
  have hd := capDelta_pos n β
  unfold capHt; rw [hδ, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hXv hKc).le, Real.sq_sqrt hν.le]
  field_simp

lemma two_A (hβ : 1 ≤ β) : (2 : ℝ) ≤ 1 + β := big_A hβ

lemma b0_two_le (hβ : 1 ≤ β) : (capB0 2 β : ℝ) ≤ 159 / 100 * (1 + β) := by
  have h := capB0_sq_le 2 β
  have hA := two_A hβ
  have hb : (0 : ℝ) ≤ capB0 2 β := Nat.cast_nonneg _
  push_cast at h
  nlinarith

lemma one_add_b0_two_le (hβ : 1 ≤ β) : 1 + (capB0 2 β : ℝ) ≤ 209 / 100 * (1 + β) := by
  have := b0_two_le hβ; have := two_A hβ; linarith

lemma capX1_two_le (hβ : 1 ≤ β) : capX1 2 β ≤ 289 / 8 * (1 + β) ^ 4 := by
  have hA := two_A hβ
  unfold capX1 capCB
  norm_num [Nat.factorial]
  have h1 : 4 * (1 + (β : ℝ)) ^ 2 + 1 ≤ 17 / 4 * (1 + (β : ℝ)) ^ 2 := by nlinarith
  have h0 : (0 : ℝ) ≤ 4 * (1 + (β : ℝ)) ^ 2 + 1 := by positivity
  calc 2 * (4 * (1 + (β : ℝ)) ^ 2 + 1) ^ 2 ≤ 2 * (17 / 4 * (1 + (β : ℝ)) ^ 2) ^ 2 := by gcongr
    _ = 289 / 8 * (1 + (β : ℝ)) ^ 4 := by ring

lemma Kc_two_le (hβ : 1 ≤ β) : Kc 2 β ≤ 16 * (1 + β) * (13 / 4 * (1 + β) ^ 2) ^ 4 := by
  have hA := two_A hβ
  have hc1 := one_le_cBound' 2 β
  have hm : (1 : ℝ) ≤ 2 * ((Nat.factorial 2 : ℝ) * cBound 2 β ^ 2) := by
    norm_num [Nat.factorial]; nlinarith
  have hK : Kc 2 β = 16 * (1 + β) * cBound 2 β ^ 4 := by
    unfold Kc; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, max_eq_right (by exact_mod_cast hm)]
    norm_num [Nat.factorial]; ring
  have hcB : cBound 2 β ≤ 13 / 4 * (1 + β) ^ 2 := by
    unfold cBound; norm_num; nlinarith
  rw [hK]
  have h0 : (0 : ℝ) ≤ cBound 2 β := by linarith
  gcongr

lemma inv_nu_two_le (hβ : 1 ≤ β) :
    1 / nuLow 2 (capB0 2 β) ≤
      16 * (209 / 100 * (1 + β)) * ((3 * (209 / 100) ^ 2 + 1 / 4) * (1 + β) ^ 2) ^ 4 := by
  have hA := two_A hβ
  have hb := one_add_b0_two_le hβ
  set b := (capB0 2 β : ℝ) with hbdef
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc1 := one_le_cBound' 2 (capB0 2 β)
  set cB0 := cBound 2 (capB0 2 β) with hcB0def
  have hcB0 : cB0 = 3 * (1 + b) ^ 2 + 1 := by rw [hcB0def, cBound]; norm_num; ring
  have hm : (1 : ℝ) ≤ 2 * (1 + b) * ((Nat.factorial 2 : ℝ) * cB0 ^ 2) := by
    norm_num [Nat.factorial]; nlinarith
  have hν : 1 / nuLow 2 (capB0 2 β) = 16 * (1 + b) * cB0 ^ 4 := by
    unfold nuLow
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, ← hbdef, ← hcB0def, max_eq_right hm]
    norm_num [Nat.factorial]; ring
  rw [hν]
  have hcB0le : cB0 ≤ (3 * (209 / 100) ^ 2 + 1 / 4) * (1 + β) ^ 2 := by
    rw [hcB0]
    have h1 : (1 + b) ^ 2 ≤ (209 / 100 * (1 + (β : ℝ))) ^ 2 := by gcongr
    nlinarith
  have h0 : (0 : ℝ) ≤ cB0 := by linarith
  have h0' : (0 : ℝ) ≤ 1 + b := by linarith
  gcongr

lemma inv_delta_two_le (hβ : 1 ≤ β) : 1 / capDelta 2 β ≤ 45 * (1 + β) ^ 2 := by
  have hA := two_A hβ
  unfold capDelta capTheta
  rw [one_div_one_div]
  norm_num
  nlinarith

lemma P_two_le (hβ : 1 ≤ β) :
    2 ^ ((1 : ℝ) / 6) * capTheta 2 β + 1 ≤ (2 * (11225 / 10000) + 1 / 4) * (1 + β) ^ 2 := by
  have hA := two_A hβ
  have h6 := two_rpow_sixth_le
  unfold capTheta
  norm_num
  have h2 : (0 : ℝ) ≤ (1 + (β : ℝ)) ^ 2 := by positivity
  nlinarith

/-- The explicit constant of `capG(2,β)² ≤ K·A⁴²`. -/
def K2 : ℚ :=
  (209 / 100) ^ 4 * (159 / 100) ^ 2 * ((2 * (11225 / 10000) + 1 / 4) ^ 2 * (289 / 8) ^ 2 *
    (16 * (13 / 4) ^ 4) * 45 ^ 2 * (16 * (209 / 100) * (3 * (209 / 100) ^ 2 + 1 / 4) ^ 4))

lemma capG_two_sq_le (hβ : 1 ≤ β) : capG 2 β ^ 2 ≤ (K2 : ℝ) * (1 + β) ^ 42 := by
  have hA := two_A hβ
  have hHt2 : capHt 2 β ^ 2 ≤ (2 * (11225 / 10000) + 1 / 4) ^ 2 * (289 / 8) ^ 2 *
      (16 * (13 / 4) ^ 4) * 45 ^ 2 * (16 * (209 / 100) * (3 * (209 / 100) ^ 2 + 1 / 4) ^ 4) *
      (1 + (β : ℝ)) ^ 34 := by
    rw [capHt_sq 2 β (by norm_num)]
    have hP0 : 0 ≤ 2 ^ ((1 : ℝ) / 6) * capTheta 2 β + 1 := by
      have := capTheta_nonneg 2 β; positivity
    have hXv0 : 0 ≤ capXv 2 β := le_trans zero_le_one (one_le_capXv 2 β)
    have hK0 : 0 ≤ Kc 2 β := (Kc_pos (by norm_num)).le
    have hd0 : 0 ≤ 1 / capDelta 2 β := by have := capDelta_pos 2 β; positivity
    have hν0 : 0 ≤ 1 / nuLow 2 (capB0 2 β) := by have := nuLow_pos 2 (capB0 2 β) (by norm_num); positivity
    have hXv : capXv 2 β ≤ (289 / 8 * (1 + (β : ℝ)) ^ 4) ^ 2 := by
      unfold capXv
      have := capX1_two_le hβ
      have h0 : 0 ≤ capX1 2 β := le_trans zero_le_one (one_le_capX1 2 β)
      gcongr
    calc (2 ^ ((1 : ℝ) / 6) * capTheta 2 β + 1) ^ 2 * capXv 2 β * Kc 2 β * (1 / capDelta 2 β) ^ 2 *
          (1 / nuLow 2 (capB0 2 β))
        ≤ ((2 * (11225 / 10000) + 1 / 4) * (1 + (β : ℝ)) ^ 2) ^ 2 * (289 / 8 * (1 + (β : ℝ)) ^ 4) ^ 2 *
          (16 * (1 + β) * (13 / 4 * (1 + β) ^ 2) ^ 4) * (45 * (1 + (β : ℝ)) ^ 2) ^ 2 *
          (16 * (209 / 100 * (1 + β)) * ((3 * (209 / 100) ^ 2 + 1 / 4) * (1 + β) ^ 2) ^ 4) := by
          gcongr
          · exact P_two_le hβ
          · exact Kc_two_le hβ
          · exact inv_delta_two_le hβ
          · exact inv_nu_two_le hβ
      _ = _ := by ring
  have hb := b0_two_le hβ
  have hb1 := one_add_b0_two_le hβ
  have hb0 : (0 : ℝ) ≤ capB0 2 β := Nat.cast_nonneg _
  have hG : capG 2 β ^ 2 = (1 + (β : ℝ)) ^ 2 * (1 + (capB0 2 β : ℝ)) ^ 4 * (capB0 2 β : ℝ) ^ 2 *
      capHt 2 β ^ 2 := by
    unfold capG capRfr; norm_num; ring
  rw [hG]
  have hH0 : 0 ≤ capHt 2 β ^ 2 := sq_nonneg _
  calc (1 + (β : ℝ)) ^ 2 * (1 + (capB0 2 β : ℝ)) ^ 4 * (capB0 2 β : ℝ) ^ 2 * capHt 2 β ^ 2
      ≤ (1 + (β : ℝ)) ^ 2 * (209 / 100 * (1 + (β : ℝ))) ^ 4 * (159 / 100 * (1 + (β : ℝ))) ^ 2 *
        ((2 * (11225 / 10000) + 1 / 4) ^ 2 * (289 / 8) ^ 2 * (16 * (13 / 4) ^ 4) * 45 ^ 2 *
          (16 * (209 / 100) * (3 * (209 / 100) ^ 2 + 1 / 4) ^ 4) * (1 + (β : ℝ)) ^ 34) := by
        have : (0 : ℝ) ≤ 1 + (capB0 2 β : ℝ) := by linarith
        gcongr
    _ = (K2 : ℝ) * (1 + β) ^ 42 := by unfold K2; push_cast; ring

/-- The explicit constant of `capEL(2,β) ≤ C·A¹⁷⁴`. -/
def C2 : ℚ := 3 * 6 ^ 5 * (289 / 8) ^ 12 * K2 ^ 3

lemma C2_le : C2 ≤ 2 ^ 286 := by
  unfold C2 K2; rw [show (2 : ℚ) ^ 286 = (2 ^ 143) ^ 2 by rw [← pow_mul]]; norm_num

/-- **The closed form for `n = 2`.** -/
theorem capEL_le_two (hβ : 1 ≤ β) : capEL 2 β ≤ capN 2 β ^ capExp 2 := by
  have hEL : capEL 2 β = 3 * 6 ^ 5 * capX1 2 β ^ 12 * (capG 2 β ^ 2) ^ 3 := by
    unfold capEL capRbar; norm_num; ring
  have hX := capX1_two_le hβ
  have hX0 : 0 ≤ capX1 2 β := le_trans zero_le_one (one_le_capX1 2 β)
  have hG := capG_two_sq_le hβ
  have hG0 : 0 ≤ capG 2 β ^ 2 := sq_nonneg _
  have hA := two_A hβ
  have hC : (C2 : ℝ) ≤ 2 ^ 286 := by exact_mod_cast C2_le
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 + β := ⟨_, rfl⟩
  rw [← hAdef] at hX hG hA
  have hK0 : (0 : ℝ) ≤ K2 := by unfold K2; norm_num
  have h1 : capEL 2 β ≤ (C2 : ℝ) * A ^ 174 := by
    rw [hEL]
    calc 3 * 6 ^ 5 * capX1 2 β ^ 12 * (capG 2 β ^ 2) ^ 3
        ≤ 3 * 6 ^ 5 * (289 / 8 * A ^ 4) ^ 12 * ((K2 : ℝ) * A ^ 42) ^ 3 := by gcongr
      _ = (C2 : ℝ) * A ^ 174 := by unfold C2; push_cast; ring
  have hA56 : (2 : ℝ) ^ 56 ≤ A ^ 56 := pow_le_pow_left₀ (by norm_num) hA 56
  have hA0 : (0 : ℝ) ≤ A ^ 174 := pow_nonneg (by linarith) _
  rw [capExp_two, capN, ← hAdef]
  calc capEL 2 β ≤ (C2 : ℝ) * A ^ 174 := h1
    _ ≤ 2 ^ 286 * A ^ 174 := mul_le_mul_of_nonneg_right hC hA0
    _ = 2 ^ 230 * 2 ^ 56 * A ^ 174 := by rw [← pow_add]
    _ ≤ 2 ^ 230 * A ^ 56 * A ^ 174 := by gcongr
    _ = ((2 : ℕ) * A) ^ 230 := by push_cast; ring

end Two

end QuiverMutation
