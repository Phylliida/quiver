import QuiverMutation.IceComp.Tree

/-!
# Lemma 4.2 (pairing), vector form

`ICEC-PROOF.md` §4: for `ζ, ζ'` satisfying the invariant of Lemma 4.1 with leading types `≠ i` and a good
letter `N`, `sign ω(ζ, T_i(N) ζ') = −sign Φ_i(ζ) · sign Φ_i(ζ') · sign μ(N)`.
Integer form: `16·Σ_b N_b E_i(ζ)_b E_i(ζ')_b = K²φφ'μ(N) − K(φψ'+ψφ')ν(N) + ψψ'ΣN` (`K = 4L+2`), and the
residual `ω(ζ,ζ')` is bounded by `((L+1)H² + V)‖ζ‖₁‖ζ'‖₁`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L V : ℤ} {o : Fin m → Fin m → ℤ}

lemma ut_ut (a : Fin 8) : ut a * ut a = 1 := by fin_cases a <;> decide

lemma abs_omega_le {κ : Type*} [Fintype κ] (P : Matrix κ κ ℤ) {c : ℤ} (hc : ∀ p q, |P p q| ≤ c)
    (y z : κ → ℤ) : |omega P y z| ≤ c * (∑ p, |y p|) * (∑ q, |z q|) := by
  have hrow : ∀ p, |(P *ᵥ z) p| ≤ c * ∑ q, |z q| := by
    intro p
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc p q) (abs_nonneg _)
  unfold omega
  rw [dotProduct]
  calc |∑ p, y p * (P *ᵥ z) p| ≤ ∑ p, |y p| * |(P *ᵥ z) p| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_); simp [abs_mul]
    _ ≤ ∑ p, |y p| * (c * ∑ q, |z q|) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hrow p) (abs_nonneg _)
    _ = c * (∑ p, |y p|) * (∑ q, |z q|) := by rw [← Finset.sum_mul]; ring

lemma abs_Mv_le (hA : PairHyp A L) (hB : Big A L V) (i j : Fin m) (hij : i ≠ j) (a b : Fin 8) :
    |Mv L (A i j) a b| ≤ (L + 1) * HH * HH + V := by
  have h4 := four_mul_Mv L (A i j) (hA.mod4 i j hij) a b
  have hL := hB.big
  have hV := hB.bound i j
  have hV0 : 0 ≤ V := le_trans (abs_nonneg _) hV
  have hha : hh a ≤ HH := le_trans (le_abs_self _) (abs_hh_le a)
  have hhb : hh b ≤ HH := le_trans (le_abs_self _) (abs_hh_le b)
  have hpa := hh_pos a
  have hpb := hh_pos b
  have hab : hh a * hh b ≤ HH * HH := mul_le_mul hha hhb (by linarith) (by unfold HH; norm_num)
  have hK : 0 ≤ 4 * L + 2 := by nlinarith
  have hM : |M4 L (A i j) a b| ≤ (4 * L + 2) * (HH * HH) + V := by
    unfold M4
    have hu : |A i j * uu a * uu b| ≤ V := by rw [abs_mul, abs_mul, abs_uu, abs_uu]; simpa using hV
    have hp0 : 0 ≤ (4 * L + 2) * hh a * hh b := by
      have : 0 ≤ hh a * hh b := by nlinarith
      rw [mul_assoc]; exact mul_nonneg hK this
    have hp : (4 * L + 2) * hh a * hh b ≤ (4 * L + 2) * (HH * HH) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hab hK
    calc |(4 * L + 2) * hh a * hh b - A i j * uu a * uu b|
        ≤ |(4 * L + 2) * hh a * hh b| + |A i j * uu a * uu b| := abs_sub _ _
      _ ≤ (4 * L + 2) * (HH * HH) + V := by rw [abs_of_nonneg hp0]; linarith
  rw [← h4, abs_mul] at hM
  unfold HH at *
  norm_num at hM
  linarith

lemma abs_P0_le (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) (p q : Fin m × Fin 8) :
    |P0 A L o p q| ≤ (L + 1) * HH * HH + V := by
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  have hL := hB.big
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound i i)
  rw [P0_apply]
  split_ifs with hij
  · simp only [abs_zero]
    have : (0 : ℤ) ≤ (L + 1) * HH * HH := by unfold HH; nlinarith
    linarith
  · rw [abs_mul, abs_mul, abs_mul, abs_eps, abs_eps]
    rcases (ho i j hij).2 with e | e <;> simp [e, abs_Mv_le hA hB i j hij a b]

/-- `ω(ζ, T_i(N) ζ') = ω(ζ,ζ') − Σ_b N_b E_i(ζ)_b E_i(ζ')_b`. -/
lemma omega_tv_right (hA : PairHyp A L) (ho : IsOrient o) (i : Fin m) (N : Fin 8 → ℤ) (ζ ζ' : Vec m) :
    omega (P0 A L o) ζ (tv A L o i N ζ') =
      omega (P0 A L o) ζ ζ' - ∑ b, N b * ev A L o i ζ b * ev A L o i ζ' b := by
  have hP : ∀ a b, P0 A L o b a = -P0 A L o a b := P0_skew hA ho
  have key : omega (P0 A L o) (onBlock i fun b => N b * ev A L o i ζ' b) ζ =
      ∑ b, N b * ev A L o i ζ b * ev A L o i ζ' b := by
    rw [omega_onBlock_left]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [tv_eq_add, omega_add_right, omega_swap hP (onBlock i fun b => N b * ev A L o i ζ' b) ζ, key]; ring

/-- The exact expansion of `16 Σ N_b E E'`. -/
lemma sixteen_sum (hA : PairHyp A L) (i : Fin m) (N : Fin 8 → ℤ) (ζ ζ' : Vec m) :
    16 * ∑ b, N b * ev A L o i ζ b * ev A L o i ζ' b =
      (4 * L + 2) ^ 2 * Phi o i ζ * Phi o i ζ' * mu N
      - (4 * L + 2) * (Phi o i ζ * Psi4 A o i ζ' + Psi4 A o i ζ * Phi o i ζ') * nu N
      + Psi4 A o i ζ * Psi4 A o i ζ' * ∑ b, N b := by
  set φ := Phi o i ζ; set φ' := Phi o i ζ'; set ψ := Psi4 A o i ζ; set ψ' := Psi4 A o i ζ'
  have hpt : ∀ b, 16 * (N b * ev A L o i ζ b * ev A L o i ζ' b) =
      (4 * L + 2) ^ 2 * φ * φ' * (N b * (hh b * hh b))
      - (4 * L + 2) * (φ * ψ' + ψ * φ') * (N b * (hh b * uu b)) + ψ * ψ' * N b := by
    intro b
    have e1 := four_ev o hA i ζ b
    have e2 := four_ev o hA i ζ' b
    have w1 := wv_wv b
    have w2 := wv_ut b
    have w3 := ut_ut b
    have : 16 * (N b * ev A L o i ζ b * ev A L o i ζ' b) =
        N b * (4 * ev A L o i ζ b) * (4 * ev A L o i ζ' b) := by ring
    rw [this, e1, e2]
    linear_combination (N b * (4 * L + 2) ^ 2 * φ * φ') * w1
      - (N b * (4 * L + 2) * (φ * ψ' + ψ * φ')) * w2 + (N b * ψ * ψ') * w3
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => hpt b, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

lemma sign_sub_of_abs_lt {D T : ℤ} (h : |D| < |T|) : Int.sign (D - T) = -Int.sign T := by
  rcases lt_trichotomy T 0 with hT | hT | hT
  · rw [abs_of_neg hT] at h
    have : 0 < D - T := by have := neg_abs_le D; linarith
    rw [Int.sign_eq_one_of_pos this, Int.sign_eq_neg_one_of_neg hT]; rfl
  · subst hT; simp at h; exact absurd h (not_lt.2 (abs_nonneg D))
  · rw [abs_of_pos hT] at h
    have : D - T < 0 := by have := le_abs_self D; linarith
    rw [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_one_of_pos hT]

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.2** (sign form): `sign ω(ζ, T_i(N)ζ') = −sign Φ_i(ζ) · sign Φ_i(ζ') · sign μ(N)`. -/
theorem pair_sign (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) {ζ ζ' : Vec m} {τ τ' : Fin m}
    {κ κ' : ℤ} (hI : Inv A L o ζ τ κ) (hI' : Inv A L o ζ' τ' κ') {i : Fin m} (hi : i ≠ τ) (hi' : i ≠ τ')
    {N : Fin 8 → ℤ} (hN : Good N) :
    Int.sign (omega (P0 A L o) ζ (tv A L o i N ζ')) =
      -(Int.sign (Phi o i ζ) * Int.sign (Phi o i ζ') * Int.sign (mu N)) := by
  obtain ⟨hκ, hn, hall⟩ := hI
  obtain ⟨hκ', hn', hall'⟩ := hI'
  obtain ⟨hφ, hψ⟩ := hall i hi
  obtain ⟨hφ', hψ'⟩ := hall' i hi'
  have hL := hB.big
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound i i)
  have hμ := hN.one_le
  have hn1 := hN.2
  set φ := Phi o i ζ; set φ' := Phi o i ζ'; set ψ := Psi4 A o i ζ; set ψ' := Psi4 A o i ζ'
  set μ := mu N
  set K := 4 * L + 2
  set X := ∑ b, N b * ev A L o i ζ b * ev A L o i ζ' b
  set W := omega (P0 A L o) ζ ζ'
  have e16 := sixteen_sum (o := o) hA i N ζ ζ'
  have eω := omega_tv_right hA ho i N ζ ζ'
  set T := K ^ 2 * (φ * φ' * μ)
  -- bounds
  have hνb : |nu N| ≤ HH * (8 * |μ|) :=
    (abs_nu_le N).trans (mul_le_mul_of_nonneg_left hn1 (by unfold HH; norm_num))
  have hSum : |∑ b, N b| ≤ 8 * |μ| := (Finset.abs_sum_le_sum_abs _ _).trans hn1
  have hW : |W| ≤ ((L + 1) * HH * HH + V) * norm1 ζ * norm1 ζ' := by
    have := abs_omega_le (P0 A L o) (abs_P0_le hA ho hB) ζ ζ'; simpa [norm1] using this
  have hφ0 : 0 < |φ| := by omega
  have hφ0' : 0 < |φ'| := by omega
  set Q := |φ| * |φ'|
  have hQ : 1 ≤ Q := by nlinarith
  have hnz : norm1 ζ ≤ CC * (2 * |φ|) := le_trans hn (mul_le_mul_of_nonneg_left hφ (by unfold CC; norm_num))
  have hnz' : norm1 ζ' ≤ CC * (2 * |φ'|) :=
    le_trans hn' (mul_le_mul_of_nonneg_left hφ' (by unfold CC; norm_num))
  have hpm : 0 ≤ (L + 1) * HH * HH + V := by unfold HH; nlinarith
  have hW2 : |W| ≤ ((L + 1) * HH * HH + V) * (4 * CC * CC) * Q := by
    have h0 : 0 ≤ norm1 ζ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h0' : 0 ≤ norm1 ζ' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |W| ≤ ((L + 1) * HH * HH + V) * norm1 ζ * norm1 ζ' := hW
      _ ≤ ((L + 1) * HH * HH + V) * (CC * (2 * |φ|)) * (CC * (2 * |φ'|)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hnz hpm) hnz' h0'
          exact mul_nonneg hpm (by unfold CC; positivity)
      _ = ((L + 1) * HH * HH + V) * (4 * CC * CC) * Q := by ring
  -- error terms of `16 X`
  have hK : 0 < K := by omega
  have hab1 : 50 * HH * (|φ| * |ψ'|) ≤ (2 * L + 1) * Q := by
    have := mul_le_mul_of_nonneg_left hψ' (abs_nonneg φ); nlinarith
  have hab2 : 50 * HH * (|ψ| * |φ'|) ≤ (2 * L + 1) * Q := by
    have := mul_le_mul_of_nonneg_right hψ (abs_nonneg φ'); nlinarith
  have hE1 : 50 * |K * (φ * ψ' + ψ * φ') * nu N| ≤ 8 * K ^ 2 * Q * |μ| := by
    rw [abs_mul, abs_mul, abs_of_pos hK]
    have hs : |φ * ψ' + ψ * φ'| ≤ |φ| * |ψ'| + |ψ| * |φ'| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have hs2 : 50 * HH * |φ * ψ' + ψ * φ'| ≤ 2 * (2 * L + 1) * Q := by
      have := mul_le_mul_of_nonneg_left hs (by unfold HH; norm_num : (0:ℤ) ≤ 50 * HH)
      linarith
    have hKe : K = 2 * (2 * L + 1) := by ring
    have h1 : 0 ≤ |φ * ψ' + ψ * φ'| := abs_nonneg _
    have h2 : 0 ≤ |nu N| := abs_nonneg _
    have h3 : 50 * HH * (|φ * ψ' + ψ * φ'| * |nu N|) ≤ 2 * (2 * L + 1) * Q * (HH * (8 * |μ|)) := by
      have hK2 : 0 ≤ 2 * (2 * L + 1) * Q := mul_nonneg (by omega) (by omega)
      have := mul_le_mul hs2 hνb h2 hK2
      linarith
    have hH : (0 : ℤ) < HH := by unfold HH; norm_num
    -- divide by `HH`
    have h4 : 50 * (|φ * ψ' + ψ * φ'| * |nu N|) ≤ 2 * (2 * L + 1) * Q * (8 * |μ|) := by
      have : HH * (50 * (|φ * ψ' + ψ * φ'| * |nu N|)) ≤ HH * (2 * (2 * L + 1) * Q * (8 * |μ|)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hH
    rw [hKe]
    have hK0 : 0 ≤ 2 * (2 * L + 1) := by omega
    nlinarith [mul_le_mul_of_nonneg_left h4 hK0]
  have hE2 : 50 * |ψ * ψ' * ∑ b, N b| ≤ K ^ 2 * Q * |μ| := by
    rw [abs_mul, abs_mul]
    have hψa : 50 * HH * |ψ| ≤ (2 * L + 1) * |φ| := hψ
    have hψb : 50 * HH * |ψ'| ≤ (2 * L + 1) * |φ'| := hψ'
    have hp : (50 * HH * |ψ|) * (50 * HH * |ψ'|) ≤ ((2 * L + 1) * |φ|) * ((2 * L + 1) * |φ'|) :=
      mul_le_mul hψa hψb (by unfold HH; positivity) (by nlinarith)
    have hH : (2500 : ℤ) * HH * HH ≥ 400 := by unfold HH; norm_num
    have hpp : 400 * (|ψ| * |ψ'|) ≤ (2 * L + 1) ^ 2 * Q := by
      have h0 : 0 ≤ |ψ| * |ψ'| := by positivity
      nlinarith
    have : (400 * (|ψ| * |ψ'|)) * |∑ b, N b| ≤ ((2 * L + 1) ^ 2 * Q) * (8 * |μ|) :=
      mul_le_mul hpp hSum (abs_nonneg _) (mul_nonneg (sq_nonneg _) (by omega))
    have hKe : K ^ 2 = 4 * (2 * L + 1) ^ 2 := by ring
    have hnn : 0 ≤ (2 * L + 1) ^ 2 * Q * |μ| :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by omega)) (abs_nonneg _)
    rw [hKe]; linarith
  -- assemble
  have hTabs : |T| = K ^ 2 * Q * |μ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hK]; ring
  have hD : |16 * W - 16 * X + T| < |T| := by
    rw [hTabs]
    have hX : 16 * X - T = -(K * (φ * ψ' + ψ * φ') * nu N) + ψ * ψ' * ∑ b, N b := by
      rw [e16]; ring
    have hXb : 50 * |16 * X - T| ≤ 9 * K ^ 2 * Q * |μ| := by
      rw [hX]
      have := abs_add_le (-(K * (φ * ψ' + ψ * φ') * nu N)) (ψ * ψ' * ∑ b, N b)
      rw [abs_neg] at this
      linarith
    have hWb : 50 * |16 * W| < 41 * K ^ 2 * Q * |μ| := by
      rw [abs_mul]
      have hc : (50 : ℤ) * 16 * (((L + 1) * HH * HH + V) * (4 * CC * CC)) < 41 * K ^ 2 := by
        unfold HH CC; nlinarith
      have hQμ : Q ≤ Q * |μ| := le_mul_of_one_le_right (by omega) hμ
      calc 50 * (|(16 : ℤ)| * |W|) ≤ 50 * 16 * (((L + 1) * HH * HH + V) * (4 * CC * CC) * Q) := by
            norm_num; linarith
        _ = 50 * 16 * (((L + 1) * HH * HH + V) * (4 * CC * CC)) * Q := by ring
        _ < 41 * K ^ 2 * Q := by nlinarith
        _ ≤ 41 * K ^ 2 * (Q * |μ|) := by nlinarith
        _ = 41 * K ^ 2 * Q * |μ| := by ring
    have : |16 * W - 16 * X + T| ≤ |16 * W| + |16 * X - T| := by
      have := abs_sub (16 * W) (16 * X - T); ring_nf at this ⊢; linarith
    nlinarith [abs_nonneg (16 * W - 16 * X + T)]
  have hsign := sign_sub_of_abs_lt hD
  have h16 : 16 * omega (P0 A L o) ζ (tv A L o i N ζ') = (16 * W - 16 * X + T) - T := by
    rw [eω]; ring
  have hs16 : Int.sign (16 * omega (P0 A L o) ζ (tv A L o i N ζ')) =
      Int.sign (omega (P0 A L o) ζ (tv A L o i N ζ')) := by
    rw [Int.sign_mul, show Int.sign (16:ℤ) = 1 by decide, one_mul]
  rw [← hs16, h16, hsign]
  have hK2 : Int.sign (K ^ 2) = 1 := Int.sign_eq_one_of_pos (pow_pos hK 2)
  simp only [T, Int.sign_mul]
  rw [hK2]; ring

end IceComp
