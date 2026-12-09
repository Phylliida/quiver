import QuiverMutation.LowB.Adjacent

/-!
# The program's beacon on `U_k`; the Kronecker lower bound

The adjacent-descent program (`docs/adjacent-descent/PROVER-PROMPT-STEPBOUND.md` §1, "The beacon") uses
`ψ = sλ₊ + λ₋/s`, where `λ₊`, `λ₋` are left eigenvectors (covectors) of the Coxeter matrix `c = −U⁻¹Uᵀ` for `ρ`,
`ρ⁻¹`, each normalized so that its first nonzero entry is `1`, with the relative sign fixed by the sign rule
`χ(x, x) > 0` for `x = U^{−T}(λ₊ + λ₋)ᵀ` (so `λ₋(e₀) = ±1`), and `s² = 2^{1/(n+1)}`. For `U_k` the Coxeter matrix
is `reflProd (triS k) simple` and `ρ = 3 + 2√2` (`LowerBound.lean`).

* `beacon_conditions`: for `1 < s` the beacon satisfies `PsiOKp`, and for `s² < ρ` also `(k + 4)ψ(δ) > 2ψ(e₁)`;
  in fact `2ψ(e₁) − (k + 2)ψ(δ) = 2(s − s⁻¹)` and `ψ(δ) = (√2 − 1)s + (√2 + 1)s⁻¹`.
* `uk_beacon_exact`: **`U_k` (`k` even, `k ≥ 2`) needs exactly `k/2 + 1` moves under any move rule**: every run of
  the program (any choice of admissible moves) halts after exactly `k/2 + 1` moves, in an obtuse state (YES).
* `kronecker_lower_bound`: the same with `M = max |entry| = k + 2`: a rank-3 input with entries of size `M` that
  needs exactly `M/2` single moves (DESCENT.md, "Kronecker lower bound").
-/

namespace QuiverMutation.LowB

open Matrix QuiverMutation

/-- The beacon conditions for `U_k`. -/
theorem beacon_conditions {k : ℕ} (hk : 1 ≤ k) {lp lm x0 : Fin 3 → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK k)) x0 z)
    (hpos : 0 < chiR (companion (triK k)) x0 x0)
    (hn1 : lp 0 = 1) (hn2 : |lm 0| = 1) {s : ℝ} (hs : 1 < s) :
    PsiOKp k (s • lp + s⁻¹ • lm) ∧
      (s ^ 2 < 3 + 2 * √2 → 2 * (s • lp + s⁻¹ • lm) 1 <
        ((k : ℝ) + 4) * ((s • lp + s⁻¹ • lm) 1 + (s • lp + s⁻¹ • lm) 2)) := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := triK_eigen_form hk hlp hlm hx0 hpos
  obtain ⟨hsq, hr1, hr2⟩ := sqrt2_facts
  have hP0 := pP_zero_pos (k := k) hk
  have hM0 := pM_zero_neg (k := k)
  have ha1 : a * pP k 0 = 1 := by simpa using hn1
  have ha : 0 < a := by
    by_contra h; push Not at h; nlinarith
  have hb : 0 < b := by
    by_contra h; push Not at h; nlinarith
  have hb1 : b * pM k 0 = -1 := by
    have : |b * pM k 0| = 1 := by simpa using hn2
    rw [abs_of_neg (mul_neg_of_pos_of_neg hb hM0)] at this
    linarith
  have hs0 : 0 < s := by linarith
  have hsi : 0 < s⁻¹ := inv_pos.2 hs0
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hsi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  set r := √2 with hr
  have eP : ∀ i, pP k i = ![2 * (1 + r) * k - 4, (k : ℝ) ^ 2 + 6 * k - 4 * r, -(k : ℝ) ^ 2 - 4 * k + 4] i :=
    fun i => rfl
  have eM : ∀ i, pM k i = ![2 * (1 - r) * k - 4, (k : ℝ) ^ 2 + 6 * k + 4 * r, -(k : ℝ) ^ 2 - 4 * k + 4] i :=
    fun i => rfl
  simp only [eP, eM] at ha1 hb1
  simp only [Matrix.cons_val_zero] at ha1 hb1
  have e0 : (s • (a • pP k) + s⁻¹ • (b • pM k)) 0 = s - s⁻¹ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eP, eM, Matrix.cons_val_zero]
    linear_combination s * ha1 + s⁻¹ * hb1
  have eδ : (s • (a • pP k) + s⁻¹ • (b • pM k)) 1 + (s • (a • pP k) + s⁻¹ • (b • pM k)) 2 =
      s * (r - 1) + s⁻¹ * (r + 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eP, eM, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
    linear_combination s * (r - 1) * ha1 - s⁻¹ * (r + 1) * hb1 - 2 * k * (s * a + s⁻¹ * b) * hsq
  have eR : 2 * (s • (a • pP k) + s⁻¹ • (b • pM k)) 1 - ((k : ℝ) + 2) *
      ((s • (a • pP k) + s⁻¹ • (b • pM k)) 1 + (s • (a • pP k) + s⁻¹ • (b • pM k)) 2) = 2 * s - 2 * s⁻¹ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eP, eM, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
    linear_combination 2 * s * ha1 + 2 * s⁻¹ * hb1
  refine ⟨⟨by rw [e0]; linarith, by rw [eδ]; nlinarith, by linarith⟩, fun hs2 => ?_⟩
  -- `(k + 4)ψ(δ) - 2ψ(e₁) = 2s(√2 - 2) + 2s⁻¹(√2 + 2) > 0` iff `s² < 3 + 2√2`
  have key : s * (2 - r) < s⁻¹ * (2 + r) := by
    have h1 : s ^ 2 * (2 - r) < (3 + 2 * r) * (2 - r) := mul_lt_mul_of_pos_right hs2 (by linarith)
    have h2 : (3 + 2 * r) * (2 - r) = 2 + r := by linear_combination (-2 : ℝ) * hsq
    have h3 : s * (s * (2 - r)) < s * (s⁻¹ * (2 + r)) := by
      have : s * (s⁻¹ * (2 + r)) = 2 + r := by rw [← mul_assoc, hss, one_mul]
      rw [this]; nlinarith
    exact lt_of_mul_lt_mul_left h3 hs0.le
  nlinarith

/-- The program's `s = 2^{1/8}` (`s² = 2^{1/(n+1)}`, `n = 3`). -/
noncomputable def sProg : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 8)

lemma one_lt_sProg : 1 < sProg := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma sProg_sq_lt : sProg ^ 2 < 3 + 2 * √2 := by
  have h : sProg ^ 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [sProg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) < 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have := Real.sqrt_nonneg 2
  rw [h]; linarith

/-- **`U_k` needs exactly `k/2 + 1` moves under any move rule** (DESCENT.md "U_k family", TIME-BOUND.md §0). For
`k` even, `k ≥ 2`, and the program's beacon `ψ = sλ₊ + s⁻¹λ₋` (normalized eigencovectors with the sign rule, any
`1 < s < √ρ`, e.g. `s = sProg`): every run of the adjacent-descent program from the start state, with any choice of
admissible moves, has length at most `k/2 + 1`, a run of length `k/2 + 1` ends in the obtuse state
`(e₀, x_{k/2+1}, −x_{k/2+2})` where no move is admissible, such a run exists, and every run reaching an obtuse state
has length at least `k/2 + 1`. -/
theorem uk_beacon_exact {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) {lp lm x0 : Fin 3 → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK k)) x0 z)
    (hpos : 0 < chiR (companion (triK k)) x0 x0)
    (hn1 : lp 0 = 1) (hn2 : |lm 0| = 1) {s : ℝ} (hs : 1 < s) (hs2 : s ^ 2 < 3 + 2 * √2) :
    let ψ := s • lp + s⁻¹ • lm
    (∀ (chain : ℕ → (Fin 3 → Vec 3)), chain 0 = startState ψ → ∀ t,
      (∀ i < t, AStep (Uk k) ψ (chain i) (chain (i + 1))) →
        t ≤ k / 2 + 1 ∧ (t = k / 2 + 1 → chain t = Fs (k / 2 + 1)) ∧
        (IsObtuse (gram (Uk k) (chain t)) → k / 2 + 1 ≤ t)) ∧
    IsObtuse (gram (Uk k) (Fs (k / 2 + 1))) ∧ (∀ Γ', ¬ AStep (Uk k) ψ (Fs (k / 2 + 1)) Γ') ∧
    (∃ chain : ℕ → (Fin 3 → Vec 3), chain 0 = startState ψ ∧
      (∀ i < k / 2 + 1, AStep (Uk k) ψ (chain i) (chain (i + 1))) ∧ chain (k / 2 + 1) = Fs (k / 2 + 1)) := by
  intro ψ
  obtain ⟨h1, h2⟩ := beacon_conditions (by omega) hlp hlm hx0 hpos hn1 hn2 hs
  obtain ⟨hA, hB, hC, hD⟩ := uk_run_exact hk h1 (h2 hs2)
  exact ⟨fun chain h0 t hst => ⟨(hA chain h0 t hst).1, (hA chain h0 t hst).2,
    fun hob => uk_lower_bound hk h1 chain h0 hst hob⟩, hB, hC, hD⟩

/-- **The Kronecker lower bound** (DESCENT.md §4, RESULTS "Kronecker lower bound"): for every even `M ≥ 4` the
rank-3 input `U_{M-2}`, whose largest entry has absolute value `M`, needs at least `M/2` single moves of the
adjacent-descent program under any move rule before it can reach an obtuse (YES) state, at the program's beacon
(`s = 2^{1/8}`). -/
theorem kronecker_lower_bound {M : ℕ} (hM : Even M) (hM4 : 4 ≤ M) {lp lm x0 : Fin 3 → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (triS (M - 2)) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (triS (M - 2)) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK (M - 2))) x0 z)
    (hpos : 0 < chiR (companion (triK (M - 2))) x0 x0)
    (hn1 : lp 0 = 1) (hn2 : |lm 0| = 1) :
    (∀ i j, |Uk (M - 2) i j| ≤ M) ∧ |Uk (M - 2) 0 1| = M ∧
    ∀ (chain : ℕ → (Fin 3 → Vec 3)), chain 0 = startState (sProg • lp + sProg⁻¹ • lm) → ∀ t,
      (∀ i < t, AStep (Uk (M - 2)) (sProg • lp + sProg⁻¹ • lm) (chain i) (chain (i + 1))) →
      IsObtuse (gram (Uk (M - 2)) (chain t)) → M / 2 ≤ t := by
  have hk : Even (M - 2) := by
    obtain ⟨m, rfl⟩ := hM; exact ⟨m - 1, by omega⟩
  have hMc : ((M - 2 : ℕ) : ℤ) = (M : ℤ) - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ M)]; ring
  refine ⟨fun i j => ?_, ?_, fun chain h0 t hst hob => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Uk, hMc, abs_le] <;> omega
  · simp [Uk, hMc]
  · obtain ⟨h1, -⟩ := beacon_conditions (by omega) hlp hlm hx0 hpos hn1 hn2 one_lt_sProg
    have := uk_lower_bound hk h1 chain h0 hst hob
    omega

/-- **The beacon exists** (so `uk_beacon_exact` is not vacuous): `λ₊ = pP/pP(e₀)` and `λ₋ = −pM/pM(e₀)` are the
normalized eigencovectors, and the sign rule holds with `χ(x₀, x₀) = 8`. -/
theorem beacon_exists {k : ℕ} (hk : 1 ≤ k) : ∃ lp lm x0 : Fin 3 → ℝ,
    (∀ x, lp ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2) * (lp ⬝ᵥ x)) ∧
    (∀ x, lm ⬝ᵥ (toReal (reflProd (triS k) simple) *ᵥ x) = (3 + 2 * √2)⁻¹ * (lm ⬝ᵥ x)) ∧
    (∀ z, (lp + lm) ⬝ᵥ z = chiR (companion (triK k)) x0 z) ∧
    0 < chiR (companion (triK k)) x0 x0 ∧ lp 0 = 1 ∧ |lm 0| = 1 := by
  obtain ⟨hsq, hr1, hr2⟩ := sqrt2_facts
  have hP0 := pP_zero_pos (k := k) hk
  have hM0 := pM_zero_neg (k := k)
  set a := (pP k 0)⁻¹ with ha_def
  set b := (-pM k 0)⁻¹ with hb_def
  have hα : a * pP k 0 = 1 := inv_mul_cancel₀ hP0.ne'
  have hβ : b * (-pM k 0) = 1 := inv_mul_cancel₀ (by linarith)
  set r := √2 with hr
  have hinv : (3 + 2 * r)⁻¹ = 3 - 2 * r :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-4 : ℝ) * hsq)
  set w : Fin 3 → ℝ := a • pP k + b • pM k with hw
  set x0 : Fin 3 → ℝ := ![w 0, w 1 + ((k : ℝ) + 2) * w 0, w 2 - k * w 0 + 2 * (w 1 + ((k : ℝ) + 2) * w 0)]
    with hx0_def
  have hC : toReal (reflProd (triS k) simple) =
      !![3, (k : ℝ) + 6, -(k : ℝ) - 4; 2 - (k : ℝ), 3, -2; -(k : ℝ), 2, -1] := by
    rw [reflProd_triS]; ext i j; fin_cases i <;> fin_cases j <;> simp [toReal]
  have hU : x0 ᵥ* toReal (companion (triK k)) = w := by
    funext j; fin_cases j <;>
      simp [x0, vecMul, dotProduct, Fin.sum_univ_three, toReal, companion, triK] <;> ring
  refine ⟨a • pP k, b • pM k, x0, fun x => ?_, fun x => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · have hv : (a • pP k) ᵥ* toReal (reflProd (triS k) simple) = (3 + 2 * r) • (a • pP k) := by
      funext j
      rw [hC]
      fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three, pP]
      · linear_combination (-4 * k * a) * hsq
      · linear_combination (8 * a) * hsq
      · ring
    rw [Matrix.dotProduct_mulVec, hv, smul_dotProduct, smul_eq_mul]
  · have hv : (b • pM k) ᵥ* toReal (reflProd (triS k) simple) = (3 - 2 * r) • (b • pM k) := by
      funext j
      rw [hC]
      fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three, pM]
      · linear_combination (-4 * k * b) * hsq
      · linear_combination (8 * b) * hsq
      · ring
    rw [hinv, Matrix.dotProduct_mulVec, hv, smul_dotProduct, smul_eq_mul]
  · rw [chiR, Matrix.dotProduct_mulVec, hU]
  · rw [chiR, Matrix.dotProduct_mulVec, hU]
    have e : w ⬝ᵥ x0 = 8 := by
      simp only [x0, hw, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      simp only [pP, pM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hα hβ ⊢
      linear_combination (-4 * (a ^ 2 * k ^ 2 + 4 * a ^ 2 * k - 4 * a ^ 2 + 6 * a * b * k ^ 2 - 8 * a * b * k +
        8 * a * b + b ^ 2 * k ^ 2 + 4 * b ^ 2 * k - 4 * b ^ 2)) * hsq +
        (8 * b * (-(2 * (1 - r) * k - 4))) * hα + 8 * hβ
    rw [e]; norm_num
  · simp [hα]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show b * pM k 0 = -1 by linarith [hβ]]; norm_num

end QuiverMutation.LowB
