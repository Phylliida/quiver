import QuiverMutation.Descent
import QuiverMutation.Spectral

/-!
# Proposition `lorentz`: termination of the descent in the Lorentzian case (writeup §8.1)

Let `U` be unitriangular, `c = c_U` and let `λ±` be left eigenvectors of `c` for `ρ^{±1}` (`ρ > 1`),
normalized as in `Spectral`: `λ₊ + λ₋ = χ_U(x₀, -)` with `χ_U(x₀, x₀) > 0`. If the symmetrized form
`⟨ , ⟩ = U + Uᵀ` is Lorentzian (signature `(n-1, 1)`), then the descent for `φ_s = sλ₊ + s⁻¹λ₋`
terminates for every `s > 0`.

Proof: `φ_s = ⟨x', -⟩` with `⟨x', x'⟩ < 0`, so `x'^⊥` is positive definite and the set of vectors
`v ∈ ℤⁿ` with `⟨v, v⟩ = 2` and `|φ_s(v)| ≤ h` is finite; the descent keeps norms equal to `2` and
lowers the sum of the heights.

`IsLorentzian` expresses "nondegenerate with exactly one negative eigenvalue" as: there is a
negative vector, and the orthogonal complement of every negative vector is positive definite
(equivalent by Sylvester's law of inertia).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The real symmetric bilinear form of `S`. -/
noncomputable def formR (S : Mat n) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (toReal S *ᵥ y)

/-- `S` is Lorentzian: some vector is negative, and the orthogonal complement of every negative
vector is positive definite. -/
def IsLorentzian (S : Mat n) : Prop :=
  (∃ x : Fin n → ℝ, formR S x x < 0) ∧
    ∀ x y : Fin n → ℝ, formR S x x < 0 → formR S x y = 0 → y ≠ 0 → 0 < formR S y y

lemma formR_vR (S : Mat n) (x y : Vec n) : formR S (vR x) (vR y) = (bil S x y : ℝ) := by
  simp only [formR, bil, toReal_mulVec]; simp [vR, dotProduct]

lemma dot_mulVec_swap (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

section Algebra

variable {U : Mat n} (hU : IsUnitri U)
include hU

lemma toReal_det_ne_zero : (toReal U).det ≠ 0 := by
  have : (toReal U).det = ((U.det : ℤ) : ℝ) := by
    rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [this, det_eq_one_of_unitri hU]; norm_num

lemma toReal_mul_cox :
    toReal U * toReal (reflProd (U + Uᵀ) simple) = -(toReal U)ᵀ := by
  rw [← toReal_mul, mul_reflProd_simple hU, ← toReal_transpose]
  ext i j; simp [toReal]

/-- `χ(a, b) = -χ(b, c a)`. -/
lemma chiR_cox (a b : Fin n → ℝ) :
    chiR U a b = -chiR U b (toReal (reflProd (U + Uᵀ) simple) *ᵥ a) := by
  simp only [chiR]
  rw [mulVec_mulVec, toReal_mul_cox hU, neg_mulVec, dotProduct_neg, neg_neg]
  exact dot_mulVec_swap _ _ _

omit hU in
lemma formR_add_eq (a b : Fin n → ℝ) : formR (U + Uᵀ) a b = chiR U a b + chiR U b a := by
  have : toReal (U + Uᵀ) = toReal U + (toReal U)ᵀ := by ext i j; simp [toReal]
  simp only [formR, chiR, this, add_mulVec, dotProduct_add]
  rw [dot_mulVec_swap ((toReal U)ᵀ), transpose_transpose]

/-- If `λ ∘ c = μ λ` and `χ(z, -) = λ`, then `⟨z, -⟩ = (1 - μ) λ`. -/
lemma formR_of_eig {l z : Fin n → ℝ} {μ : ℝ}
    (hl : ∀ x, l ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = μ * (l ⬝ᵥ x))
    (hz : ∀ v, chiR U z v = l ⬝ᵥ v) (v : Fin n → ℝ) : formR (U + Uᵀ) z v = (1 - μ) * (l ⬝ᵥ v) := by
  rw [formR_add_eq, chiR_cox hU v z, hz, hz, hl]; ring

/-- Every functional is `χ(z, -)` for some `z`. -/
lemma exists_chiR_eq (l : Fin n → ℝ) : ∃ z, ∀ v, chiR U z v = l ⬝ᵥ v := by
  have hdet : ((toReal U)ᵀ).det ≠ 0 := by rw [det_transpose]; exact toReal_det_ne_zero hU
  refine ⟨((toReal U)ᵀ)⁻¹ *ᵥ l, fun v => ?_⟩
  simp only [chiR]
  rw [dot_mulVec_swap, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec,
    dotProduct_comm]

lemma eq_of_chiR_eq {x y : Fin n → ℝ} (h : ∀ v, chiR U x v = chiR U y v) : x = y := by
  have hdet : ((toReal U)ᵀ).det ≠ 0 := by rw [det_transpose]; exact toReal_det_ne_zero hU
  have h1 : ∀ v, v ⬝ᵥ ((toReal U)ᵀ *ᵥ x) = v ⬝ᵥ ((toReal U)ᵀ *ᵥ y) := fun v => by
    rw [← dot_mulVec_swap, ← dot_mulVec_swap]; exact h v
  have h2 : (toReal U)ᵀ *ᵥ x = (toReal U)ᵀ *ᵥ y := by
    ext i; have := h1 (Pi.single i 1); simpa [single_dotProduct] using this
  have h3 := congrArg (((toReal U)ᵀ)⁻¹ *ᵥ ·) h2
  simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec] using h3

/-- **The axis functional is timelike**: `φ_s = ⟨x', -⟩` with `⟨x', x'⟩ < 0`. -/
theorem axis_timelike {ρ : ℝ} (hρ : 1 < ρ) {lp lm x0 : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR U x0 z) (hpos : 0 < chiR U x0 x0) {s : ℝ} (hs : 0 < s) :
    ∃ x' : Fin n → ℝ, (∀ v, formR (U + Uᵀ) x' v = (s • lp + s⁻¹ • lm) ⬝ᵥ v) ∧
      formR (U + Uᵀ) x' x' < 0 := by
  have hρ0 : ρ ≠ 0 := by linarith
  have h1 : 1 - ρ ≠ 0 := by linarith
  have hρi : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h2 : 1 - ρ⁻¹ ≠ 0 := by linarith
  obtain ⟨zp, hzp⟩ := exists_chiR_eq hU lp
  obtain ⟨zm, hzm⟩ := exists_chiR_eq hU lm
  have hfp := formR_of_eig hU hlp hzp
  have hfm := formR_of_eig hU hlm hzm
  -- bilinearity of `formR` in the first slot
  have hlin : ∀ (a b : ℝ) (x y v : Fin n → ℝ),
      formR (U + Uᵀ) (a • x + b • y) v = a * formR (U + Uᵀ) x v + b * formR (U + Uᵀ) y v := by
    intro a b x y v; simp only [formR, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsymm : ∀ x y, formR (U + Uᵀ) x y = formR (U + Uᵀ) y x := by
    intro x y; rw [formR_add_eq, formR_add_eq, add_comm]
  have h1'' : ρ - 1 ≠ 0 := by linarith
  set x' := (s / (1 - ρ)) • zp + (s⁻¹ / (1 - ρ⁻¹)) • zm
  have hx' : ∀ v, formR (U + Uᵀ) x' v = (s • lp + s⁻¹ • lm) ⬝ᵥ v := by
    intro v
    rw [hlin, hfp, hfm, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨x', hx', ?_⟩
  -- isotropy of `z₊`, `z₋`
  have hiso : ∀ (z l : Fin n → ℝ) (μ : ℝ), μ ≠ -1 → (∀ v, chiR U z v = l ⬝ᵥ v) →
      (∀ v, formR (U + Uᵀ) z v = (1 - μ) * (l ⬝ᵥ v)) → formR (U + Uᵀ) z z = 0 := by
    intro z l μ hμ hz hf
    have e1 := hf z
    rw [formR_add_eq, hz] at e1
    have : (1 + μ) * (l ⬝ᵥ z) = 0 := by linarith
    have hl0 : l ⬝ᵥ z = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : μ = -1) hμ
      · exact h
    rw [hf, hl0, mul_zero]
  have hpp := hiso zp lp ρ (by linarith) hzp hfp
  have hmm := hiso zm lm ρ⁻¹ (by have := inv_pos.2 (show (0:ℝ) < ρ by linarith); linarith) hzm hfm
  -- `x₀ = z₊ + z₋`
  have hx0z : x0 = zp + zm := eq_of_chiR_eq hU fun v => by
    rw [← hx0, add_dotProduct, ← hzp, ← hzm]
    simp only [chiR, add_dotProduct]
  -- the cross terms
  have h1' : ρ - 1 ≠ 0 := by linarith
  have hlin2 : ∀ (a b : ℝ) (x y v : Fin n → ℝ),
      formR (U + Uᵀ) v (a • x + b • y) = a * formR (U + Uᵀ) v x + b * formR (U + Uᵀ) v y := by
    intro a b x y v
    simp only [formR, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hab : (1 - ρ) * chiR U zp zm = (1 - ρ⁻¹) * chiR U zm zp := by
    have e1 := hfp zm
    have e2 := hfm zp
    rw [← hzp] at e1; rw [← hzm] at e2
    rw [← e1, ← e2]; exact hsymm zp zm
  have hpp' : chiR U zp zp = 0 := by
    have := hfp zp; rw [hpp, ← hzp] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h h1
    · exact h
  have hmm' : chiR U zm zm = 0 := by
    have := hfm zm; rw [hmm, ← hzm] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h h2
    · exact h
  have hx00 : chiR U x0 x0 = chiR U zp zm + chiR U zm zp := by
    rw [hx0z]; simp only [chiR, add_dotProduct, mulVec_add, dotProduct_add] at hpp' hmm' ⊢
    linarith
  have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
  have hb : chiR U zm zp = -ρ * chiR U zp zm := by
    have e : (ρ - 1) * (chiR U zm zp + ρ * chiR U zp zm) = 0 := by
      linear_combination (-ρ) * hab + chiR U zm zp * hinv
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h h1'
    · linarith
  have ha : chiR U zp zm < 0 := by rw [hx00, hb] at hpos; nlinarith
  -- `⟨x', x'⟩ = 2a / (1 - ρ⁻¹) < 0`
  have hval : formR (U + Uᵀ) x' x' = 2 * chiR U zp zm / (1 - ρ⁻¹) := by
    have e1 : formR (U + Uᵀ) zp zm = (1 - ρ) * chiR U zp zm := by rw [hfp, ← hzp]
    have e2 : formR (U + Uᵀ) zm zp = (1 - ρ) * chiR U zp zm := by rw [hfm, ← hzm, ← hab]
    rw [hlin, hlin2, hlin2, hpp, hmm, e1, e2]
    field_simp
    ring
  rw [hval]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end Algebra

/-! ### Finiteness of norm-`2` vectors of bounded height -/

lemma formR_smul_smul (S : Mat n) (t : ℝ) (w : Fin n → ℝ) :
    formR S (t • w) (t • w) = t ^ 2 * formR S w w := by
  simp only [formR, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- On the orthogonal complement of a negative vector, a Lorentzian form is uniformly positive. -/
lemma lorentz_coercive {S : Mat n} (hL : IsLorentzian S) {x : Fin n → ℝ} (hx : formR S x x < 0) :
    ∃ c > 0, ∀ w, formR S x w = 0 → c * ‖w‖ ^ 2 ≤ formR S w w := by
  have hcont1 : Continuous fun w => formR S x w :=
    continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hcont2 : Continuous fun w => formR S w w :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  set K := {w : Fin n → ℝ | formR S x w = 0 ∧ ‖w‖ = 1}
  have hK : IsCompact K := by
    refine (isCompact_sphere (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ ?_
    · exact (isClosed_eq hcont1 continuous_const).inter (isClosed_eq continuous_norm continuous_const)
    · intro w hw; simpa using hw.2
  have hnorm : ∀ w : Fin n → ℝ, w ≠ 0 → formR S x w = 0 → ‖w‖⁻¹ • w ∈ K := by
    intro w hw0 hw
    refine ⟨?_, ?_⟩
    · simp only [formR, mulVec_smul, dotProduct_smul, smul_eq_mul] at hw ⊢; rw [hw, mul_zero]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  have hscale : ∀ w : Fin n → ℝ, w ≠ 0 →
      formR S w w = ‖w‖ ^ 2 * formR S (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := by
    intro w hw0
    rw [formR_smul_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_pow,
      one_mul]
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0, formR]
    · exfalso
      have := hnorm w hw0 hw
      rw [hKe] at this; exact this
  · obtain ⟨w0, hw0K, hmin⟩ := hK.exists_isMinOn hKne hcont2.continuousOn
    have hpos : 0 < formR S w0 w0 :=
      hL.2 x w0 hx hw0K.1 (fun h => by rw [h] at hw0K; exact absurd hw0K.2 (by simp))
    refine ⟨formR S w0 w0, hpos, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0, formR]
    · rw [hscale w hw0, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (hnorm w hw0 hw)) (by positivity)

/-- For a negative vector `x`, the integer vectors of norm `2` with `|⟨x, v⟩| ≤ h` are finitely
many. -/
theorem finite_norm2_le {S : Mat n} (hL : IsLorentzian S)
    (hsym : ∀ x y, formR S x y = formR S y x) {x : Fin n → ℝ} (hx : formR S x x < 0) (h : ℝ) :
    {v : Vec n | bil S v v = 2 ∧ |formR S x (vR v)| ≤ h}.Finite := by
  obtain ⟨c, hc, hcoer⟩ := lorentz_coercive hL hx
  set N := formR S x x
  have hN : 0 < -N := by linarith
  have hN0 : N ≠ 0 := by linarith
  set R : ℝ := h / (-N) * ‖x‖ + Real.sqrt ((2 + h ^ 2 / (-N)) / c)
  have hlinR : ∀ (a : ℝ) (y z w : Fin n → ℝ),
      formR S w (y - a • z) = formR S w y - a * formR S w z := by
    intro a y z w; simp only [formR, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hbound : ∀ v : Vec n, bil S v v = 2 → |formR S x (vR v)| ≤ h → ‖vR v‖ ≤ R := by
    intro v hv hh
    set y := vR v
    have hy : formR S y y = 2 := by rw [formR_vR, hv]; norm_num
    set a := formR S x y / N
    set w := y - a • x
    have hxw : formR S x w = 0 := by
      rw [hlinR]; show formR S x y - formR S x y / N * N = 0
      rw [div_mul_cancel₀ _ hN0]; ring
    have hww : formR S w w = 2 - a ^ 2 * N := by
      have e1 : formR S w w = formR S w y - a * formR S w x := hlinR a y x w
      have e2 : formR S w y = formR S y y - a * formR S x y := by
        rw [hsym w y, hlinR, hsym y x]
      have e3 : formR S w x = 0 := by rw [hsym]; exact hxw
      rw [e1, e2, e3, hy]
      have : formR S x y = a * N := by simp only [a]; rw [div_mul_cancel₀ _ hN0]
      rw [this]; ring
    have ha : |a| ≤ h / (-N) := by
      simp only [a, abs_div]
      rw [abs_of_neg (by linarith : N < 0)]
      exact div_le_div_of_nonneg_right hh hN.le
    have hww' : formR S w w ≤ 2 + h ^ 2 / (-N) := by
      rw [hww]
      have h1 : a ^ 2 ≤ (h / (-N)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
      have h2 : (h / (-N)) ^ 2 * (-N) = h ^ 2 / (-N) := by field_simp
      nlinarith
    have hw : ‖w‖ ≤ Real.sqrt ((2 + h ^ 2 / (-N)) / c) := by
      rw [← Real.sqrt_sq (norm_nonneg w)]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hc]
      linarith [hcoer w hxw]
    have hyw : y = a • x + w := by simp [w]
    calc ‖y‖ = ‖a • x + w‖ := by rw [← hyw]
      _ ≤ |a| * ‖x‖ + ‖w‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R := by
        simp only [R]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg x)) hw
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-⌈R⌉) ⌈R⌉)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  rintro v ⟨hv, hh⟩ i -
  have h1 : |(v i : ℝ)| ≤ R := by
    have := norm_le_pi_norm (vR v) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hbound v hv hh)
  have h2 : |v i| ≤ ⌈R⌉ := by
    have : ((|v i| : ℤ) : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by
      rw [Int.cast_abs]; exact h1.trans (Int.le_ceil R)
    exact_mod_cast this
  exact ⟨by linarith [neg_abs_le (v i)], by linarith [le_abs_self (v i)]⟩

/-! ### Termination -/

section Steps

variable {S : Mat n} {φ : Fin n → ℝ}

lemma ev_reflect_sub (φ : Fin n → ℝ) (S : Mat n) (x y : Vec n) :
    ev φ (x - bil S x y • y) = ev φ x - bil S x y * ev φ y := by
  rw [sub_eq_add_neg, ← neg_smul, ev_add, ev_smul]; push_cast; ring

lemma dstep_ev_le {Γ Γ' : Fin n → Vec n} (h : DStep S φ Γ Γ') (l : Fin n) :
    ev φ (Γ' l) ≤ ev φ (Γ l) := by
  cases h with
  | step i j hij hα hdec =>
    by_cases hl : l = i
    · subst hl; rw [Function.update_self, ev_normPos, ev_reflect_sub]; exact hdec.le
    · rw [Function.update_of_ne hl]

lemma dstep_sum_lt {Γ Γ' : Fin n → Vec n} (h : DStep S φ Γ Γ') :
    ∑ l, ev φ (Γ' l) < ∑ l, ev φ (Γ l) := by
  have hle := fun l => dstep_ev_le h l
  cases h with
  | step i j hij hα hdec =>
    refine Finset.sum_lt_sum (fun l _ => hle l) ⟨i, Finset.mem_univ _, ?_⟩
    rw [Function.update_self, ev_normPos, ev_reflect_sub]; exact hdec

lemma dstep_ev_nonneg {Γ Γ' : Fin n → Vec n} (h : DStep S φ Γ Γ') (hΓ : ∀ l, 0 ≤ ev φ (Γ l))
    (l : Fin n) : 0 ≤ ev φ (Γ' l) := by
  cases h with
  | step i j hij hα hdec =>
    by_cases hl : l = i
    · subst hl; rw [Function.update_self, ev_normPos]; exact abs_nonneg _
    · rw [Function.update_of_ne hl]; exact hΓ l

lemma bil_normPos (x : Vec n) : bil S (normPos φ x) (normPos φ x) = bil S x x := by
  unfold normPos; split_ifs <;> simp [bil, mulVec_neg]

lemma dstep_norm (hS : IsCartanLike S) {Γ Γ' : Fin n → Vec n} (h : DStep S φ Γ Γ')
    (hΓ : ∀ l, bil S (Γ l) (Γ l) = 2) (l : Fin n) : bil S (Γ' l) (Γ' l) = 2 := by
  cases h with
  | step i j hij hα hdec =>
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, bil_normPos]
      have hc : bil S (Γ j) (Γ l) = bil S (Γ l) (Γ j) := bil_comm hS _ _
      have hjj := hΓ j
      have hll := hΓ l
      simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hc hjj hll ⊢
      rw [hc, hjj, hll]; ring
    · rw [Function.update_of_ne hl]; exact hΓ l

end Steps

/-- **Proposition `lorentz`.** At an order whose symmetrized companion is Lorentzian, the descent
for `φ_s = sλ₊ + s⁻¹λ₋` (with `λ±` normalized as in `Spectral`) terminates for every `s > 0`: there
is no infinite chain of descent steps from the sign-normalized standard basis. -/
theorem lorentz {U : Mat n} (hU : IsUnitri U) (hL : IsLorentzian (U + Uᵀ)) {ρ : ℝ} (hρ : 1 < ρ)
    {lp lm x0 : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ⁻¹ * (lm ⬝ᵥ x))
    (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR U x0 z) (hpos : 0 < chiR U x0 x0) {s : ℝ} (hs : 0 < s)
    (chain : ℕ → (Fin n → Vec n))
    (h0 : chain 0 = fun a => normPos (s • lp + s⁻¹ • lm) (simple a))
    (hstep : ∀ k, DStep (U + Uᵀ) (s • lp + s⁻¹ • lm) (chain k) (chain (k + 1))) : False := by
  set φ := s • lp + s⁻¹ • lm
  have hS := isCartanLike_symm_of_unitri hU
  obtain ⟨x', hx', hneg⟩ := axis_timelike hU hρ hlp hlm hx0 hpos hs
  have hsym : ∀ x y, formR (U + Uᵀ) x y = formR (U + Uᵀ) y x := by
    intro x y; rw [formR_add_eq, formR_add_eq, add_comm]
  have hev : ∀ v, ev φ v = formR (U + Uᵀ) x' (vR v) := by
    intro v; rw [hx', ev_eq_dotProduct]
  -- invariants: norm `2`, heights in `[0, H₀]`
  have hnorm : ∀ k l, bil (U + Uᵀ) (chain k l) (chain k l) = 2 := by
    intro k
    induction k with
    | zero =>
      intro l; rw [h0]; simp only
      rw [bil_normPos, bil_simple_simple hS]
    | succ k ih => exact dstep_norm hS (hstep k) ih
  have hnn : ∀ k l, 0 ≤ ev φ (chain k l) := by
    intro k
    induction k with
    | zero => intro l; rw [h0]; simp only; rw [ev_normPos]; exact abs_nonneg _
    | succ k ih => exact dstep_ev_nonneg (hstep k) ih
  set H0 := ∑ l, ev φ (chain 0 l)
  have hle : ∀ k l, ev φ (chain k l) ≤ H0 := by
    intro k l
    have : ev φ (chain k l) ≤ ev φ (chain 0 l) := by
      induction k with
      | zero => exact le_refl _
      | succ k ih => exact (dstep_ev_le (hstep k) l).trans ih
    exact this.trans (Finset.single_le_sum (f := fun l => ev φ (chain 0 l))
      (fun l _ => hnn 0 l) (Finset.mem_univ l))
  have hF := finite_norm2_le hL hsym hneg H0
  have hstates : Set.range chain ⊆ Set.pi Set.univ
      (fun _ => {v : Vec n | bil (U + Uᵀ) v v = 2 ∧ |formR (U + Uᵀ) x' (vR v)| ≤ H0}) := by
    rintro _ ⟨k, rfl⟩ l -
    refine ⟨hnorm k l, ?_⟩
    rw [← hev, abs_of_nonneg (hnn k l)]; exact hle k l
  have hanti : StrictAnti fun k => ∑ l, ev φ (chain k l) :=
    strictAnti_nat_of_succ_lt fun k => dstep_sum_lt (hstep k)
  have hinj : Function.Injective chain := fun a b hab => hanti.injective (by simp only [hab])
  exact Set.infinite_range_of_injective hinj ((Set.Finite.pi (fun _ => hF)).subset hstates)

end QuiverMutation
