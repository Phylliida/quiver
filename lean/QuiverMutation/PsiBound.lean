import QuiverMutation.NuBound

/-!
# Normalization-free Perron quantities `Ψ(W)`

For an upper labelled connected wild quiver `B` with spectral data, and an integer matrix `W`, put
`Ψ(W) = Σ_{i,a} W_ia y⁺_i ℓ⁺_a / (ℓ⁺·y⁺)`. It does not depend on the normalization of `y⁺`, `ℓ⁺`,
and `Ψ(W) = (Σ W_ia adj(ρI - Φ)_ia) / χ'(ρ)` (rank-one adjugate). Hence `|Ψ(W)|` is bounded above,
and below by Liouville when it is nonzero, in terms of `n`, `β = max |b_ij|` and `Σ |W_ia|`.
For `W = (Uz) xᵀ`, `Ψ(W) = ℓ⁺(x) ℓ⁻(z) / (ℓ⁺·y⁺)`.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

/-- `Ψ(W) = Σ W_ia y⁺_i ℓ⁺_a / (ℓ⁺·y⁺)`. -/
noncomputable def psiW (sd : SpectralData B) (W : Mat n) : ℝ :=
  (∑ i, ∑ a, (W i a : ℝ) * sd.yp i * ellP sd a) / (ellP sd ⬝ᵥ sd.yp)

lemma psiW_sub (sd : SpectralData B) (W1 W2 : Mat n) :
    psiW sd (W1 - W2) = psiW sd W1 - psiW sd W2 := by
  unfold psiW
  rw [← sub_div]; congr 1
  simp only [Matrix.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- `Ψ((Uz) xᵀ) = ℓ⁺(x) ℓ⁻(z) / (ℓ⁺·y⁺)`. -/
lemma psiW_rank1 (sd : SpectralData B) (x z : Vec n) :
    psiW sd (Matrix.of fun i a => (companion B *ᵥ z) i * x a) =
      (ellP sd ⬝ᵥ vR x) * (ellM sd ⬝ᵥ vR z) / (ellP sd ⬝ᵥ sd.yp) := by
  unfold psiW; congr 1
  have h1 : ellM sd ⬝ᵥ vR z = ∑ i, sd.yp i * ((companion B *ᵥ z) i : ℝ) := by
    simp only [ellM, vR, dotProduct, vecMul, mulVec, toReal, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [eq_intCast]; ring
  rw [h1, dotProduct, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [Matrix.of_apply, Int.cast_mul, vR]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma one_le_cBound (n β : ℕ) : (1 : ℝ) ≤ cBound n β := by
  unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
  linarith

section Bounds

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
include hskew hup hconn hwild hβ

/-- The identity `Ψ(W) χ'(ρ) = Σ W_ia adj(ρI - Φ)_ia` and the basic bounds. -/
private lemma psiW_aux (W : Mat n) :
    (∑ i, ∑ a, (W i a : ℝ) * adjugate (scalar (Fin n) sd.ρ - (coxeter B).map (algebraMap ℤ ℝ)) i a) =
      eval sd.ρ (derivative (toReal (coxeter B)).charpoly) * psiW sd W ∧
    eval sd.ρ (derivative (toReal (coxeter B)).charpoly) ≠ 0 ∧
    ((coxeter B).charpoly.map (algebraMap ℤ ℂ)).IsRoot (sd.ρ : ℂ) ∧
    (∀ l : ℂ, ((coxeter B).charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n) ∧
    (∀ i j, (|(coxeter B) i j| : ℝ) ≤ (1 + β) ^ n) := by
  have hΦeq : (coxeter B) = reflProd (companion B + (companion B)ᵀ) simple := by
    show reflProd (cartan B) simple = _; rw [cartan_eq_companion_add hskew hup]
  have htoR : (coxeter B).map (algebraMap ℤ ℝ) = toReal (coxeter B) := by
    rw [algebraMap_int_eq]; rfl
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  refine ⟨?_, eval_derivative_ne_zero_of_simple (by rw [charpoly_toReal_coxeter]; exact sd.simple),
    ?_, ?_, ?_⟩
  · rw [htoR]
    simp only [adj_coxeter hskew hup hconn hwild sd, psiW]
    rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · have h1 := sd.isRoot
    rw [IsRoot, coxPoly, eval_map] at h1
    rw [IsRoot, eval_map, algebraMap_int_eq]
    have := congrArg Complex.ofRealHom h1
    rw [map_zero, hom_eval₂] at this
    simpa using this
  · intro l hl
    have hne : (coxeter B).charpoly.map (algebraMap ℤ ℂ) ≠ 0 :=
      ((Matrix.charpoly_monic (coxeter B)).map _).ne_zero
    have := cox_eigenvalue_le hβ (z := l) (by rw [← hΦeq]; exact (mem_roots hne).2 hl)
    exact_mod_cast this
  · intro i j; have := cox_abs_le hβ i j; rw [← hΦeq] at this; exact_mod_cast this

/-- **Upper bound for `Ψ(W)`.** -/
theorem psiW_le (W : Mat n) :
    |psiW sd W| ≤ (∑ i, ∑ a, (|W i a| : ℝ)) * (n.factorial * cBound n β ^ n) *
      (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1) := by
  obtain ⟨hid, hd, hρroot, hΛ, hA⟩ := psiW_aux hskew hup hconn hwild sd hβ W
  obtain ⟨hid1, -⟩ := psiW_aux hskew hup hconn hwild sd hβ 1
  have hc1 : (1 : ℝ) ≤ cBound n β := one_le_cBound n β
  have hcz : ‖(sd.ρ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hρroot; linarith
  have hψ1 : psiW sd 1 = 1 := by
    unfold psiW
    rw [div_eq_one_iff_eq (ellP_yp_ne_zero hskew hup hconn hwild sd), dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  -- Liouville for `χ'(ρ)`
  have hlow := adjVal_lower (coxeter B) 1 hρroot
    (by rw [adjVal_ofReal, hid1, hψ1, mul_one]; exact_mod_cast hd) hΛ (by positivity) hA
  rw [adjVal_ofReal, hid1, hψ1, mul_one, Complex.norm_real, Real.norm_eq_abs] at hlow
  have hW1 : (∑ i, ∑ j, (|((1 : Mat n) i j)| : ℝ)) = n := by simp [one_apply, apply_ite]
  rw [hW1] at hlow
  have hlow' : 1 ≤ |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| *
      (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1) := hlow
  -- the numerator from above
  have hup' := norm_adjVal_le (coxeter B) W (z := (sd.ρ : ℂ)) hc1 hA hcz
  rw [adjVal_ofReal, hid, Complex.norm_real, Real.norm_eq_abs, abs_mul] at hup'
  set X := max 1 (n * (n.factorial * cBound n β ^ n))
  have hden : 0 < |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| := abs_pos.2 hd
  have hXp : 0 ≤ X ^ (n - 1) := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hS : 0 ≤ (∑ i, ∑ a, (|W i a| : ℝ)) * (n.factorial * cBound n β ^ n) := by
    have := hc1; positivity
  calc |psiW sd W| = |psiW sd W| * 1 := (mul_one _).symm
    _ ≤ |psiW sd W| * (|eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| * X ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hlow' (abs_nonneg _)
    _ = |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| * |psiW sd W| * X ^ (n - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hup' hXp

/-- **Lower bound for a nonzero `Ψ(W)`** (Liouville). -/
theorem psiW_ge (W : Mat n) (h0 : psiW sd W ≠ 0) :
    1 / ((max 1 ((∑ i, ∑ a, (|W i a| : ℝ)) * (n.factorial * cBound n β ^ n))) ^ (n - 1) *
      (n * (n.factorial * cBound n β ^ n))) ≤ |psiW sd W| := by
  obtain ⟨hid, hd, hρroot, hΛ, hA⟩ := psiW_aux hskew hup hconn hwild sd hβ W
  obtain ⟨hid1, -⟩ := psiW_aux hskew hup hconn hwild sd hβ 1
  have hc1 : (1 : ℝ) ≤ cBound n β := one_le_cBound n β
  have hcz : ‖(sd.ρ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hρroot; linarith
  have hψ1 : psiW sd 1 = 1 := by
    unfold psiW
    rw [div_eq_one_iff_eq (ellP_yp_ne_zero hskew hup hconn hwild sd), dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  -- `χ'(ρ)` from above
  have hupD := norm_adjVal_le (coxeter B) 1 (z := (sd.ρ : ℂ)) hc1 hA hcz
  rw [adjVal_ofReal, hid1, hψ1, mul_one, Complex.norm_real, Real.norm_eq_abs] at hupD
  have hW1 : (∑ i, ∑ j, (|((1 : Mat n) i j)| : ℝ)) = n := by simp [one_apply, apply_ite]
  rw [hW1] at hupD
  -- the numerator from below
  have hlow := adjVal_lower (coxeter B) W hρroot
    (by rw [adjVal_ofReal, hid]; exact_mod_cast mul_ne_zero hd h0) hΛ (by positivity) hA
  rw [adjVal_ofReal, hid, Complex.norm_real, Real.norm_eq_abs, abs_mul] at hlow
  have hcB : (n * (1 + β) ^ n + (1 + β) ^ n + 1 : ℝ) = cBound n β := rfl
  rw [hcB] at hlow
  set X := max 1 ((∑ i, ∑ a, (|W i a| : ℝ)) * (n.factorial * cBound n β ^ n))
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXp : 0 < X ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hX1) _
  have hn : 0 < n := pos_of_spectralData sd
  have hC : (0 : ℝ) < n * (n.factorial * cBound n β ^ n) := by have := hc1; positivity
  rw [div_le_iff₀ (mul_pos hXp hC)]
  have hden := abs_nonneg (eval sd.ρ (derivative (toReal (coxeter B)).charpoly))
  calc (1 : ℝ) ≤ |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| * |psiW sd W| * X ^ (n - 1) :=
        hlow
    _ ≤ (n * (n.factorial * cBound n β ^ n)) * |psiW sd W| * X ^ (n - 1) := by gcongr
    _ = |psiW sd W| * (X ^ (n - 1) * (n * (n.factorial * cBound n β ^ n))) := by ring

end Bounds

end QuiverMutation
