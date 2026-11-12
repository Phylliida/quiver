import QuiverMutation.NuBound
import QuiverMutation.CoxInv

/-!
# The scale bound `K_ab = |ℓ⁺(e_a) ℓ⁻(e_b)| / |ℓ⁺·y⁺| ≤ Kc n β` in the order frame

At any order, with `U = U(B, σ)` (weights `≤ β`) and `c = c_U`, let `ρ` be a simple real eigenvalue,
`y⁺` a right and `ℓ⁺` a left eigenvector, and `ℓ⁻ = y⁺ᵀ U` (that is, `ℓ⁻ = χ_U(y⁺, -)`). Then
`ℓ⁺(e_a) ℓ⁻(e_b) / (ℓ⁺·y⁺) = (Uᵀ adj(ρI - c))_{ba} / χ'(ρ)`, a weighted adjugate sum over
`χ'(ρ) = tr adj(ρI - c)`. Both are bounded, the latter from below by Liouville. This replaces the
writeup's bound for `ξ = χ_U(z₊, z₋)` (Lemma `lower`(c)).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

section RankOne

variable (M : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ} (hsimple : M.charpoly.rootMultiplicity ρ = 1)
  {y ℓ : Fin n → ℝ} (hy : M *ᵥ y = ρ • y) (hy0 : y ≠ 0) (hℓ : Mᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0)
  (hℓy : ℓ ⬝ᵥ y ≠ 0)
include hsimple hy hy0 hℓ hℓ0 hℓy

lemma trace_adj_simple : ∑ i, adjugate (scalar (Fin n) ρ - M) i i = eval ρ (derivative M.charpoly) := by
  simp only [adjugate_simple_eig M hsimple hy hy0 hℓ hℓ0 hℓy]
  have e : ∑ i, eval ρ (derivative M.charpoly) / (ℓ ⬝ᵥ y) * y i * ℓ i =
      eval ρ (derivative M.charpoly) / (ℓ ⬝ᵥ y) * (ℓ ⬝ᵥ y) := by
    simp only [mul_assoc, ← Finset.mul_sum, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]; field_simp

lemma weighted_adj_simple (V : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    ∑ i, V i b * adjugate (scalar (Fin n) ρ - M) i a =
      eval ρ (derivative M.charpoly) / (ℓ ⬝ᵥ y) * (y ᵥ* V) b * ℓ a := by
  simp only [adjugate_simple_eig M hsimple hy hy0 hℓ hℓ0 hℓy, vecMul, dotProduct]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end RankOne

/-- The bound for `K_ab`. -/
noncomputable def Kc (n β : ℕ) : ℝ :=
  n * (1 + β) * (n.factorial * cBound n β ^ n) * (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1)

/-- **The scale bound.** -/
theorem K_le {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) {ρ : ℝ}
    (hsimple : (toReal (reflProd (companion B + (companion B)ᵀ) simple)).charpoly.rootMultiplicity ρ = 1)
    {y ℓ : Fin n → ℝ}
    (hy : toReal (reflProd (companion B + (companion B)ᵀ) simple) *ᵥ y = ρ • y) (hy0 : y ≠ 0)
    (hℓ : (toReal (reflProd (companion B + (companion B)ᵀ) simple))ᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0)
    (hℓy : ℓ ⬝ᵥ y ≠ 0) (a b : Fin n) :
    |ℓ a * (y ᵥ* toReal (companion B)) b| / |ℓ ⬝ᵥ y| ≤ Kc n β := by
  set c := reflProd (companion B + (companion B)ᵀ) simple
  set U := companion B
  have htoR : c.map (algebraMap ℤ ℝ) = toReal c := by rw [algebraMap_int_eq]; rfl
  have hd : eval ρ (derivative (toReal c).charpoly) ≠ 0 := eval_derivative_ne_zero_of_simple hsimple
  -- the identities
  have hK : ℓ a * (y ᵥ* toReal U) b / (ℓ ⬝ᵥ y) =
      (∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a) /
        eval ρ (derivative (toReal c).charpoly) := by
    rw [weighted_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    field_simp
  -- eigenvalue and entry bounds
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    have hr : (toReal c).charpoly.IsRoot ρ := by
      by_contra h; rw [rootMultiplicity_eq_zero h] at hsimple; exact zero_ne_one hsimple
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, IsRoot,
      eval_map] at hr
    rw [IsRoot, eval_map, algebraMap_int_eq]
    have := congrArg Complex.ofRealHom hr
    rw [map_zero, hom_eval₂] at this
    simpa using this
  have hΛ : ∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := cox_eigenvalue_le hβ (z := l) ((mem_roots hne).2 hl)
    exact_mod_cast this
  have hA : ∀ i j, (|c i j| : ℝ) ≤ (1 + β) ^ n := by
    intro i j; exact_mod_cast cox_abs_le hβ i j
  have hc1 : (1 : ℝ) ≤ cBound n β := by
    unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
    linarith
  have hcz : ‖(ρ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hρroot; linarith
  -- Liouville for `χ'(ρ) = adjVal c 1 ρ`
  have hD : (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) *
      adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) =
      eval ρ (derivative (toReal c).charpoly) := by
    rw [htoR, ← trace_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  have hlow := adjVal_lower c 1 hρroot (by rw [adjVal_ofReal, hD]; exact_mod_cast hd) hΛ
    (by positivity) hA
  rw [adjVal_ofReal, hD, Complex.norm_real, Real.norm_eq_abs] at hlow
  have hW1 : (∑ i, ∑ j, (|((1 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) = n := by
    simp [one_apply, apply_ite]
  rw [hW1] at hlow
  have hlow' : 1 ≤ |eval ρ (derivative (toReal c).charpoly)| *
      (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1) := hlow
  -- the upper bound for the numerator
  set W : Matrix (Fin n) (Fin n) ℤ := fun i j => if j = a then U i b else 0
  have hN : (∑ i, ∑ j, (W i j : ℝ) * adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) =
      ∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a := by
    rw [htoR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [W, if_pos rfl]; rfl
    · intro j _ hj; simp [W, hj]
    · simp
  have hup := norm_adjVal_le c W (z := (ρ : ℂ)) hc1 hA hcz
  rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs] at hup
  have hWv : (∑ i, ∑ j, (|W i j| : ℝ)) ≤ n * (1 + β) := by
    simp only [W, apply_ite, abs_zero, Int.cast_zero]
    calc (∑ i, ∑ j, (if j = a then (|(U i b : ℝ)|) else 0 : ℝ)) = ∑ i, (|(U i b : ℝ)|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq']; simp
      _ ≤ ∑ _i : Fin n, ((1 + β : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := companion_abs_le hβ i b
          push_cast at this ⊢; exact_mod_cast this
      _ = n * (1 + β) := by simp; ring
  -- combine
  rw [← abs_div, hK, abs_div]
  have hden : 0 < |eval ρ (derivative (toReal c).charpoly)| := abs_pos.2 hd
  set X := max 1 (n * (n.factorial * cBound n β ^ n))
  have hX1 : 1 ≤ X := le_max_left _ _
  unfold Kc
  rw [div_le_iff₀ hden]
  calc |∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a|
      ≤ (∑ i, ∑ j, (|W i j| : ℝ)) * (n.factorial * cBound n β ^ n) := hup
    _ ≤ n * (1 + β) * (n.factorial * cBound n β ^ n) :=
        mul_le_mul_of_nonneg_right hWv (by positivity)
    _ ≤ n * (1 + β) * (n.factorial * cBound n β ^ n) *
          (|eval ρ (derivative (toReal c).charpoly)| * X ^ (n - 1)) := by
        have h0 : (0 : ℝ) ≤ n * (1 + β) * (n.factorial * cBound n β ^ n) := by positivity
        nlinarith [hlow']
    _ = _ := by ring

/-- The lower bound for a nonzero `K_ab`. -/
noncomputable def Kg (n β : ℕ) : ℝ :=
  1 / ((max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n))) ^ (n - 1) *
    (n * (n.factorial * cBound n β ^ n)))

lemma Kg_pos (n β : ℕ) (hn : 0 < n) : 0 < Kg n β := by
  unfold Kg
  have : (0 : ℝ) < cBound n β := by unfold cBound; positivity
  have h1 : (0 : ℝ) < max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- **The scale bound from below** (Liouville): a nonzero `K_ab` is at least `Kg n β`. -/
theorem K_ge {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) {ρ : ℝ}
    (hsimple : (toReal (reflProd (companion B + (companion B)ᵀ) simple)).charpoly.rootMultiplicity ρ = 1)
    {y ℓ : Fin n → ℝ}
    (hy : toReal (reflProd (companion B + (companion B)ᵀ) simple) *ᵥ y = ρ • y) (hy0 : y ≠ 0)
    (hℓ : (toReal (reflProd (companion B + (companion B)ᵀ) simple))ᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0)
    (hℓy : ℓ ⬝ᵥ y ≠ 0) (a b : Fin n) (hne : ℓ a * (y ᵥ* toReal (companion B)) b ≠ 0) :
    Kg n β ≤ |ℓ a * (y ᵥ* toReal (companion B)) b| / |ℓ ⬝ᵥ y| := by
  set c := reflProd (companion B + (companion B)ᵀ) simple
  set U := companion B
  have htoR : c.map (algebraMap ℤ ℝ) = toReal c := by rw [algebraMap_int_eq]; rfl
  have hd : eval ρ (derivative (toReal c).charpoly) ≠ 0 := eval_derivative_ne_zero_of_simple hsimple
  have hK : ℓ a * (y ᵥ* toReal U) b / (ℓ ⬝ᵥ y) =
      (∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a) /
        eval ρ (derivative (toReal c).charpoly) := by
    rw [weighted_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    field_simp
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    have hr : (toReal c).charpoly.IsRoot ρ := by
      by_contra h; rw [rootMultiplicity_eq_zero h] at hsimple; exact zero_ne_one hsimple
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, IsRoot,
      eval_map] at hr
    rw [IsRoot, eval_map, algebraMap_int_eq]
    have := congrArg Complex.ofRealHom hr
    rw [map_zero, hom_eval₂] at this
    simpa using this
  have hΛ : ∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := cox_eigenvalue_le hβ (z := l) ((mem_roots hne).2 hl)
    exact_mod_cast this
  have hA : ∀ i j, (|c i j| : ℝ) ≤ (1 + β) ^ n := by
    intro i j; exact_mod_cast cox_abs_le hβ i j
  have hc1 : (1 : ℝ) ≤ cBound n β := by
    unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
    linarith
  have hcz : ‖(ρ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hρroot; linarith
  -- the denominator `χ'(ρ) = adjVal c 1 ρ` from above
  have hD : (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) *
      adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) =
      eval ρ (derivative (toReal c).charpoly) := by
    rw [htoR, ← trace_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  have hW1 : (∑ i, ∑ j, (|((1 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) = n := by
    simp [one_apply, apply_ite]
  have hupD := norm_adjVal_le c 1 (z := (ρ : ℂ)) hc1 hA hcz
  rw [adjVal_ofReal, hD, Complex.norm_real, Real.norm_eq_abs, hW1] at hupD
  -- the numerator from below
  set W : Matrix (Fin n) (Fin n) ℤ := fun i j => if j = a then U i b else 0
  have hN : (∑ i, ∑ j, (W i j : ℝ) * adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) =
      ∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a := by
    rw [htoR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [W, if_pos rfl]; rfl
    · intro j _ hj; simp [W, hj]
    · simp
  have hN0 : (∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a) ≠ 0 := by
    intro h0
    have : ℓ a * (y ᵥ* toReal U) b / (ℓ ⬝ᵥ y) = 0 := by rw [hK, h0, zero_div]
    exact div_ne_zero hne hℓy this
  have hlow := adjVal_lower c W hρroot (by rw [adjVal_ofReal, hN]; exact_mod_cast hN0) hΛ
    (by positivity) hA
  rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs] at hlow
  have hWv : (∑ i, ∑ j, (|W i j| : ℝ)) ≤ n * (1 + β) := by
    simp only [W, apply_ite, abs_zero, Int.cast_zero]
    calc (∑ i, ∑ j, (if j = a then (|(U i b : ℝ)|) else 0 : ℝ)) = ∑ i, (|(U i b : ℝ)|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq']; simp
      _ ≤ ∑ _i : Fin n, ((1 + β : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := companion_abs_le hβ i b
          push_cast at this ⊢; exact_mod_cast this
      _ = n * (1 + β) := by simp; ring
  set X := max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n))
  have hXle : max 1 ((∑ i, ∑ j, (|W i j| : ℝ)) * (n.factorial * (n * (1 + β) ^ n + (1 + β) ^ n + 1) ^ n))
      ≤ X := by
    refine max_le_max le_rfl ?_
    have : (n * (1 + β) ^ n + (1 + β) ^ n + 1 : ℝ) = cBound n β := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right hWv (by have := hc1; positivity)
  have hlow' : 1 ≤ |∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a| * X ^ (n - 1) :=
    hlow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
      hXle _) (abs_nonneg _))
  -- combine
  rw [← abs_div, hK, abs_div]
  have hden : 0 < |eval ρ (derivative (toReal c).charpoly)| := abs_pos.2 hd
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXp : 0 < X ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hX1) _
  have hC : (0 : ℝ) < n.factorial * cBound n β ^ n := by have := hc1; positivity
  unfold Kg
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; exact absurd (by simp [dotProduct] : ℓ ⬝ᵥ y = 0) hℓy
      · exact h
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity)]
  calc |eval ρ (derivative (toReal c).charpoly)| ≤ n * (n.factorial * cBound n β ^ n) := hupD
    _ ≤ n * (n.factorial * cBound n β ^ n) *
          (|∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - toReal c) i a| * X ^ (n - 1)) := by
        have h0 : (0 : ℝ) ≤ n * (n.factorial * cBound n β ^ n) := by positivity
        nlinarith [hlow']
    _ = _ := by ring

end QuiverMutation
