import QuiverMutation.KBound
import QuiverMutation.SkewSel.SizesS

/-!
# The scale bounds `K_ab` with symmetrizer weights (species `KBound`)

At an order frame `B` (entries `≤ β`) with symmetrizer `d` (`0 < d_i ≤ D`), `Φ = coxUnitS B`, `U = companionS d B`
(diagonal `d`), let `ρ` be a simple real eigenvalue of `Φ`, `y` a right and `ℓ` a left `ρ`-eigenvector. Then
`ℓ_a (yᵀU)_b / (ℓ·y) = (Uᵀ adj(ρI − Φ))_{ba} / χ'(ρ)` (`weighted_adj_simple`), a weighted adjugate sum with
integer weights `|U_ib| ≤ D(1+β)` over `χ'(ρ) = tr adj(ρI − Φ)`.

* `K_le_gen`, `K_ge_gen`: the two Liouville bounds for any integer matrix `c` with entries `≤ (1+β)ⁿ` and
  eigenvalues `≤ n(1+β)ⁿ`, and any integer weight matrix `V` with entries `≤ Vm`.
* `K_leS`: `|ℓ_a (yᵀU)_b| / |ℓ·y| ≤ KcS n β D = D · Kc n β`.
* `K_geS`: a nonzero `K_ab` is at least `KgS n β D`. With `a = b = v` this is the species `ν` lower bound
  (Lemma `lower`(d)): `nu_lowerS`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ}

/-- The species upper bound for `K_ab`. -/
noncomputable def KcS (n β D : ℕ) : ℝ := D * Kc n β

/-- The species lower bound for a nonzero `K_ab` (and for `ν`). -/
noncomputable def KgS (n β D : ℕ) : ℝ :=
  1 / ((max 1 (n * ((D : ℝ) * (1 + β)) * (n.factorial * cBound n β ^ n))) ^ (n - 1) *
    (n * (n.factorial * cBound n β ^ n)))

lemma KgS_pos (n β D : ℕ) (hn : 0 < n) : 0 < KgS n β D := by
  unfold KgS
  have : (0 : ℝ) < cBound n β := by unfold cBound; positivity
  have h1 : (0 : ℝ) < max 1 (n * ((D : ℝ) * (1 + β)) * (n.factorial * cBound n β ^ n)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

section Generic

variable {c V : Mat n} {β Vm : ℕ} (hA : ∀ i j, |c i j| ≤ (1 + β) ^ n)
  (hΛ : ∀ z : ℂ, z ∈ (c.charpoly.map (algebraMap ℤ ℂ)).roots → ‖z‖ ≤ n * (1 + β) ^ n)
  (hV : ∀ i j, |V i j| ≤ Vm) {ρ : ℝ} (hsimple : (toReal c).charpoly.rootMultiplicity ρ = 1)
  {y ℓ : Fin n → ℝ} (hy : toReal c *ᵥ y = ρ • y) (hy0 : y ≠ 0) (hℓ : (toReal c)ᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0)
  (hℓy : ℓ ⬝ᵥ y ≠ 0)
include hA hΛ hV hsimple hy hy0 hℓ hℓ0 hℓy

private lemma setup (a b : Fin n) :
    ℓ a * (y ᵥ* toReal V) b / (ℓ ⬝ᵥ y) =
      (∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a) /
        eval ρ (derivative (toReal c).charpoly) ∧
    (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) ∧
    (∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n) ∧
    (∀ i j, (|c i j| : ℝ) ≤ (1 + β) ^ n) ∧ (1 : ℝ) ≤ cBound n β ∧ ‖(ρ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β ∧
    (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) *
      adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) = eval ρ (derivative (toReal c).charpoly) ∧
    (∑ i, ∑ j, ((fun i j => if j = a then V i b else 0 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) *
      adjugate (scalar (Fin n) ρ - c.map (algebraMap ℤ ℝ)) i j) =
      ∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a ∧
    (∑ i, ∑ j, (|((fun i j => if j = a then V i b else 0 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) ≤
      n * Vm := by
  have htoR : c.map (algebraMap ℤ ℝ) = toReal c := by rw [algebraMap_int_eq]; rfl
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    have hr : (toReal c).charpoly.IsRoot ρ := by
      by_contra h; rw [rootMultiplicity_eq_zero h] at hsimple; exact zero_ne_one hsimple
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, IsRoot,
      eval_map] at hr
    rw [IsRoot, eval_map, algebraMap_int_eq]
    have := congrArg Complex.ofRealHom hr
    rw [map_zero, hom_eval₂] at this
    simpa using this
  have hΛ' : ∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    exact hΛ l ((mem_roots hne).2 hl)
  have hc1 : (1 : ℝ) ≤ cBound n β := by
    unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
    linarith
  refine ⟨?_, hρroot, hΛ', fun i j => by exact_mod_cast hA i j, hc1, ?_, ?_, ?_, ?_⟩
  · rw [weighted_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    have hd : eval ρ (derivative (toReal c).charpoly) ≠ 0 := eval_derivative_ne_zero_of_simple hsimple
    field_simp
  · unfold cBound; have := hΛ' _ hρroot; linarith
  · rw [htoR, ← trace_adj_simple _ hsimple hy hy0 hℓ hℓ0 hℓy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  · rw [htoR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [if_pos rfl]; rfl
    · intro j _ hj; simp [hj]
    · simp
  · simp only [apply_ite, abs_zero, Int.cast_zero]
    calc (∑ i, ∑ j, (if j = a then (|(V i b : ℝ)|) else 0 : ℝ)) = ∑ i, (|(V i b : ℝ)|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq']; simp
      _ ≤ ∑ _i : Fin n, (Vm : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hV i b
      _ = n * Vm := by simp

/-- **The scale bound** (generic weights). -/
theorem K_le_gen (a b : Fin n) :
    |ℓ a * (y ᵥ* toReal V) b| / |ℓ ⬝ᵥ y| ≤
      n * Vm * (n.factorial * cBound n β ^ n) * (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1) := by
  obtain ⟨hK, hρroot, hΛ', hA', hc1, hcz, hD, hN, hWv⟩ :=
    setup hA hΛ hV hsimple hy hy0 hℓ hℓ0 hℓy a b
  have hd : eval ρ (derivative (toReal c).charpoly) ≠ 0 := eval_derivative_ne_zero_of_simple hsimple
  have hlow := adjVal_lower c 1 hρroot (by rw [adjVal_ofReal, hD]; exact_mod_cast hd) hΛ'
    (by positivity) hA'
  rw [adjVal_ofReal, hD, Complex.norm_real, Real.norm_eq_abs] at hlow
  have hW1 : (∑ i, ∑ j, (|((1 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) = n := by
    simp [one_apply, apply_ite]
  rw [hW1] at hlow
  have hlow' : 1 ≤ |eval ρ (derivative (toReal c).charpoly)| *
      (max 1 (n * (n.factorial * cBound n β ^ n))) ^ (n - 1) := hlow
  have hup := norm_adjVal_le c (fun i j => if j = a then V i b else 0) (z := (ρ : ℂ)) hc1 hA' hcz
  rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs] at hup
  rw [← abs_div, hK, abs_div]
  have hden : 0 < |eval ρ (derivative (toReal c).charpoly)| := abs_pos.2 hd
  set X := max 1 (n * (n.factorial * cBound n β ^ n))
  rw [div_le_iff₀ hden]
  calc |∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a|
      ≤ (∑ i, ∑ j, (|((fun i j => if j = a then V i b else 0 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) *
          (n.factorial * cBound n β ^ n) := hup
    _ ≤ n * Vm * (n.factorial * cBound n β ^ n) :=
        mul_le_mul_of_nonneg_right hWv (by positivity)
    _ ≤ n * Vm * (n.factorial * cBound n β ^ n) *
          (|eval ρ (derivative (toReal c).charpoly)| * X ^ (n - 1)) := by
        have h0 : (0 : ℝ) ≤ n * Vm * (n.factorial * cBound n β ^ n) := by positivity
        nlinarith [hlow']
    _ = _ := by ring

/-- **The scale bound from below** (generic weights): a nonzero `K_ab` is at least the Liouville bound. -/
theorem K_ge_gen (a b : Fin n) (hne : ℓ a * (y ᵥ* toReal V) b ≠ 0) :
    1 / ((max 1 (n * (Vm : ℝ) * (n.factorial * cBound n β ^ n))) ^ (n - 1) *
      (n * (n.factorial * cBound n β ^ n))) ≤ |ℓ a * (y ᵥ* toReal V) b| / |ℓ ⬝ᵥ y| := by
  obtain ⟨hK, hρroot, hΛ', hA', hc1, hcz, hD, hN, hWv⟩ :=
    setup hA hΛ hV hsimple hy hy0 hℓ hℓ0 hℓy a b
  have hd : eval ρ (derivative (toReal c).charpoly) ≠ 0 := eval_derivative_ne_zero_of_simple hsimple
  have hW1 : (∑ i, ∑ j, (|((1 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) = n := by
    simp [one_apply, apply_ite]
  have hupD := norm_adjVal_le c 1 (z := (ρ : ℂ)) hc1 hA' hcz
  rw [adjVal_ofReal, hD, Complex.norm_real, Real.norm_eq_abs, hW1] at hupD
  have hN0 : (∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a) ≠ 0 := by
    intro h0
    have : ℓ a * (y ᵥ* toReal V) b / (ℓ ⬝ᵥ y) = 0 := by rw [hK, h0, zero_div]
    exact div_ne_zero hne hℓy this
  have hlow := adjVal_lower c (fun i j => if j = a then V i b else 0) hρroot
    (by rw [adjVal_ofReal, hN]; exact_mod_cast hN0) hΛ' (by positivity) hA'
  rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs] at hlow
  set X := max 1 (n * (Vm : ℝ) * (n.factorial * cBound n β ^ n))
  have hXle : max 1 ((∑ i, ∑ j,
      (|((fun i j => if j = a then V i b else 0 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) *
      (n.factorial * (n * (1 + β) ^ n + (1 + β) ^ n + 1) ^ n)) ≤ X := by
    refine max_le_max le_rfl ?_
    have : (n * (1 + β) ^ n + (1 + β) ^ n + 1 : ℝ) = cBound n β := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right hWv (by have := hc1; positivity)
  have hlow' : 1 ≤ |∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a| * X ^ (n - 1) :=
    hlow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
      hXle _) (abs_nonneg _))
  rw [← abs_div, hK, abs_div]
  have hden : 0 < |eval ρ (derivative (toReal c).charpoly)| := abs_pos.2 hd
  have hX1 : 1 ≤ X := le_max_left _ _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (by simp [dotProduct] : ℓ ⬝ᵥ y = 0) hℓy
    · exact h
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < cBound n β := by linarith
    have : 0 < X ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hX1) _
    positivity)]
  calc |eval ρ (derivative (toReal c).charpoly)| ≤ n * (n.factorial * cBound n β ^ n) := hupD
    _ ≤ n * (n.factorial * cBound n β ^ n) *
          (|∑ i, toReal V i b * adjugate (scalar (Fin n) ρ - toReal c) i a| * X ^ (n - 1)) := by
        have h0 : (0 : ℝ) ≤ n * (n.factorial * cBound n β ^ n) := by positivity
        nlinarith [hlow']
    _ = _ := by ring

end Generic

/-- `|companionS d B a b| ≤ D (1 + β)`. -/
lemma companionS_abs_le {d : Fin n → ℤ} {B : Mat n} {β D : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    (hd : ∀ i, 0 < d i ∧ d i ≤ D) (a b : Fin n) : |companionS d B a b| ≤ (D * (1 + β) : ℕ) := by
  rw [companionS_eq_diagonal_mul, diagonal_mul, abs_mul, abs_of_pos (hd a).1]
  push_cast
  exact mul_le_mul (hd a).2 (companion_abs_le hβ a b) (abs_nonneg _) (by positivity)

section Species

variable {d : Fin n → ℤ} {B : Mat n} {β D : ℕ} (hβ : ∀ i j, |B i j| ≤ β) (hd : ∀ i, 0 < d i ∧ d i ≤ D)
  {ρ : ℝ} (hsimple : (toReal (coxUnitS B).val).charpoly.rootMultiplicity ρ = 1)
  {y ℓ : Fin n → ℝ} (hy : toReal (coxUnitS B).val *ᵥ y = ρ • y) (hy0 : y ≠ 0)
  (hℓ : (toReal (coxUnitS B).val)ᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0) (hℓy : ℓ ⬝ᵥ y ≠ 0)
include hβ hd hsimple hy hy0 hℓ hℓ0 hℓy

/-- **The species scale bound**: `|ℓ_a (yᵀ U)_b| / |ℓ·y| ≤ D · Kc n β` with `U = companionS d B`. -/
theorem K_leS (a b : Fin n) :
    |ℓ a * (y ᵥ* toReal (companionS d B)) b| / |ℓ ⬝ᵥ y| ≤ KcS n β D := by
  have := K_le_gen (c := (coxUnitS B).val) (V := companionS d B) (β := β) (Vm := D * (1 + β))
    (fun i j => coxUnitS_abs_le hβ i j) (fun z hz => coxUnitS_eigenvalue_le hβ hz)
    (companionS_abs_le hβ hd) hsimple hy hy0 hℓ hℓ0 hℓy a b
  refine this.trans (le_of_eq ?_)
  unfold KcS Kc; push_cast; ring

/-- **The species scale bound from below**: a nonzero `K_ab` is at least `KgS n β D`. -/
theorem K_geS (a b : Fin n) (hne : ℓ a * (y ᵥ* toReal (companionS d B)) b ≠ 0) :
    KgS n β D ≤ |ℓ a * (y ᵥ* toReal (companionS d B)) b| / |ℓ ⬝ᵥ y| := by
  have := K_ge_gen (c := (coxUnitS B).val) (V := companionS d B) (β := β) (Vm := D * (1 + β))
    (fun i j => coxUnitS_abs_le hβ i j) (fun z hz => coxUnitS_eigenvalue_le hβ hz)
    (companionS_abs_le hβ hd) hsimple hy hy0 hℓ hℓ0 hℓy a b hne
  refine le_trans (le_of_eq ?_) this
  unfold KgS; push_cast; ring

end Species

end QuiverMutation.SkewSel
