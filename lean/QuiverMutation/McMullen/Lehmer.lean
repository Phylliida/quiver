import Mathlib

/-!
# Lehmer's number

`L(x) = x¹⁰ + x⁹ − x⁷ − x⁶ − x⁵ − x⁴ − x³ + x + 1` (Lehmer's polynomial, McMullen 2002, (1.1)) has exactly one
real root `λ_L > 1`, Lehmer's number `≈ 1.1762808`. Since `L` is reciprocal, `L(x) = x⁵ R(x + x⁻¹)` with
`R(y) = y⁵ + y⁴ − 5y³ − 5y² + 4y + 3`, and `R(2 + u) = −1 + 36u + 69u² + 43u³ + 11u⁴ + u⁵` is strictly increasing
for `u ≥ 0`. So `R` has a unique root `y_L > 2` and `λ_L` is the root `> 1` of `x + x⁻¹ = y_L`.

We also introduce `α_L = √(y_L + 2) = (λ_L + 1)/√λ_L ≈ 2.0065936`, the spectral radius of the adjacency matrix
of `E₁₀ = T(1,2,6)` (McMullen's relation `2 + β + β⁻¹ = α²`, (5.1)), with `α_L² λ_L = (λ_L + 1)²`.
-/

namespace QuiverMutation

namespace McMullen

/-- Lehmer's polynomial (as a real function). -/
def lehmerPoly (x : ℝ) : ℝ := x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

/-- The trace form of Lehmer's polynomial: `L(x) = x⁵ R(x + x⁻¹)`. -/
def lehmerR (y : ℝ) : ℝ := y ^ 5 + y ^ 4 - 5 * y ^ 3 - 5 * y ^ 2 + 4 * y + 3

lemma lehmerR_shift (u : ℝ) :
    lehmerR (2 + u) = -1 + 36 * u + 69 * u ^ 2 + 43 * u ^ 3 + 11 * u ^ 4 + u ^ 5 := by
  unfold lehmerR; ring

lemma lehmerPoly_eq (x : ℝ) (hx : x ≠ 0) : lehmerPoly x = x ^ 5 * lehmerR (x + x⁻¹) := by
  unfold lehmerPoly lehmerR
  field_simp
  ring

lemma lehmerR_strictMonoOn : StrictMonoOn lehmerR (Set.Ici 2) := by
  intro y hy z hz hyz
  simp only [Set.mem_Ici] at hy hz
  have e1 := lehmerR_shift (y - 2)
  have e2 := lehmerR_shift (z - 2)
  rw [show 2 + (y - 2) = y by ring] at e1
  rw [show 2 + (z - 2) = z by ring] at e2
  rw [e1, e2]
  have h0 : 0 ≤ y - 2 := by linarith
  have h1 : y - 2 < z - 2 := by linarith
  have p2 := pow_le_pow_left₀ h0 h1.le 2
  have p3 := pow_le_pow_left₀ h0 h1.le 3
  have p4 := pow_le_pow_left₀ h0 h1.le 4
  have p5 := pow_le_pow_left₀ h0 h1.le 5
  nlinarith

lemma lehmerR_continuous : Continuous lehmerR := by unfold lehmerR; fun_prop

theorem existsUnique_lehmerY : ∃! y : ℝ, 2 < y ∧ lehmerR y = 0 := by
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Set.Icc (2 : ℝ) 3, lehmerR y = 0 := by
    have := intermediate_value_Icc (show (2 : ℝ) ≤ 3 by norm_num) lehmerR_continuous.continuousOn
    exact this ⟨by unfold lehmerR; norm_num, by unfold lehmerR; norm_num⟩
  have hy2 : 2 < y := by
    rcases hy.1.lt_or_eq with h | h
    · exact h
    · subst h; unfold lehmerR at hy0; norm_num at hy0
  refine ⟨y, ⟨hy2, hy0⟩, fun z ⟨hz, hz0⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := lehmerR_strictMonoOn (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 hy2.le) h; linarith
  · have := lehmerR_strictMonoOn (Set.mem_Ici.2 hy2.le) (Set.mem_Ici.2 hz.le) h; linarith

/-- `y_L = λ_L + λ_L⁻¹ ≈ 2.0264174`, the unique root `> 2` of `R`. -/
noncomputable def lehmerY : ℝ := Classical.choose existsUnique_lehmerY.exists

lemma lehmerY_spec : 2 < lehmerY ∧ lehmerR lehmerY = 0 := Classical.choose_spec existsUnique_lehmerY.exists

lemma two_lt_lehmerY : 2 < lehmerY := lehmerY_spec.1

lemma lehmerR_lehmerY : lehmerR lehmerY = 0 := lehmerY_spec.2

lemma lehmerY_unique {y : ℝ} (hy : 2 < y) (h0 : lehmerR y = 0) : y = lehmerY :=
  existsUnique_lehmerY.unique ⟨hy, h0⟩ lehmerY_spec

lemma lehmerY_lt_of {b : ℝ} (hb : 2 ≤ b) (h : 0 < lehmerR b) : lehmerY < b := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with hlt | heq
  · have := lehmerR_strictMonoOn (Set.mem_Ici.2 hb) (Set.mem_Ici.2 two_lt_lehmerY.le) hlt
    rw [lehmerR_lehmerY] at this; linarith
  · rw [heq, lehmerR_lehmerY] at h; exact lt_irrefl _ h

lemma lt_lehmerY_of {b : ℝ} (hb : 2 ≤ b) (h : lehmerR b < 0) : b < lehmerY := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with hlt | heq
  · have := lehmerR_strictMonoOn (Set.mem_Ici.2 two_lt_lehmerY.le) (Set.mem_Ici.2 hb) hlt
    rw [lehmerR_lehmerY] at this; linarith
  · rw [← heq, lehmerR_lehmerY] at h; exact lt_irrefl _ h

lemma lehmerY_bounds : 2.0264 < lehmerY ∧ lehmerY < 2.02642 :=
  ⟨lt_lehmerY_of (by norm_num) (by unfold lehmerR; norm_num),
    lehmerY_lt_of (by norm_num) (by unfold lehmerR; norm_num)⟩

/-- **Lehmer's number** `λ_L ≈ 1.1762808`: the root `> 1` of `x + x⁻¹ = y_L`. -/
noncomputable def lehmer : ℝ := (lehmerY + Real.sqrt (lehmerY ^ 2 - 4)) / 2

lemma lehmer_add_inv : lehmer + lehmer⁻¹ = lehmerY := by
  have hy := two_lt_lehmerY
  set s := Real.sqrt (lehmerY ^ 2 - 4) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = lehmerY ^ 2 - 4 := Real.mul_self_sqrt (by nlinarith)
  have hpos : 0 < lehmerY + s := by linarith
  unfold lehmer
  rw [← hs]
  field_simp
  nlinarith

lemma one_lt_lehmer : 1 < lehmer := by
  have hy := two_lt_lehmerY
  have hs : 0 < Real.sqrt (lehmerY ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  unfold lehmer; linarith

lemma lehmer_pos : 0 < lehmer := by linarith [one_lt_lehmer]

/-- `L(λ_L) = 0`. -/
theorem lehmerPoly_lehmer : lehmerPoly lehmer = 0 := by
  rw [lehmerPoly_eq _ lehmer_pos.ne', lehmer_add_inv, lehmerR_lehmerY, mul_zero]

lemma add_inv_strictMonoOn : StrictMonoOn (fun x : ℝ => x + x⁻¹) (Set.Ici 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have : x + x⁻¹ - (y + y⁻¹) = (x - y) * (x * y - 1) / (x * y) := by field_simp; ring
  have h2 : (x - y) * (x * y - 1) / (x * y) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by nlinarith)) (by positivity)
  linarith

/-- **Uniqueness**: `λ_L` is the only root `> 1` of Lehmer's polynomial. -/
theorem lehmer_unique {x : ℝ} (hx : 1 < x) (h0 : lehmerPoly x = 0) : x = lehmer := by
  have hx0 : 0 < x := by linarith
  rw [lehmerPoly_eq _ hx0.ne'] at h0
  have hR : lehmerR (x + x⁻¹) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (pow_ne_zero _ hx0.ne')
    · exact h
  have h2 : 2 < x + x⁻¹ := by
    have := add_inv_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
    norm_num at this; linarith
  have hy := lehmerY_unique h2 hR
  rw [← lehmer_add_inv] at hy
  exact add_inv_strictMonoOn.injOn (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 one_lt_lehmer.le) hy

lemma lehmer_bounds : 1.1762 < lehmer ∧ lehmer < 1.1763 := by
  obtain ⟨h1, h2⟩ := lehmerY_bounds
  have hm := add_inv_strictMonoOn
  constructor
  · by_contra hc
    push Not at hc
    have := hm.monotoneOn (Set.mem_Ici.2 one_lt_lehmer.le) (Set.mem_Ici.2 (by norm_num)) hc
    simp only at this
    rw [lehmer_add_inv] at this
    norm_num at this; linarith
  · by_contra hc
    push Not at hc
    have := hm.monotoneOn (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 one_lt_lehmer.le) hc
    simp only at this
    rw [lehmer_add_inv] at this
    norm_num at this; linarith

/-- `α_L = √(y_L + 2) ≈ 2.0065936`, the Perron root of `E₁₀ = T(1,2,6)`. -/
noncomputable def lehmerAlpha : ℝ := Real.sqrt (lehmerY + 2)

lemma lehmerAlpha_sq : lehmerAlpha ^ 2 = lehmerY + 2 :=
  Real.sq_sqrt (by linarith [two_lt_lehmerY])

lemma two_lt_lehmerAlpha : 2 < lehmerAlpha := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [two_lt_lehmerY])

lemma lehmerAlpha_le : lehmerAlpha ≤ 2 + 1 / 100 := by
  rw [show (2 : ℝ) + 1 / 100 = Real.sqrt ((2 + 1 / 100) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith [lehmerY_bounds.2])

/-- `R(α_L² − 2) = 0`: the eigen-equation of `E₁₀`. -/
lemma lehmerR_alpha : lehmerR (lehmerAlpha ^ 2 - 2) = 0 := by
  rw [lehmerAlpha_sq, add_sub_cancel_right, lehmerR_lehmerY]

/-- `α_L² λ_L = (λ_L + 1)²` (McMullen (5.1): `2 + λ + λ⁻¹ = α²`). -/
lemma lehmerAlpha_sq_mul : lehmerAlpha ^ 2 * lehmer = (lehmer + 1) ^ 2 := by
  rw [lehmerAlpha_sq, ← lehmer_add_inv]
  field_simp [lehmer_pos.ne']
  ring

end McMullen

end QuiverMutation
