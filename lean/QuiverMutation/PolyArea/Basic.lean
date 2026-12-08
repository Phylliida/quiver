import Mathlib

/-!
# Polygon-area invariant: planar configurations and the angular order

Wiki `INVARIANTS.md` row B4; source: `prover-logs/improved-gadget-3.txt` §1–2 (lines 9011–9122),
`docs/kernel-descent/FLAT-DECIDABILITY.md`, `docs/kernel-descent/polygon_check.py`.

A configuration is a map `z : ι → ℂ` (planar vectors; `ℂ ≅ ℝ²`). Its determinant matrix is
`pdet (z i) (z j) = det(z_i, z_j)`. The **angular order** is the order of the arguments
`Complex.arg (z i) ∈ (-π, π]` (exactly `atan2` as in `polygon_check.py`). For a real vector `u`,
* `polyA z u = ∑_{arg z_i < arg z_j} det(z_i, z_j) u_i u_j` (twice the signed polygon area),
* `polyQ z u = ∑ u_i² − polyA z u`.

Main results of this file:
* `arg_lt_iff_sec` — a combinatorial description of the angular order (sector + determinant sign);
* `polyA_potential` — changing the order indicator by a potential does not change `polyA` on kernel
  vectors (the "cut independence" principle);
* `polyA_rot` — invariance under rotations `z ↦ c z`, `‖c‖ = 1`, for kernel vectors;
* `polyA_map` — invariance under maps preserving sectors and determinants (e.g. upper triangular
  maps with positive diagonal);
* `polyA_indep` — `polyA` on kernel vectors depends only on the determinant matrix.
-/

namespace QuiverMutation.PolyArea

open Complex Finset

/-- The planar determinant `det(z, w) = z.re * w.im - z.im * w.re`. -/
def pdet (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

@[simp] lemma pdet_self (z : ℂ) : pdet z z = 0 := by unfold pdet; ring

lemma pdet_swap (z w : ℂ) : pdet w z = -pdet z w := by unfold pdet; ring

@[simp] lemma pdet_zero_left (w : ℂ) : pdet 0 w = 0 := by simp [pdet]
@[simp] lemma pdet_zero_right (z : ℂ) : pdet z 0 = 0 := by simp [pdet]

lemma pdet_add_left (x y w : ℂ) : pdet (x + y) w = pdet x w + pdet y w := by
  simp [pdet]; ring
lemma pdet_add_right (z x y : ℂ) : pdet z (x + y) = pdet z x + pdet z y := by
  simp [pdet]; ring
lemma pdet_sub_left (x y w : ℂ) : pdet (x - y) w = pdet x w - pdet y w := by
  simp [pdet]; ring
lemma pdet_sub_right (z x y : ℂ) : pdet z (x - y) = pdet z x - pdet z y := by
  simp [pdet]; ring
@[simp] lemma pdet_neg_left (x w : ℂ) : pdet (-x) w = -pdet x w := by simp [pdet]; ring
@[simp] lemma pdet_neg_right (z x : ℂ) : pdet z (-x) = -pdet z x := by simp [pdet]; ring
lemma pdet_ofReal_mul_left (r : ℝ) (x w : ℂ) : pdet ((r : ℂ) * x) w = r * pdet x w := by
  simp [pdet]; ring
lemma pdet_ofReal_mul_right (r : ℝ) (z x : ℂ) : pdet z ((r : ℂ) * x) = r * pdet z x := by
  simp [pdet]; ring

lemma pdet_mul_mul (c z w : ℂ) : pdet (c * z) (c * w) = Complex.normSq c * pdet z w := by
  simp [pdet, Complex.normSq_apply]; ring

lemma pdet_mul_mul_of_norm (c z w : ℂ) (hc : ‖c‖ = 1) : pdet (c * z) (c * w) = pdet z w := by
  rw [pdet_mul_mul, Complex.normSq_eq_norm_sq, hc]; simp

/-- Two-dimensional Cramer rule. -/
lemma cramer (a c x : ℂ) (h : pdet a c ≠ 0) :
    x = ((pdet x c / pdet a c : ℝ) : ℂ) * a + ((pdet a x / pdet a c : ℝ) : ℂ) * c := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    field_simp; unfold pdet; ring
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    field_simp; unfold pdet; ring

/-- Three planar vectors satisfy `det(b,c) a + det(c,a) b + det(a,b) c = 0`. -/
lemma three_term (a b c : ℂ) :
    ((pdet b c : ℝ) : ℂ) * a + ((pdet c a : ℝ) : ℂ) * b + ((pdet a b : ℝ) : ℂ) * c = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re]; unfold pdet; ring
  · simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im]; unfold pdet; ring

/-! ### Determinant and arguments -/

/-- `det(z, w) = ‖z‖ ‖w‖ sin(arg w − arg z)`. -/
lemma pdet_eq_norm_sin (z w : ℂ) :
    pdet z w = ‖z‖ * ‖w‖ * Real.sin (arg w - arg z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [Real.sin_sub, sin_arg, sin_arg, cos_arg hz, cos_arg hw]
  unfold pdet; field_simp

lemma pdet_eq_zero_of_arg_eq {z w : ℂ} (h : arg z = arg w) : pdet z w = 0 := by
  rw [pdet_eq_norm_sin, h, sub_self, Real.sin_zero, mul_zero]

lemma arg_ne_of_pdet_ne {z w : ℂ} (h : pdet z w ≠ 0) : arg z ≠ arg w :=
  fun h' => h (pdet_eq_zero_of_arg_eq h')

lemma ne_zero_left_of_pdet_ne {z w : ℂ} (h : pdet z w ≠ 0) : z ≠ 0 := by
  rintro rfl; simp at h

lemma ne_zero_right_of_pdet_ne {z w : ℂ} (h : pdet z w ≠ 0) : w ≠ 0 := by
  rintro rfl; simp at h

/-- For nonzero `z, w` with `arg z < arg w`: `det(z,w) > 0` iff the angle gap is `< π`. -/
lemma pdet_pos_of_arg_lt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z < arg w)
    (h' : arg w - arg z < Real.pi) : 0 < pdet z w := by
  rw [pdet_eq_norm_sin]
  have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) h'
  positivity

lemma pdet_nonpos_of_arg_lt {z w : ℂ} (h' : Real.pi ≤ arg w - arg z) : pdet z w ≤ 0 := by
  rw [pdet_eq_norm_sin]
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi w
  have hs : Real.sin (arg w - arg z) ≤ 0 := by
    have e : Real.sin (arg w - arg z) = Real.sin (arg w - arg z - 2 * Real.pi) := by
      rw [Real.sin_sub_two_pi]
    rw [e]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith
  have := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  nlinarith

lemma pdet_neg_of_arg_lt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h' : Real.pi < arg w - arg z) :
    pdet z w < 0 := by
  rw [pdet_eq_norm_sin]
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi w
  have hs : Real.sin (arg w - arg z) < 0 := by
    have e : Real.sin (arg w - arg z) = Real.sin (arg w - arg z - 2 * Real.pi) := by
      rw [Real.sin_sub_two_pi]
    rw [e]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith
  have := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  nlinarith

/-- If `arg z < arg w` and `det(z,w) > 0` then the gap is `< π`. -/
lemma arg_gap_lt_pi_of_pdet_pos {z w : ℂ} (hp : 0 < pdet z w) : arg w - arg z < Real.pi := by
  by_contra h; push Not at h
  exact absurd (pdet_nonpos_of_arg_lt h) (not_le.mpr hp)

/-! ### Sectors -/

/-- The four sectors: `0` open lower half-plane, `1` nonnegative real axis (including `0`),
`2` open upper half-plane, `3` negative real axis. The angular order lists them in this order. -/
noncomputable def sec (z : ℂ) : ℕ :=
  if z.im < 0 then 0 else if z.im = 0 then (if 0 ≤ z.re then 1 else 3) else 2

lemma sec_cases (z : ℂ) :
    (sec z = 0 ∧ z.im < 0 ∧ -Real.pi < arg z ∧ arg z < 0) ∨
    (sec z = 1 ∧ z.im = 0 ∧ 0 ≤ z.re ∧ arg z = 0) ∨
    (sec z = 2 ∧ 0 < z.im ∧ 0 < arg z ∧ arg z < Real.pi) ∨
    (sec z = 3 ∧ z.im = 0 ∧ z.re < 0 ∧ arg z = Real.pi) := by
  unfold sec
  rcases lt_trichotomy z.im 0 with h | h | h
  · left; refine ⟨by simp [h], h, neg_pi_lt_arg z, arg_neg_iff.mpr h⟩
  · rcases le_or_gt 0 z.re with h' | h'
    · right; left; refine ⟨by simp [h, h'], h, h', arg_eq_zero_iff.mpr ⟨h', h⟩⟩
    · right; right; right
      refine ⟨by simp [h, not_le.mpr h'], h, h', arg_eq_pi_iff.mpr ⟨h', h⟩⟩
  · right; right; left
    refine ⟨by simp [not_lt.mpr h.le, h.ne'], h, ?_, ?_⟩
    · rcases (arg_nonneg_iff.mpr h.le).lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (arg_eq_zero_iff.mp h1.symm).2 h.ne'
    · exact arg_lt_pi_iff.mpr (Or.inr h.ne')

/-- Within an open half-plane (`0 < im` for both, or `im < 0` for both), the angular order is the
sign of the determinant. -/
lemma arg_lt_iff_pdet_of_same_half {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hz1 : -Real.pi < arg z) (hw1 : -Real.pi < arg w) (hzw : arg z - arg w < Real.pi)
    (hwz : arg w - arg z < Real.pi) : arg z < arg w ↔ 0 < pdet z w := by
  constructor
  · intro h; exact pdet_pos_of_arg_lt hz hw h hwz
  · intro hp
    by_contra h; push Not at h
    rcases h.lt_or_eq with h | h
    · have := pdet_pos_of_arg_lt hw hz h hzw
      rw [pdet_swap] at this; linarith
    · rw [pdet_eq_zero_of_arg_eq h.symm] at hp; exact lt_irrefl _ hp

/-- **Combinatorial description of the angular order**: `arg z < arg w` iff `z` lies in an earlier
sector, or both lie in the same open half-plane and `det(z, w) > 0`. -/
theorem arg_lt_iff_sec (z w : ℂ) :
    arg z < arg w ↔ sec z < sec w ∨ (sec z = sec w ∧ (sec z = 0 ∨ sec z = 2) ∧ 0 < pdet z w) := by
  have hpi := Real.pi_pos
  rcases sec_cases z with ⟨hs, hi, ha1, ha2⟩ | ⟨hs, hi, hr, ha⟩ | ⟨hs, hi, ha1, ha2⟩ |
    ⟨hs, hi, hr, ha⟩ <;>
  rcases sec_cases w with ⟨hs', hi', hb1, hb2⟩ | ⟨hs', hi', hr', hb⟩ | ⟨hs', hi', hb1, hb2⟩ |
    ⟨hs', hi', hr', hb⟩ <;>
  simp only [hs, hs'] <;> norm_num <;> try linarith
  · -- both lower
    have hz : z ≠ 0 := fun h => by simp [h] at hi
    have hw : w ≠ 0 := fun h => by simp [h] at hi'
    exact arg_lt_iff_pdet_of_same_half hz hw ha1 hb1 (by linarith) (by linarith)
  · -- both upper
    have hz : z ≠ 0 := fun h => by simp [h] at hi
    have hw : w ≠ 0 := fun h => by simp [h] at hi'
    exact arg_lt_iff_pdet_of_same_half hz hw (by linarith) (by linarith) (by linarith)
      (by linarith)

/-! ### The quadratic forms -/

variable {ι : Type*} [Fintype ι]

/-- The angular order indicator `[arg z_i < arg z_j]`. -/
noncomputable def ang (z : ι → ℂ) (i j : ι) : ℝ := if arg (z i) < arg (z j) then 1 else 0

/-- The bilinear "area" form `∑_{i,j} [arg z_i < arg z_j] det(z_i, z_j) x_i y_j`. -/
noncomputable def polyAbil (z : ι → ℂ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ang z i j * pdet (z i) (z j) * x i * y j

/-- `A(u) = ∑_{i ≺ j} det(z_i, z_j) u_i u_j`, `≺` the angular order (twice the signed polygon area). -/
noncomputable def polyA (z : ι → ℂ) (u : ι → ℝ) : ℝ := polyAbil z u u

/-- The polygon-area quadratic form `Q(u) = ∑ u_i² − A(u)`. -/
noncomputable def polyQ (z : ι → ℂ) (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2 - polyA z u

/-- Kernel vectors of the determinant matrix: `∑_j det(z_i, z_j) u_j = 0` for all `i`. -/
def IsKerZ (z : ι → ℂ) (u : ι → ℝ) : Prop := ∀ i, ∑ j, pdet (z i) (z j) * u j = 0

lemma polyA_def (z : ι → ℂ) (u : ι → ℝ) :
    polyA z u = ∑ i, ∑ j, ang z i j * pdet (z i) (z j) * u i * u j := rfl

/-- **Potential principle.** If two order indicators differ by a potential `g i − g j` on every pair
with nonzero determinant, the two area sums agree on kernel vectors. -/
theorem sum_potential (b : ι → ι → ℝ) (hb : ∀ i j, b j i = -b i j) (u : ι → ℝ)
    (hu : ∀ i, ∑ j, b i j * u j = 0) (P P' : ι → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i j, b i j ≠ 0 → P' i j - P i j = g i - g j) :
    ∑ i, ∑ j, P' i j * b i j * u i * u j = ∑ i, ∑ j, P i j * b i j * u i * u j := by
  have key : ∀ i j, P' i j * b i j * u i * u j =
      P i j * b i j * u i * u j + (g i * u i) * (b i j * u j) - (g j * u j) * (b i j * u i) := by
    intro i j
    by_cases hij : b i j = 0
    · simp [hij]
    · have := h i j hij
      have e : P' i j = P i j + (g i - g j) := by linarith
      rw [e]; ring
  simp_rw [key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, g i * u i * (b i j * u j) = 0 := by
    simp_rw [← Finset.mul_sum, hu, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i, ∑ j, g j * u j * (b i j * u i) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, b i j * u i = 0 := by
      intro j
      have e : ∑ i, b i j * u i = -∑ i, b j i * u i := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext i; rw [hb j i]; ring
      rw [e, hu j, neg_zero]
    simp_rw [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]
  rw [h1, h2]; ring

lemma pdet_skew (z : ι → ℂ) : ∀ i j, pdet (z j) (z i) = -pdet (z i) (z j) :=
  fun i j => pdet_swap _ _

/-- Order indicators of a pair with nonzero determinant are complementary. -/
lemma ang_add_ang_of_pdet_ne (z : ι → ℂ) {i j : ι} (h : pdet (z i) (z j) ≠ 0) :
    ang z i j + ang z j i = 1 := by
  have := arg_ne_of_pdet_ne h
  unfold ang
  rcases lt_or_gt_of_ne this with h1 | h1
  · simp [h1, not_lt.mpr h1.le]
  · simp [h1, not_lt.mpr h1.le]

/-! ### Rotations -/

/-- The integer winding correction `arg (c z) = arg c + arg z + 2π k`. -/
lemma exists_arg_mul (c z : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) :
    ∃ k : ℤ, arg (c * z) = arg c + arg z + 2 * Real.pi * k := by
  have := arg_mul_coe_angle hc hz
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by linarith⟩

/-- Rotating all vectors changes the angular order indicator by a potential. -/
lemma ang_rot_potential (z : ι → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ∃ g : ι → ℝ, ∀ i j, pdet (z i) (z j) ≠ 0 →
      ang (fun l => c * z l) i j - ang z i j = g i - g j := by
  classical
  have hk : ∀ l, ∃ k : ℤ, z l ≠ 0 → arg (c * z l) = arg c + arg (z l) + 2 * Real.pi * k := by
    intro l
    by_cases hl : z l = 0
    · exact ⟨0, fun h => absurd hl h⟩
    · obtain ⟨k, hk⟩ := exists_arg_mul c (z l) hc hl
      exact ⟨k, fun _ => hk⟩
  choose k hk using hk
  refine ⟨fun l => -(k l : ℝ), ?_⟩
  intro i j hij
  have hzi := ne_zero_left_of_pdet_ne hij
  have hzj := ne_zero_right_of_pdet_ne hij
  have ei := hk i hzi
  have ej := hk j hzj
  have hne : arg (z i) ≠ arg (z j) := arg_ne_of_pdet_ne hij
  have hne' : arg (c * z i) ≠ arg (c * z j) := by
    apply arg_ne_of_pdet_ne
    rw [pdet_mul_mul]
    exact mul_ne_zero (Complex.normSq_pos.mpr hc).ne' hij
  have b1 := neg_pi_lt_arg (z i); have b2 := arg_le_pi (z i)
  have b3 := neg_pi_lt_arg (z j); have b4 := arg_le_pi (z j)
  have b5 := neg_pi_lt_arg (c * z i); have b6 := arg_le_pi (c * z i)
  have b7 := neg_pi_lt_arg (c * z j); have b8 := arg_le_pi (c * z j)
  have hpi := Real.pi_pos
  -- the integer `m = k j - k i` is `-1`, `0` or `1`
  set m : ℤ := k j - k i with hm
  have hdiff : arg (c * z j) - arg (c * z i) = arg (z j) - arg (z i) + 2 * Real.pi * m := by
    rw [ei, ej, hm]; push_cast; ring
  have hm1 : (m : ℝ) < 2 := by
    by_contra h; push Not at h; nlinarith
  have hm2 : (-2 : ℝ) < m := by
    by_contra h; push Not at h; nlinarith
  have hm1' : m < 2 := by exact_mod_cast hm1
  have hm2' : -2 < m := by exact_mod_cast hm2
  have hgoal : -(k i : ℝ) - -(k j : ℝ) = m := by rw [hm]; push_cast; ring
  rw [hgoal]
  unfold ang
  interval_cases m
  · -- m = -1
    have e : arg (c * z j) - arg (c * z i) = arg (z j) - arg (z i) - 2 * Real.pi := by
      rw [hdiff]; push_cast; ring
    have h1 : arg (z i) < arg (z j) := by linarith
    have h2 : ¬ arg (c * z i) < arg (c * z j) := by linarith
    simp [h1, h2]
  · -- m = 0
    have e : arg (c * z j) - arg (c * z i) = arg (z j) - arg (z i) := by
      rw [hdiff]; push_cast; ring
    by_cases h1 : arg (z i) < arg (z j)
    · have h2 : arg (c * z i) < arg (c * z j) := by linarith
      simp [h1, h2]
    · have h2 : ¬ arg (c * z i) < arg (c * z j) := by intro h; apply h1; linarith
      simp [h1, h2]
  · -- m = 1
    have e : arg (c * z j) - arg (c * z i) = arg (z j) - arg (z i) + 2 * Real.pi := by
      rw [hdiff]; push_cast; ring
    have h1 : ¬ arg (z i) < arg (z j) := by intro h; linarith
    have h2 : arg (c * z i) < arg (c * z j) := by
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact absurd h3 h1
      · linarith
    simp [h1, h2]

/-- **Rotation invariance** of `A` on kernel vectors. -/
theorem polyA_rot (z : ι → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (u : ι → ℝ) (hu : IsKerZ z u) :
    polyA (fun l => c * z l) u = polyA z u := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨g, hg⟩ := ang_rot_potential z c hc0
  unfold polyA polyAbil
  simp_rw [pdet_mul_mul_of_norm c _ _ hc]
  exact sum_potential (fun i j => pdet (z i) (z j)) (pdet_skew z) u hu _ _ g hg

theorem polyQ_rot (z : ι → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (u : ι → ℝ) (hu : IsKerZ z u) :
    polyQ (fun l => c * z l) u = polyQ z u := by
  unfold polyQ; rw [polyA_rot z c hc u hu]

lemma isKerZ_rot (z : ι → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (u : ι → ℝ) :
    IsKerZ (fun l => c * z l) u ↔ IsKerZ z u := by
  unfold IsKerZ; simp_rw [pdet_mul_mul_of_norm c _ _ hc]

/-! ### Sector-preserving maps -/

/-- A map preserving sectors and determinants preserves `A` termwise. -/
theorem polyA_map (z : ι → ℂ) (h : ℂ → ℂ) (hsec : ∀ x, sec (h x) = sec x)
    (hdet : ∀ x y, pdet (h x) (h y) = pdet x y) (u : ι → ℝ) :
    polyA (fun l => h (z l)) u = polyA z u := by
  unfold polyA polyAbil ang
  congr 1; ext i; congr 1; ext j
  simp only [hdet, arg_lt_iff_sec, hsec]

end QuiverMutation.PolyArea
