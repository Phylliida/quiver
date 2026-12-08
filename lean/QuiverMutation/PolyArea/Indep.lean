import QuiverMutation.PolyArea.Basic

/-!
# The area form depends only on the determinant matrix

Source: `prover-logs/improved-gadget-3.txt` §2 ("Any two planar realizations of the same rank-two
matrix differ by an element of `SL₂(ℝ)` … choosing a different starting point in the cyclic order also
leaves the expression unchanged").

`polyA_indep`: if `z` and `w` have the same determinant matrix, then `polyA w u = polyA z u` for every
kernel vector `u`. Proof: rotate both so that a vector `z_p` with `det(z_p, z_q) ≠ 0` lies on the
positive real axis (`polyA_rot`); the two rotated configurations then differ by an upper triangular map
with positive diagonal and determinant one, which preserves sectors and determinants (`polyA_map`).
-/

namespace QuiverMutation.PolyArea

open Complex Finset

variable {ι : Type*} [Fintype ι]

/-- The unit complex number rotating `p` onto the nonnegative real axis. -/
noncomputable def toPosReal (p : ℂ) : ℂ := (starRingEnd ℂ p) / (‖p‖ : ℂ)

lemma norm_toPosReal {p : ℂ} (hp : p ≠ 0) : ‖toPosReal p‖ = 1 := by
  unfold toPosReal
  rw [norm_div, Complex.norm_conj]
  simp [norm_ne_zero_iff.mpr hp]

lemma toPosReal_mul {p : ℂ} (hp : p ≠ 0) : toPosReal p * p = (‖p‖ : ℂ) := by
  unfold toPosReal
  have h : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp
  rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff h]
  ring

/-- A sector criterion: positive rescaling of `im`, and of `re` on the real axis. -/
lemma sec_eq_of_scale (x y : ℂ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (him : y.im = s * x.im)
    (hre : x.im = 0 → y.re = t * x.re) : sec y = sec x := by
  unfold sec
  rcases lt_trichotomy x.im 0 with h | h | h
  · have : y.im < 0 := by rw [him]; exact mul_neg_of_pos_of_neg hs h
    simp [h, this]
  · have hy : y.im = 0 := by rw [him, h, mul_zero]
    have hr := hre h
    by_cases h0 : 0 ≤ x.re
    · have : 0 ≤ y.re := by rw [hr]; positivity
      simp [h, hy, h0, this]
    · have : ¬ 0 ≤ y.re := by
        rw [hr]; push Not at h0 ⊢; exact mul_neg_of_pos_of_neg ht h0
      simp [h, hy, h0, this]
  · have : 0 < y.im := by rw [him]; positivity
    simp [not_lt.mpr h.le, h.ne', not_lt.mpr this.le, this.ne']

lemma pdet_comb (α β γ δ : ℝ) (W1 W2 : ℂ) :
    pdet ((α : ℂ) * W1 + (β : ℂ) * W2) ((γ : ℂ) * W1 + (δ : ℂ) * W2) =
      (α * δ - β * γ) * pdet W1 W2 := by
  simp only [pdet, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

lemma pdet_plucker (x y a c : ℂ) :
    pdet x c * pdet a y - pdet a x * pdet y c = pdet a c * pdet x y := by
  unfold pdet; ring

lemma isKerZ_congr {z w : ι → ℂ} (hzw : ∀ i j, pdet (w i) (w j) = pdet (z i) (z j)) (u : ι → ℝ) :
    IsKerZ w u ↔ IsKerZ z u := by
  unfold IsKerZ; simp_rw [hzw]

/-- **Realization independence.** On kernel vectors, `polyA` depends only on the determinant matrix
`det(z_i, z_j)`, not on the planar realization `z`. -/
theorem polyA_indep (z w : ι → ℂ) (hzw : ∀ i j, pdet (w i) (w j) = pdet (z i) (z j))
    (u : ι → ℝ) (hu : IsKerZ z u) : polyA w u = polyA z u := by
  by_cases hall : ∀ i j, pdet (z i) (z j) = 0
  · unfold polyA polyAbil
    simp [hzw, hall]
  push Not at hall
  obtain ⟨p, q, hb⟩ := hall
  set b := pdet (z p) (z q) with hbdef
  have hzp : z p ≠ 0 := ne_zero_left_of_pdet_ne hb
  have hwp : w p ≠ 0 := ne_zero_left_of_pdet_ne (by rw [hzw]; exact hb)
  set c0 := toPosReal (z p)
  set c1 := toPosReal (w p)
  have hc0 : ‖c0‖ = 1 := norm_toPosReal hzp
  have hc1 : ‖c1‖ = 1 := norm_toPosReal hwp
  have huw : IsKerZ w u := (isKerZ_congr hzw u).mpr hu
  rw [← polyA_rot z c0 hc0 u hu, ← polyA_rot w c1 hc1 u huw]
  set z' : ι → ℂ := fun l => c0 * z l with hz'
  set w' : ι → ℂ := fun l => c1 * w l with hw'
  have dz : ∀ i j, pdet (z' i) (z' j) = pdet (z i) (z j) := fun i j =>
    pdet_mul_mul_of_norm c0 _ _ hc0
  have dw : ∀ i j, pdet (w' i) (w' j) = pdet (z i) (z j) := fun i j => by
    rw [hw']; simp only; rw [pdet_mul_mul_of_norm c1 _ _ hc1, hzw]
  -- positions of the rotated base vectors
  set P := ‖z p‖ with hP
  set P' := ‖w p‖ with hP'
  have hPpos : 0 < P := norm_pos_iff.mpr hzp
  have hP'pos : 0 < P' := norm_pos_iff.mpr hwp
  have ezp : z' p = (P : ℂ) := toPosReal_mul hzp
  have ewp : w' p = (P' : ℂ) := toPosReal_mul hwp
  have hbz : b = P * (z' q).im := by
    rw [hbdef, ← dz p q, ezp]; simp [pdet]
  have hbw : b = P' * (w' q).im := by
    rw [hbdef, ← dw p q, ewp]; simp [pdet]
  -- the comparison map
  let h : ℂ → ℂ := fun x =>
    ((pdet x (z' q) / b : ℝ) : ℂ) * w' p + ((pdet (z' p) x / b : ℝ) : ℂ) * w' q
  have hw'eq : w' = fun l => h (z' l) := by
    funext l
    have hbw' : pdet (w' p) (w' q) ≠ 0 := by rw [dw]; exact hb
    rw [cramer (w' p) (w' q) (w' l) hbw']
    simp only [h, dw, dz]
    rw [← hbdef]
  rw [hw'eq]
  apply polyA_map
  · intro x
    apply sec_eq_of_scale x (h x) (P / P') (P' / P) (by positivity) (by positivity)
    · simp only [h, Complex.add_im, Complex.im_ofReal_mul, ewp, Complex.ofReal_im, mul_zero,
        zero_add]
      rw [ezp]
      simp only [pdet, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp
      rw [hbw]; ring
    · intro hx
      simp only [h, Complex.add_re, Complex.re_ofReal_mul, ewp, Complex.ofReal_re]
      rw [ezp]
      simp only [pdet, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hx, mul_zero,
        zero_div, zero_mul, add_zero]
      field_simp
      rw [hbz]; ring
  · intro x y
    simp only [h]
    rw [pdet_comb]
    have hb' : pdet (w' p) (w' q) = b := by rw [dw]
    have hb'' : pdet (z' p) (z' q) = b := by rw [dz]
    rw [hb']
    have key := pdet_plucker x y (z' p) (z' q)
    rw [hb''] at key
    field_simp
    linear_combination key

theorem polyQ_indep (z w : ι → ℂ) (hzw : ∀ i j, pdet (w i) (w j) = pdet (z i) (z j))
    (u : ι → ℝ) (hu : IsKerZ z u) : polyQ w u = polyQ z u := by
  unfold polyQ; rw [polyA_indep z w hzw u hu]

end QuiverMutation.PolyArea
