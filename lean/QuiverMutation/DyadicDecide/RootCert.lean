import QuiverMutation.DyadicDecide.Exact

/-!
# Completeness of the root certificate (DYAD2)

At an order carrying a frame of a connected wild acyclic quiver (the hypotheses of `seed_oracle_inputs`), the root
certificate `rootCert U` of `exactOrder` passes:
* the bracket `[lo, hi]` of `ρ` has width `w = S/2^k` (`Exact.bracket_spec`), `a = lo − w`, so `ρ − a ∈ [w, 2w]`;
* `ρ − 1 ≥ (2S)^{-(n-1)}` (Liouville, `Exact.liouville_t` with `G = X − 1`), so `a ≥ 1`;
* `f'(ρ) ≥ Lf > 0` (simple root; positive because all coefficients of `f(x + X)` are positive for `x > ρ`,
  `Exact.dominance_test`; Liouville for the size) and `f'` is `C`-Lipschitz on `[0, S]` (`Exact.eval_sub_le`), so
  `f < 0` on `[ρ − Lf/C, ρ)` by the mean value theorem, in particular `f(a) < 0`;
* `f(hi) > 0` (constant coefficient of `f(hi + X)`, `dominance_test`).
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

/-! ### The derivative of a coefficient list -/

lemma getD_derivL (f : List ℤ) (k : ℕ) :
    (derivL f).getD k 0 = ((k + 1 : ℕ) : ℤ) * f.getD (k + 1) 0 := by
  unfold derivL
  by_cases hk : k < f.length - 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    rw [List.getD_eq_default _ _ (by omega), mul_zero]

lemma toPoly_derivL (f : List ℤ) : LP.toPoly (derivL f) = derivative (LP.toPoly f) := by
  ext k
  rw [LP.coeff_toPoly, coeff_derivative, LP.coeff_toPoly, getD_derivL]
  push_cast; ring

lemma realPoly_derivL (f : List ℤ) : Exact.realPoly (derivL f) = derivative (Exact.realPoly f) := by
  rw [Exact.realPoly, Exact.realPoly, toPoly_derivL, derivative_map]

/-! ### Negativity just below a simple root -/

/-- **Mean value step**: if `F(ρ) = 0`, `F'(ρ) ≥ Lf > 0` and `F'` is `C`-Lipschitz on `[a, ρ]` with
`C (ρ − a) < Lf`, then `F(a) < 0`. -/
lemma eval_neg_below {F : ℝ[X]} {ρ a C Lf : ℝ} (hroot : F.eval ρ = 0) (hd : Lf ≤ F.derivative.eval ρ)
    (hlip : ∀ x ∈ Set.Icc a ρ, |F.derivative.eval x - F.derivative.eval ρ| ≤ C * |x - ρ|)
    (haρ : a < ρ) (hsmall : C * (ρ - a) < Lf) : F.eval a < 0 := by
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (fun x => F.eval x) haρ F.continuousOn F.differentiableOn
  rw [Polynomial.deriv, hroot] at hξd
  have hl := hlip ξ ⟨hξ.1.le, hξ.2.le⟩
  have habs : |ξ - ρ| = ρ - ξ := by rw [abs_sub_comm, abs_of_pos (by linarith [hξ.2])]
  rw [habs] at hl
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have : 0 ≤ C * (ρ - ξ) := (abs_nonneg _).trans hl
    nlinarith [hξ.2]
  have hpos : 0 < F.derivative.eval ξ := by
    have h1 := (abs_le.1 hl).1
    have h2 : C * (ρ - ξ) ≤ C * (ρ - a) := mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hC
    linarith
  rw [hξd] at hpos
  have hρa : 0 < ρ - a := by linarith
  have := (div_pos_iff.1 hpos)
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
  · linarith
  · linarith

end QuiverMutation.Dyadic
