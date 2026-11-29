import Mathlib

/-!
# Isolating the dominant root without Sturm sequences (prover round 13, R13.1)

* `coeff_pos_of_re_neg`: a real monic polynomial whose complex roots all have negative real part has all
  coefficients (up to its degree) positive. Peel off a real root `X + r` or a conjugate pair
  `X² + 2αX + |z|²`, both with positive coefficients; products keep positivity (`coeff_pos_mul`).
* `dominance_test`: let `f` be real monic with a real root `ρ` such that every complex root `μ` has
  `Re μ ≤ ρ`. Then for real `a`: every coefficient of `f(a + X)` is positive iff `a > ρ`.

So `ρ` can be bracketed by bisection with exact rational tests, and the predicate never picks a different
root.
-/

namespace QuiverMutation

namespace Exact

open Polynomial

/-- All coefficients up to the degree are positive. -/
def CoeffPos (p : ℝ[X]) : Prop := ∀ k ≤ p.natDegree, 0 < p.coeff k

lemma coeff_pos_mul {p q : ℝ[X]} (hp : CoeffPos p) (hq : CoeffPos q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    CoeffPos (p * q) := by
  intro k hk
  rw [natDegree_mul hp0 hq0] at hk
  rw [coeff_mul]
  have hnn : ∀ x ∈ Finset.antidiagonal k, 0 ≤ p.coeff x.1 * q.coeff x.2 := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h1 : 0 ≤ p.coeff x.1 := by
      by_cases h : x.1 ≤ p.natDegree
      · exact (hp _ h).le
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have h2 : 0 ≤ q.coeff x.2 := by
      by_cases h : x.2 ≤ q.natDegree
      · exact (hq _ h).le
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact mul_nonneg h1 h2
  set i := min k p.natDegree
  have hmem : (i, k - i) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]; omega
  have hpos : 0 < p.coeff i * q.coeff (k - i) :=
    mul_pos (hp _ (min_le_right _ _)) (hq _ (by omega))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)

lemma coeffPos_one : CoeffPos (1 : ℝ[X]) := by
  intro k hk; simp at hk; subst hk; simp

/-- **Positive coefficients from roots in the left half-plane.** -/
theorem coeff_pos_of_re_neg : ∀ (m : ℕ) (p : ℝ[X]), p.natDegree = m → p.Monic →
    (∀ z : ℂ, aeval z p = 0 → z.re < 0) → CoeffPos p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hdeg hmon hroots
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm] at hdeg
    rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]; exact coeffPos_one
  -- a complex root
  have hdegC : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map, degree_eq_natDegree hmon.ne_zero]; exact_mod_cast hdeg ▸ hm
  obtain ⟨z, hz⟩ := Complex.exists_root hdegC
  have hz' : aeval z p = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
  have hzre := hroots z hz'
  by_cases him : z.im = 0
  · -- a real root `r = Re z < 0`
    set r := z.re
    have hzr : z = (r : ℂ) := Complex.ext (by simp [r]) (by simp [him])
    have hr : p.IsRoot r := by
      rw [hzr] at hz'
      have e : aeval (algebraMap ℝ ℂ r) p = algebraMap ℝ ℂ (aeval r p) := aeval_algebraMap_apply ℂ r p
      have e2 : (algebraMap ℝ ℂ r) = (r : ℂ) := rfl
      rw [e2, hz'] at e
      have : aeval r p = 0 := by
        have h0 : algebraMap ℝ ℂ (aeval r p) = algebraMap ℝ ℂ 0 := by rw [← e, map_zero]
        exact (algebraMap ℝ ℂ).injective h0
      rw [Polynomial.coe_aeval_eq_eval] at this; exact this
    set q := p /ₘ (X - C r)
    have hpq : p = (X - C r) * q := (mul_divByMonic_eq_iff_isRoot.2 hr).symm
    have hqmon : q.Monic := (monic_X_sub_C r).of_mul_monic_left (hpq ▸ hmon)
    have hqdeg : q.natDegree = m - 1 := by
      have := congrArg natDegree hpq
      rw [natDegree_mul (monic_X_sub_C r).ne_zero hqmon.ne_zero, natDegree_X_sub_C] at this
      omega
    have hq := ih (m - 1) (by omega) q hqdeg hqmon (fun w hw => hroots w (by
      rw [hpq, map_mul, hw, mul_zero]))
    rw [hpq]
    refine coeff_pos_mul ?_ hq (monic_X_sub_C r).ne_zero hqmon.ne_zero
    intro k hk
    rw [natDegree_X_sub_C] at hk
    interval_cases k
    · simp; linarith
    · simp
  · -- a conjugate pair: `X² - 2 Re z X + |z|²`
    set Qd : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) with hQd
    have hQmap : Qd.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
      simp only [hQd, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, map_C]
      ext k
      simp only [coeff_add, coeff_sub, coeff_mul_X, coeff_C_mul, coeff_X_pow, coeff_C]
      rw [show (X - C z) * (X - C (starRingEnd ℂ z)) =
          X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) by
        simp only [map_add, map_mul]; ring]
      simp only [coeff_add, coeff_sub, coeff_mul_X, coeff_C_mul, coeff_X_pow, coeff_C]
      rw [Complex.add_conj, Complex.mul_conj]
      simp [Algebra.algebraMap_eq_smul_one]
    have hQmon : Qd.Monic := by
      have : Qd.natDegree = 2 := by
        rw [hQd]; compute_degree!
      rw [Monic, leadingCoeff, this, hQd]; simp
    have hdvdC : Qd.map (algebraMap ℝ ℂ) ∣ p.map (algebraMap ℝ ℂ) := by
      rw [hQmap]
      have h1 : (X - C z) ∣ p.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.2 hz
      have hzc : (p.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
        have : aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
          simp only [aeval_eq_sum_range, map_sum, Complex.real_smul, map_mul, map_pow,
            Complex.conj_ofReal]
        rw [IsRoot, eval_map_algebraMap, this, hz', map_zero]
      have hne : z ≠ starRingEnd ℂ z := by
        intro h; apply him
        have := congrArg Complex.im h; simp at this; linarith
      exact IsCoprime.mul_dvd (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit) h1
        (dvd_iff_isRoot.2 hzc)
    have hdvd : Qd ∣ p := (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective hQmon).1 hdvdC
    obtain ⟨q, hpq⟩ := hdvd
    have hqmon : q.Monic := hQmon.of_mul_monic_left (hpq ▸ hmon)
    have hQdeg : Qd.natDegree = 2 := by rw [hQd]; compute_degree!
    have hqdeg : q.natDegree = m - 2 := by
      have := congrArg natDegree hpq
      rw [natDegree_mul hQmon.ne_zero hqmon.ne_zero, hQdeg] at this
      omega
    have hq := ih (m - 2) (by omega) q hqdeg hqmon (fun w hw => hroots w (by
      rw [hpq, map_mul, hw, mul_zero]))
    rw [hpq]
    refine coeff_pos_mul ?_ hq hQmon.ne_zero hqmon.ne_zero
    intro k hk
    rw [hQdeg] at hk
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 (fun h => him (by simp [h]))
    interval_cases k <;> simp [hQd, coeff_X, coeff_C, coeff_X_pow] <;>
      first | linarith | (intro h; apply him; simp [h])

/-- A polynomial with positive coefficients is positive on `[0, ∞)`. -/
lemma eval_pos_of_coeffPos {g : ℝ[X]} (hg : CoeffPos g) {x : ℝ} (hx : 0 ≤ x) : 0 < g.eval x := by
  rw [eval_eq_sum_range]
  have h0 : 0 < g.coeff 0 * x ^ 0 := by simp; exact hg 0 (Nat.zero_le _)
  refine lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i => g.coeff i * x ^ i) (fun i hi => ?_)
    (Finset.mem_range.2 (Nat.succ_pos _)))
  simp only [Finset.mem_range] at hi
  exact mul_nonneg (hg i (by omega)).le (pow_nonneg hx i)

/-- **The dominance test** (R13.1). Let `f` be real monic with a real root `ρ` such that every complex root
`μ` has `Re μ ≤ ρ`. Then all coefficients of `f(a + X)` are positive iff `ρ < a`. -/
theorem dominance_test {f : ℝ[X]} (hf : f.Monic) {ρ : ℝ} (hρ : f.IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ f = 0 → μ.re ≤ ρ) (a : ℝ) :
    CoeffPos (f.comp (C a + X)) ↔ ρ < a := by
  have hq : (C a + X : ℝ[X]).Monic := by
    rw [add_comm]; exact monic_X_add_C a
  have hqdeg : (C a + X : ℝ[X]).natDegree = 1 := by
    rw [add_comm]; exact natDegree_X_add_C a
  constructor
  · intro hg
    by_contra hle; push Not at hle
    have h := eval_pos_of_coeffPos hg (show 0 ≤ ρ - a by linarith)
    rw [eval_comp] at h
    simp only [eval_add, eval_C, eval_X, show a + (ρ - a) = ρ by ring] at h
    rw [hρ.eq_zero] at h
    exact lt_irrefl 0 h
  · intro hlt
    refine coeff_pos_of_re_neg _ _ rfl (hf.comp hq (by rw [hqdeg]; norm_num)) fun z hz => ?_
    rw [aeval_comp] at hz
    have h := hdom _ hz
    simp only [map_add, aeval_C, aeval_X, Complex.add_re] at h
    have : (algebraMap ℝ ℂ a).re = a := by simp
    rw [this] at h
    linarith

end Exact

end QuiverMutation
