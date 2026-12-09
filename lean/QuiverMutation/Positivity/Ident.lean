import QuiverMutation.Positivity.FInit

/-!
# Theta series = `F`-polynomials, and positivity of `F`-polynomials

* `gvecL_mutate`: `g^{μ_k B0}_{l;q} = muMut B0 k (g^{B0}_{l;k::q})` (initial-seed mutation of `g`-vectors,
  [FZ IV, Conj 7.12] = [FK, Thm 6.3(e)], via `fuKeller_gvec_mutation` and `FK.hasGVecAt_transp_iff`).
* `thetaF_gvec`: **`thetaF B0 (g_{l;ks}) = F_{l;ks}`** for every skew-symmetric `B0`.
* `Fpoly_nonneg` (**T1**): every `F`-polynomial of a skew-symmetric `B0` has nonnegative coefficients
  [Lee–Schiffler, Ann. Math. 182 (2015), Thm 1.1; GHKK, JAMS 31 (2018), Cor 0.4 / Thm 0.3].
-/

namespace QuiverMutation.Positivity

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ}

/-- The piecewise-linear rule of `FK.gMut` agrees with `muMut`. -/
lemma gMut_eq_muMut (B0 : Mat n) (k : Fin n) (μ : Fin n → ℤ) : FK.gMut B0 k μ = muMut B0 k μ := by
  funext j
  unfold FK.gMut muMut
  by_cases hj : j = k
  · simp [hj]
  · simp only [if_neg hj]
    rcases le_total 0 (μ k) with h1 | h1 <;> rcases le_total 0 (B0 j k) with h2 | h2 <;>
      simp [pos, max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;> ring

/-- **Initial-seed mutation of `g`-vectors.** -/
theorem gvecL_mutate {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (q : List (Fin n)) (l : Fin n) :
    Laurent.gvecL (mutate k B0) q l = muMut B0 k (Laurent.gvecL B0 (k :: q) l) := by
  have hB1 : IsSkew (mutate k B0) := mutate_isSkew hB0
  have hC : IsUnit (seedOf B0 [k]).C.det := FK.cmat_det_isUnit hB0 (rootSC_of_isSkew hB0) [k]
  have hz : IsClusterVar B0 ((clusOf B0 (k :: q)).x l) := ⟨k :: q, l, rfl⟩
  have hgk := fuKeller_gvec_mutation hB0 [] k _ hz _ (Laurent.hasGVecAt_init_gvecL hB0 (k :: q) l)
  obtain ⟨hx, -⟩ := FK.transp_clusOf hB0 [k] hC q
  obtain ⟨h, hh⟩ := hx l
  have hg1 := (FK.hasGVecAt_transp_iff hB0 [k] hC ((clusOf (mutate k B0) q).x l) (-h)
    (Laurent.gvecL (mutate k B0) q l)).2 (Laurent.hasGVecAt_init_gvecL hB1 q l)
  have e : FK.transp B0 [k] hC ((clusOf (mutate k B0) q).x l) * ymon (-h) = (clusOf B0 (k :: q)).x l := by
    have hh' : FK.transp B0 [k] hC ((clusOf (mutate k B0) q).x l) = (clusOf B0 (k :: q)).x l * ymon h := hh
    rw [hh', mul_assoc, ← ymon_add, add_neg_cancel, ymon_zero, mul_one]
  rw [e] at hg1
  have u1 := (hasGVecAt_clusterVar_iff' hB0 [k] (k :: q) l _).1 hg1
  have u2 := (hasGVecAt_clusterVar_iff' hB0 [k] (k :: q) l _).1 hgk
  rw [u1, ← u2]
  exact gMut_eq_muMut B0 k _

/-- Cancellation of monomials against series with nonzero constant terms. -/
lemma cancel_ym {A A' : PS n} {p q : Fin n →₀ ℕ} (hA : coeff 0 A ≠ 0) (hA' : coeff 0 A' ≠ 0)
    (h : A * ym q = A' * ym p) : A = A' := by
  classical
  have hqp : q ≤ p := by
    have := congrArg (coeff p) h
    rw [coeff_mul_monomial, coeff_mul_monomial, if_pos le_rfl, tsub_self] at this
    simp only [mul_one] at this
    by_contra hqp
    rw [if_neg hqp] at this
    exact hA' this.symm
  have hpq : p ≤ q := by
    have := congrArg (coeff q) h
    rw [coeff_mul_monomial, coeff_mul_monomial, if_pos le_rfl, tsub_self] at this
    simp only [mul_one] at this
    by_contra hpq
    rw [if_neg hpq] at this
    exact hA this
  have hpq' : p = q := le_antisymm hpq hqp
  subst hpq'
  have hne : (ym p : PS n) ≠ 0 := by
    intro h0
    have := congrArg (coeff p) h0
    simp at this
  exact mul_right_cancel₀ hne h

lemma Psi_inj {B : Mat n} (hB : IsSkew B) (k : Fin n) (m : Wt n) {F G : PS n}
    (h : (PsiK hB k).val m F = (PsiK hB k).val m G) : F = G := by
  have := congrArg ((PsiK hB k)⁻¹.val m) h
  have e : ∀ H : PS n, (PsiK hB k)⁻¹.val m ((PsiK hB k).val m H) = H := fun H => by
    show ((PsiK hB k)⁻¹ * PsiK hB k).val m H = H
    rw [inv_mul_cancel]; rfl
  rwa [e, e] at this

/-- **The theta series of a `g`-vector is the `F`-polynomial**: `thetaF B0 (g_{l;ks}) = F_{l;ks}`. -/
theorem thetaF_gvec : ∀ (ks : List (Fin n)) {B0 : Mat n} (hB0 : IsSkew B0) (l : Fin n),
    thetaF hB0 (Laurent.gvecL B0 ks l) = fpsHom (Laurent.Fpoly B0 ks l)
  | [], B0, hB0, l => by
    have : Laurent.gvecL B0 [] l = eZ l := by
      funext i; simp [Laurent.gvecL_nil, eZ, Pi.single_apply]
    rw [this, thetaF_basis, Laurent.Fpoly_nil hB0, map_one]
  | k :: q, B0, hB0, l => by
    have hB1 : IsSkew (mutate k B0) := mutate_isSkew hB0
    have ih := thetaF_gvec q hB1 l
    rw [gvecL_mutate hB0 k q l] at ih
    have hF1 := ih.symm.trans (theta_mut hB0 (Laurent.gvecL B0 (k :: q) l) k)
    have hcs : CSuppC B0 k (pos (Laurent.gvecL B0 (k :: q) l k)) (fpsHom (Laurent.Fpoly (mutate k B0) q l)) := by
      rw [hF1]; exact relC_csupp _ _ _ _
    obtain ⟨p, q', -, hid⟩ := ps_identity hB0 k q l hcs
    rw [hF1, relC_relC _ _ _ (theta_mut_csupp hB0 _ k)] at hid
    refine Psi_inj hB0 k (Laurent.gvecL B0 (k :: q) l) (cancel_ym ?_ ?_ hid)
    · rw [coeff_zero_psi, thetaF_const]; exact one_ne_zero
    · rw [coeff_zero_psi, coeff_fpsHom, ← MvPolynomial.constantCoeff_eq, Fpoly_constantCoeff hB0]
      exact one_ne_zero

/-- **T1 (positivity of `F`-polynomials)**: for skew-symmetric `B0`, every `F`-polynomial `F_{l;ks}` has
nonnegative coefficients [Lee–Schiffler 2015, Thm 1.1 (skew-symmetric case); GHKK 2018, Cor 0.4]. -/
theorem Fpoly_nonneg {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) (m : Fin n →₀ ℕ) :
    0 ≤ (Laurent.Fpoly B0 ks l).coeff m := by
  have h := thetaF_nonneg hB0 (Laurent.gvecL B0 ks l) m
  rw [thetaF_gvec ks hB0 l, coeff_fpsHom] at h
  exact_mod_cast h

end QuiverMutation.Positivity
