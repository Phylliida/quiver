import QuiverMutation.UserImpl.LemmaP

/-!
# `|λ₊| > 1 > |λ₋|` for Sage's eigen data (discharges `λ±² ≠ 1` in Lemma P)

`det c = ±1` (from `U c = −Uᵀ`, `U` unitriangular), so the product of the roots of `charpoly c` (over `ℂ`, with
multiplicity) has norm `1`.
* If `|λ₊| ≤ 1`, every root has norm `≤ 1`, and the root `μ ≠ λ₊` that `EigenOK` provides has norm `< 1`:
  contradiction.
* If `|λ₋| ≥ 1`, every root has norm `≥ 1`, and `λ₊` (an eigenvalue, hence a root) has norm `> 1`:
  contradiction.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial

variable {n : ℕ}

lemma norm_multiset_prod_le_one (s : Multiset ℂ) (h : ∀ μ ∈ s, ‖μ‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)
    exact mul_le_one₀ ha (norm_nonneg _) hs

lemma one_le_norm_multiset_prod (s : Multiset ℂ) (h : ∀ μ ∈ s, 1 ≤ ‖μ‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)
    nlinarith [norm_nonneg (s.prod)]

/-- The complex Coxeter matrix. -/
noncomputable def coxC (U : Mat n) : Matrix (Fin n) (Fin n) ℂ := (coxQ U).map (algebraMap ℚ ℂ)

lemma charpoly_coxC (U : Mat n) : (coxC U).charpoly = (coxQ U).charpoly.map (algebraMap ℚ ℂ) :=
  charpoly_map _ _

lemma mem_roots_coxC (U : Mat n) (μ : ℂ) :
    μ ∈ (coxC U).charpoly.roots ↔ aeval μ (coxQ U).charpoly = 0 := by
  rw [charpoly_coxC, mem_roots', IsRoot.def, eval_map, ← aeval_def]
  exact ⟨fun h => h.2, fun h => ⟨(Polynomial.map_monic_ne_zero (charpoly_monic _)), h⟩⟩

lemma norm_det_coxC {U : Mat n} (hU : IsUnitri U) : ‖(coxC U).det‖ = 1 := by
  have hR : (coxR U).det = ((coxQ U).det : ℝ) := by
    rw [show coxR U = (coxQ U).map (Rat.castHom ℝ) from (coxQ_real hU).symm]
    exact (RingHom.map_det (Rat.castHom ℝ) (coxQ U)).symm
  have hC : (coxC U).det = ((coxQ U).det : ℂ) := by
    unfold coxC
    exact (RingHom.map_det (algebraMap ℚ ℂ) (coxQ U)).symm
  have hsq : (coxR U).det ^ 2 = 1 := by
    have := congrArg det (U_coxR hU)
    rw [det_mul, det_toReal_unitri hU, one_mul, det_neg, det_transpose, det_toReal_unitri hU,
      mul_one] at this
    rw [this, ← pow_mul, mul_comm, pow_mul]; simp
  rw [hR] at hsq
  have hq : (coxQ U).det ^ 2 = 1 := by exact_mod_cast hsq
  rw [hC]
  have hq' : (coxQ U).det * (coxQ U).det = 1 := by rw [← sq]; exact hq
  rcases mul_self_eq_one_iff.1 hq' with h | h <;> simp [h]

/-- An eigenvalue of `c` with a nonzero real left eigenvector is a root of `charpoly c`. -/
lemma root_of_eig {U : Mat n} (hU : IsUnitri U) {l : ℝ} {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (hv : v ᵥ* (coxQ U).map (Rat.cast : ℚ → ℝ) = l • v) : aeval (l : ℂ) (coxQ U).charpoly = 0 := by
  have hdet : (Matrix.scalar (Fin n) l - (coxQ U).map (Rat.cast : ℚ → ℝ)).det = 0 := by
    refine exists_vecMul_eq_zero_iff.1 ⟨v, hv0, ?_⟩
    rw [vecMul_sub, hv]; simp [vecMul_smul]
  have hR : ((coxQ U).charpoly.map (algebraMap ℚ ℝ)).eval l = 0 := by
    rw [← charpoly_map, eval_charpoly]
    convert hdet using 3
  have hreal : aeval l (coxQ U).charpoly = 0 := by rw [aeval_def, ← eval_map]; exact hR
  calc aeval (l : ℂ) (coxQ U).charpoly = aeval (algebraMap ℝ ℂ l) (coxQ U).charpoly := rfl
    _ = algebraMap ℝ ℂ (aeval l (coxQ U).charpoly) := Polynomial.aeval_algebraMap_apply ℂ l _
    _ = 0 := by rw [hreal, map_zero]

/-- **`|λ₊| > 1 > |λ₋|`.** -/
theorem eig_bounds {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) : 1 < |lp| ∧ |lm| < 1 := by
  obtain ⟨hvp0, hvp, -, -, ⟨μ₀, hμ₀, hμ₀ne⟩, hdom, hlow, -, -⟩ := he
  set s := (coxC U).charpoly.roots
  have hprod : ‖s.prod‖ = 1 := by rw [← det_eq_prod_roots_charpoly]; exact norm_det_coxC hU
  have h1 : 1 < |lp| := by
    by_contra hle; push Not at hle
    have hall : ∀ μ ∈ s, ‖μ‖ ≤ 1 := by
      intro μ hμ
      by_cases he : μ = (lp : ℂ)
      · rw [he, Complex.norm_real, Real.norm_eq_abs]; exact hle
      · exact (hdom μ ((mem_roots_coxC U μ).1 hμ) he).le.trans hle
    have hμs : μ₀ ∈ s := (mem_roots_coxC U μ₀).2 hμ₀
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hμs
    have hlt : ‖μ₀‖ < 1 := (hdom μ₀ hμ₀ hμ₀ne).trans_le hle
    have htle : ‖t.prod‖ ≤ 1 :=
      norm_multiset_prod_le_one t fun μ hμ => hall μ (by rw [ht]; exact Multiset.mem_cons_of_mem hμ)
    have : ‖s.prod‖ < 1 := by
      rw [ht, Multiset.prod_cons, norm_mul]
      calc ‖μ₀‖ * ‖t.prod‖ ≤ ‖μ₀‖ * 1 := mul_le_mul_of_nonneg_left htle (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨h1, ?_⟩
  by_contra hle; push Not at hle
  have hall : ∀ μ ∈ s, 1 ≤ ‖μ‖ := fun μ hμ => hle.trans (hlow μ ((mem_roots_coxC U μ).1 hμ))
  have hlps : (lp : ℂ) ∈ s := (mem_roots_coxC U _).2 (root_of_eig hU hvp0 hvp)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hlps
  have htge : 1 ≤ ‖t.prod‖ :=
    one_le_norm_multiset_prod t fun μ hμ => hall μ (by rw [ht]; exact Multiset.mem_cons_of_mem hμ)
  have hn : ‖(lp : ℂ)‖ = |lp| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have : 1 < ‖s.prod‖ := by
    rw [ht, Multiset.prod_cons, norm_mul, hn]
    nlinarith
  linarith

/-- The hypotheses `λ±² ≠ 1` of `lemmaP`. -/
theorem eig_sq_ne_one {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) : lp ^ 2 ≠ 1 ∧ lm ^ 2 ≠ 1 := by
  obtain ⟨h1, h2⟩ := eig_bounds hU he
  constructor
  · intro h; have : |lp| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg lp]
  · intro h; have : |lm| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg lm]

end QuiverMutation.UserImpl
