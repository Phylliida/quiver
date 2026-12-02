import QuiverMutation.E2E.A_XHeight2

/-!
# E2E (A9): Theorem X′, the heights of the chamber (part 3)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9).

* **`full_support`**: in the chamber basis `w e_·` (integer inverse `N`), `y⁺` has no zero coordinate: `P⁻¹ y⁺` is a
  `ρ`-eigenvector of the Coxeter matrix of the slice quiver `Q`, hence a multiple of its positive Perron vector
  (`ρ(Q) = ρ` since the Coxeter polynomials agree);
* **`iter_coord`**: if `ℓ⁺(γ) ≠ 0`, every coordinate `j` is nonzero for some `Φ^k γ`, `k < n` (`g(Φ)γ` with
  `g = χ /ₘ (X − ρ)`, `deg g = n − 1`, is a nonzero multiple of `y⁺` by Cayley–Hamilton);
* **`heights_X`**: for a `δ`-good `u`, the chamber `w` of `φ_u` has
  `√u · min(δ,2) · √(y⁻_i y⁺_i) ≤ 2ρ^{n−1} J (1+T)^n · φ_u(w e_a)` for all `i, a` (`J = (1+δ)/δ`, `T` bounds the
  weights of `B`): the section class `π_i` gives `max_j φ_u(w e_j) ≥ √u min(δ,2) √(y⁻_i y⁺_i)/(1+T)^n`, and one
  `δ`-comparison along the iterates of `w e_a` gives `max ≤ 2ρ^{n−1} J φ_u(w e_a)`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Polynomial

set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma mul_colMat (N : Mat n) (f : Fin n → Vec n) : N * colMat f = colMat fun a => N *ᵥ f a := by
  ext i a; simp [colMat, mul_apply, mulVec, dotProduct]

section Heights

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **`y⁺` has full support in the chamber basis.** -/
theorem full_support {k : Fin n → ℤ} (hk : IsSection B k) {w N : Mat n} (hw : SecFrame B k w)
    (hNw : N * w = 1) (j : Fin n) : (toReal N *ᵥ sd.yp) j ≠ 0 := by
  obtain ⟨⟨-, hG1, hG2, ksQ, πQ, hmut⟩, -⟩ := hw.sliceChamber hskew hup hk
  set σs := Tuple.sort (secKey k) with hσs
  set P := colMat fun a => w *ᵥ simple (σs a) with hP
  set G := Pᵀ * companion B * P with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox : coxeter B * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp := charpoly_eq_of_conj hdetP hcox
  have hQwild := isWild_of_coxPoly_eq (coxPoly_eq_of_charpoly hcp ℂ) hwild
  obtain ⟨sd'⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  -- `ρ(Q) = ρ`
  have hcpC : coxPoly ℂ B = coxPoly ℂ (quiverOfGram G) := coxPoly_eq_of_charpoly hcp ℂ
  have hr1 : (coxPoly ℂ B).IsRoot (sd'.ρ : ℂ) := by
    rw [hcpC, ← coxPoly_map_complex]; exact sd'.isRoot.map
  have hr2 : (coxPoly ℂ (quiverOfGram G)).IsRoot (sd.ρ : ℂ) := by
    rw [← hcpC, ← coxPoly_map_complex]; exact sd.isRoot.map
  have h1 := sd.maximal _ hr1
  have h2 := sd'.maximal _ hr2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sd'.one_lt])] at h1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sd.one_lt])] at h2
  have hρρ : sd'.ρ = sd.ρ := le_antisymm h1 h2
  -- the image of the slice Perron vector is a `ρ`-eigenvector of `Φ`
  have hcoxR : toReal (coxeter B) * toReal P = toReal P * toReal (coxeter (quiverOfGram G)) := by
    rw [← toReal_mul, ← toReal_mul, hcox]
  set z := toReal P *ᵥ sd'.yp with hz
  have hzeig : toReal (coxeter B) *ᵥ z = sd.ρ • z := by
    rw [hz, mulVec_mulVec, hcoxR, ← mulVec_mulVec, sd'.yp_eig, mulVec_smul, hρρ]
  have hsimple : (toReal (coxeter B)).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_toReal_coxeter]; exact sd.simple
  have hy0 : sd.yp ≠ 0 := vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos
  obtain ⟨c, hc⟩ := eq_smul_of_eigvec hsimple sd.yp_eig hy0 hzeig
  -- coordinates of `z`
  have hNP : N * P = colMat fun a => simple (σs a) := by
    rw [hP, mul_colMat]
    congr 1; funext a
    rw [mulVec_mulVec, hNw, one_mulVec]
  have hNz : (toReal N *ᵥ z) j = sd'.yp (σs.symm j) := by
    rw [hz, mulVec_mulVec, ← toReal_mul, hNP]
    simp only [mulVec, dotProduct, toReal, Matrix.map_apply, colMat, of_apply, simple, Pi.single_apply]
    rw [Finset.sum_eq_single (σs.symm j)]
    · simp
    · intro b _ hb
      have : j ≠ σs b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro h0
  have : (toReal N *ᵥ z) j = c * (toReal N *ᵥ sd.yp) j := by
    rw [hc, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [h0, mul_zero, hNz] at this
  exact absurd this (sd'.yp_pos _).ne'

omit hconn hwild in
lemma ellP_aeval (p : ℝ[X]) (x : Fin n → ℝ) :
    ellP sd ⬝ᵥ (aeval (toReal (coxeter B)) p *ᵥ x) = eval sd.ρ p * (ellP sd ⬝ᵥ x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, eval_C,
      smul_eq_mul]
  | add p q hp hq => rw [map_add, add_mulVec, dotProduct_add, hp, hq, eval_add, add_mul]
  | monomial k a ih =>
    have e : aeval (toReal (coxeter B)) (C a * X ^ (k + 1)) =
        aeval (toReal (coxeter B)) (C a * X ^ k) * toReal (coxeter B) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e, ← mulVec_mulVec, ih, ellP_coxeter hskew hup sd, eval_mul, eval_mul, eval_C, eval_pow, eval_pow,
      eval_X, pow_succ]
    ring

/-- **Some iterate meets every coordinate.** -/
theorem iter_coord {N : Mat n} (hfull : ∀ j, (toReal N *ᵥ sd.yp) j ≠ 0) {γ : Vec n}
    (hγ : ev (ellP sd) γ ≠ 0) (j : Fin n) : ∃ k < n, (N *ᵥ ((coxeter B) ^ k *ᵥ γ)) j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hn := pos_of_spectralData sd
  set ΦR := toReal (coxeter B) with hΦR
  set χ := ΦR.charpoly with hχdef
  have hroot : χ.IsRoot sd.ρ := by rw [hχdef, hΦR, charpoly_toReal_coxeter]; exact sd.isRoot
  have hsimple : χ.rootMultiplicity sd.ρ = 1 := by rw [hχdef, hΦR, charpoly_toReal_coxeter]; exact sd.simple
  set g := χ /ₘ (X - C sd.ρ) with hg
  have hχ : (X - C sd.ρ) * g = χ := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hdeg : g.natDegree < n := by
    rw [hg, natDegree_divByMonic χ (monic_X_sub_C sd.ρ), natDegree_X_sub_C, hχdef,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  have hgρ : eval sd.ρ g ≠ 0 := by
    have hd := eval_derivative_ne_zero_of_simple hsimple
    rw [← hχ, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, add_zero] at hd
    exact hd
  -- Cayley–Hamilton
  have hCH : aeval ΦR χ = 0 := Matrix.aeval_self_charpoly ΦR
  rw [← hχ, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hCH
  set z := aeval ΦR g *ᵥ vR γ with hz
  have hzeig : ΦR *ᵥ z = sd.ρ • z := by
    have h0 : (ΦR - sd.ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = 0 := by
      rw [hz, mulVec_mulVec, hCH, zero_mulVec]
    rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0
  have hz0 : z ≠ 0 := by
    intro h0
    have := ellP_aeval hskew hup sd g (vR γ)
    rw [← hz, h0, dotProduct_zero, ← ev_eq_dotProduct] at this
    exact mul_ne_zero hgρ hγ this.symm
  have hy0 : sd.yp ≠ 0 := vec_ne_zero_of_pos hn sd.yp_pos
  obtain ⟨c, hc⟩ := eq_smul_of_eigvec hsimple sd.yp_eig hy0 hzeig
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hz0 hc
  -- the `j`-coordinate of `z` vanishes
  have hzj : (toReal N *ᵥ z) j = 0 := by
    rw [hz, aeval_eq_sum_range, sum_mulVec, mulVec_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < n := by have := Finset.mem_range.1 hi; omega
    rw [Matrix.smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have e : toReal N *ᵥ (ΦR ^ i *ᵥ vR γ) = vR (N *ᵥ ((coxeter B) ^ i *ᵥ γ)) := by
      rw [← toReal_mulVec, ← toReal_mulVec]
      congr 2
      rw [hΦR]; exact (Matrix.map_pow _ _ _).symm
    rw [e]
    simp [vR, hcon i hi']
  rw [hc, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hzj
  exact mul_ne_zero hc0 (hfull j) hzj

/-- **Theorem X′, the heights of the chamber.** -/
theorem heights_X {T : ℕ} (hT : ∀ i j, |B i j| ≤ T) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) :
    ∃ w0 : Mat n, IsW (cartan B) w0 ∧ PosSys B (phiU sd u) = WPos B w0 ∧ ∀ i a,
      Real.sqrt u * min δ 2 * Real.sqrt (sd.ym i * sd.yp i) ≤
        2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ) * (1 + T) ^ n * ev (phiU sd u) (w0 *ᵥ simple a) := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h; have := hgood x; rw [h, sub_self, abs_zero] at this; linarith
  obtain ⟨k, w, hk, htail, hw, hpos, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hgen
  obtain ⟨N, -, hNw, -⟩ := hw.1.exists_inv (isCartanLike_cartan hskew)
  refine ⟨w, hw.1, hP, fun i a => ?_⟩
  set h : Fin n → ℝ := fun j => ev (phiU sd u) (w *ᵥ simple j) with hh
  obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ h ⟨i, Finset.mem_univ _⟩
  have hρ1 := sd.one_lt
  have hJ : 0 < (1 + δ) / δ := by positivity
  -- the section class `π_i`
  have hmem : tclass B (k i) i ∈ PosSys B (phiU sd u) := by
    rw [posSys_phiU' hskew hup hconn hwild sd hu hgen]
    exact Or.inl ⟨(k i, i), by simp only [Set.mem_setOf_eq]; exact (htail _).2 le_rfl, rfl⟩
  have hπh := pi_height hskew hup hconn hwild sd hu hδ hgood hmem
  have hmemW := hmem
  rw [hP] at hmemW
  obtain ⟨u', hu', hπ⟩ := hmemW
  have hsum := coef_sum_le hskew hup hT hk hw hu' hπ
  have hπmax : ev (phiU sd u) (tclass B (k i) i) ≤ (1 + T) ^ n * h jm := by
    rw [hπ, Caps.ev_mulVec_expand]
    calc ∑ b, ev (phiU sd u) (w *ᵥ simple b) * (u' b : ℝ) ≤ ∑ b, h jm * (u' b : ℝ) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hjm b (Finset.mem_univ _))
            (by exact_mod_cast hu'.2 b)
      _ = h jm * ∑ b, (u' b : ℝ) := by rw [Finset.mul_sum]
      _ ≤ h jm * (1 + T) ^ n := mul_le_mul_of_nonneg_left hsum (hpos jm).le
      _ = (1 + T) ^ n * h jm := by ring
  -- one `δ`-comparison along the iterates of `w e_a`
  have hγmem : w *ᵥ simple a ∈ PosSys B (phiU sd u) := by
    rw [hP]
    exact ⟨simple a, ⟨IsRealRoot.simple a, fun i => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  have hγroot : IsRealRoot (cartan B) (w *ᵥ simple a) := hγmem.1
  have hγ : ev (ellP sd) (w *ᵥ simple a) ≠ 0 := by
    have := (pq_ne_zero hskew hup hconn hwild sd hγroot).1
    rw [ev_pF_eq hskew hup hconn hwild sd] at this
    exact fun h0 => this (by rw [h0, neg_zero])
  obtain ⟨k', hk', hcoord⟩ := iter_coord hskew hup hconn hwild sd
    (full_support hskew hup hconn hwild sd hk hw hNw) hγ jm
  have hroot' : IsRealRoot (cartan B) ((coxeter B) ^ k' *ᵥ (w *ᵥ simple a)) :=
    (isW_coxeter_pow B k').isRealRoot hγroot
  have hlow := coord_lower hskew hup sd hw.1 hNw hpos hroot' hcoord
  have hup' := iter_bound hskew hup hconn hwild sd hu hδ hgood hγmem (k := k') (by omega)
  have hmax : h jm ≤ 2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ * h a) := hlow.trans hup'
  have hT1 : (0 : ℝ) ≤ (1 + T) ^ n := by positivity
  calc Real.sqrt u * min δ 2 * Real.sqrt (sd.ym i * sd.yp i) ≤ (1 + T) ^ n * h jm := hπh.trans hπmax
    _ ≤ (1 + T) ^ n * (2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ * h a)) := mul_le_mul_of_nonneg_left hmax hT1
    _ = 2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ) * (1 + T) ^ n * ev (phiU sd u) (w *ᵥ simple a) := by
        simp only [hh]; ring

end Heights

end QuiverMutation.E2E.A
