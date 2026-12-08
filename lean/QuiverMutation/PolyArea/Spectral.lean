import Mathlib

/-!
# Isometries of a form that is positive definite on a hyperplane

Source: `prover-logs/improved-gadget-3.txt` §4, Theorem 3 (lines 9194–9232): if `R` preserves a quadratic
form which is positive definite on a subspace of codimension at most one, then
`#{λ ∈ Spec R : |λ| > 1} ≤ 1`, counting algebraic multiplicity.

`card_roots_norm_gt_one_le_one`: for a linear endomorphism `R` of a finite-dimensional real vector space
preserving a symmetric bilinear form `S`, with `S x x > 0` for all nonzero `x` in the kernel of a linear
functional `φ`, the complex roots of the characteristic polynomial of `R` (with multiplicity) contain at
most one element of modulus `> 1`.

The source argues with generalized eigenspaces and limits `R^{-n} x → 0`. We argue algebraically instead:
* a non-real eigenvalue `λ` with `|λ| > 1` gives a real invariant plane on which `S` vanishes;
* two distinct real eigenvalues of modulus `> 1` give two eigenvectors spanning an `S`-isotropic plane;
* a real eigenvalue `λ` (`λ² ≠ 1`) of multiplicity `≥ 2` gives the generalized eigenspace (dimension
  = multiplicity, `Module.End.finrank_maxGenEigenspace_eq`), which is `S`-isotropic;
and an `S`-isotropic subspace of dimension `≥ 2` meets `ker φ` nontrivially.
-/

namespace QuiverMutation.PolyArea

open Polynomial Module Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

section Iso

variable (S : LinearMap.BilinForm ℝ V) (φ : V →ₗ[ℝ] ℝ)
  (hpos : ∀ x, φ x = 0 → x ≠ 0 → 0 < S x x)
include hpos

lemma iso_eq_zero {x : V} (hx : S x x = 0) (hφ : φ x = 0) : x = 0 := by
  by_contra h; have := hpos x hφ h; linarith

lemma iso_pair (hsymm : ∀ x y, S x y = S y x) {x y : V} (hxx : S x x = 0) (hyy : S y y = 0)
    (hxy : S x y = 0) : φ y • x = φ x • y := by
  have hw : φ y • x - φ x • y = 0 := by
    apply iso_eq_zero S φ hpos
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hxx,
        hyy, hxy, hsymm y x]
      ring
    · simp only [map_sub, map_smul, smul_eq_mul]; ring
  exact sub_eq_zero.mp hw

end Iso

section Main

variable (R : V →ₗ[ℝ] V) (S : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, S x y = S y x)
  (hR : ∀ x y, S (R x) (R y) = S x y) (φ : V →ₗ[ℝ] ℝ)
  (hpos : ∀ x, φ x = 0 → x ≠ 0 → 0 < S x x)

include hR in
/-- Generalized eigenvectors for an eigenvalue `μ` with `μ² ≠ 1` are `S`-orthogonal. -/
lemma S_genEigen (μ : ℝ) (hμ : μ ^ 2 ≠ 1) :
    ∀ N a b : ℕ, a + b ≤ N → ∀ x y : V, ((R - μ • 1) ^ a) x = 0 → ((R - μ • 1) ^ b) y = 0 →
      S x y = 0 := by
  intro N
  induction N with
  | zero =>
    intro a b hab x y hx _
    have ha : a = 0 := by omega
    subst ha; simp only [pow_zero, Module.End.one_apply] at hx; simp [hx]
  | succ N ih =>
    intro a b hab x y hx hy
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp only [pow_zero, Module.End.one_apply] at hx; simp [hx]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp only [pow_zero, Module.End.one_apply] at hy; simp [hy]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    set T := R - μ • (1 : Module.End ℝ V) with hT
    have hx' : (T ^ a') (T x) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hx
    have hy' : (T ^ b') (T y) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hy
    have e1 : S (T x) (T y) = 0 := ih a' b' (by omega) _ _ hx' hy'
    have e2 : S (T x) y = 0 := ih a' (b' + 1) (by omega) _ _ hx' hy
    have e3 : S x (T y) = 0 := ih (a' + 1) b' (by omega) _ _ hx hy'
    have hRx : R x = T x + μ • x := by simp [hT]
    have hRy : R y = T y + μ • y := by simp [hT]
    have key := hR x y
    rw [hRx, hRy] at key
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      e1, e2, e3] at key
    have : (μ ^ 2 - 1) * S x y = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : μ ^ 2 = 1) hμ
    · exact h

include hR hpos in
/-- A real eigenvalue `μ` with `μ² ≠ 1` has algebraic multiplicity at most one. -/
lemma rootMultiplicity_le_one (μ : ℝ) (hμ : μ ^ 2 ≠ 1) : R.charpoly.rootMultiplicity μ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  set U := Module.End.maxGenEigenspace R μ
  have hU : 2 ≤ finrank ℝ U := by
    rw [LinearMap.finrank_maxGenEigenspace_eq]; omega
  have hiso : ∀ x : V, x ∈ U → S x x = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace R μ x).mp hx
    exact S_genEigen R S hR μ hμ (k + k) k k le_rfl x x hk hk
  -- `φ` restricted to `U` has a nonzero kernel
  have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
  have hr : finrank ℝ (LinearMap.range (φ.domRestrict U)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (φ.domRestrict U))
    rwa [Module.finrank_self] at this
  have hk : 0 < finrank ℝ (LinearMap.ker (φ.domRestrict U)) := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have hw0 : ((w : U) : V) ≠ 0 := by
    intro h; apply hw; ext; simpa using h
  have hφw : φ ((w : U) : V) = 0 := by
    have := w.2; rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at this; exact this
  have := hpos _ hφw hw0
  rw [hiso _ (w : U).2] at this
  exact lt_irrefl _ this

include hsymm hR hpos in
/-- Two distinct real eigenvalues cannot both have modulus `> 1`. -/
lemma not_two_real (r₁ r₂ : ℝ) (hne : r₁ ≠ r₂) (h₁ : R.charpoly.IsRoot r₁) (h₂ : R.charpoly.IsRoot r₂)
    (hr₁ : 1 < |r₁|) (hr₂ : 1 < |r₂|) : False := by
  obtain ⟨x₁, hx₁⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly R r₁).mpr h₁).exists_hasEigenvector
  obtain ⟨x₂, hx₂⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly R r₂).mpr h₂).exists_hasEigenvector
  have e₁ : R x₁ = r₁ • x₁ := hx₁.apply_eq_smul
  have e₂ : R x₂ = r₂ • x₂ := hx₂.apply_eq_smul
  have hsq : ∀ r : ℝ, 1 < |r| → r ^ 2 ≠ 1 := by
    intro r hr h
    have : |r| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg r]
  have s11 : S x₁ x₁ = 0 := by
    have := hR x₁ x₁
    rw [e₁] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    have h' : (r₁ ^ 2 - 1) * S x₁ x₁ = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd (by linarith) (hsq r₁ hr₁)
    · exact h
  have s22 : S x₂ x₂ = 0 := by
    have := hR x₂ x₂
    rw [e₂] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    have h' : (r₂ ^ 2 - 1) * S x₂ x₂ = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd (by linarith) (hsq r₂ hr₂)
    · exact h
  have s12 : S x₁ x₂ = 0 := by
    have := hR x₁ x₂
    rw [e₁, e₂] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    have h' : (r₁ * r₂ - 1) * S x₁ x₂ = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · exfalso
      have : |r₁ * r₂| = 1 := by rw [show r₁ * r₂ = 1 by linarith]; simp
      rw [abs_mul] at this
      nlinarith [abs_nonneg r₁, abs_nonneg r₂]
    · exact h
  have hp := iso_pair S φ hpos hsymm s11 s22 s12
  have hφ1 : φ x₁ ≠ 0 := fun h => hx₁.2 (iso_eq_zero S φ hpos s11 h)
  have h1 := congrArg R hp
  rw [map_smul, map_smul, e₁, e₂] at h1
  have h2 : (φ x₁ * (r₂ - r₁)) • x₂ = 0 := by
    have e : (φ x₁ * (r₂ - r₁)) • x₂ = φ x₁ • r₂ • x₂ - r₁ • (φ x₁ • x₂) := by
      rw [mul_sub, sub_smul, ← smul_smul, ← smul_smul, smul_comm (φ x₁) r₁]
    rw [e, ← h1, smul_comm (φ x₂) r₁, hp, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hφ1 h
    · exact hne (by linarith)
  · exact hx₂.2 h

/-- A complex root of the characteristic polynomial gives real vectors `X, Y` (not both zero) with
`R X = re λ • X − im λ • Y`, `R Y = im λ • X + re λ • Y`. -/
lemma exists_re_im (lam : ℂ) (h : ((R.charpoly).map (algebraMap ℝ ℂ)).IsRoot lam) :
    ∃ Xr Yr : V, (Xr ≠ 0 ∨ Yr ≠ 0) ∧ R Xr = lam.re • Xr - lam.im • Yr ∧ R Yr = lam.im • Xr + lam.re • Yr := by
  classical
  set b := Module.finBasis ℝ V
  set M := LinearMap.toMatrix b b R
  have hM : M.charpoly = R.charpoly := LinearMap.charpoly_toMatrix R b
  set Mc := M.map (algebraMap ℝ ℂ)
  have hroot : (Matrix.toLin' Mc).charpoly.IsRoot lam := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_map, hM]; exact h
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot).exists_hasEigenvector
  have hv' : Mc *ᵥ v = lam • v := by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  set x₀ : Fin (finrank ℝ V) → ℝ := fun i => (v i).re
  set y₀ : Fin (finrank ℝ V) → ℝ := fun i => (v i).im
  have hcomp : ∀ i, (Mc *ᵥ v) i = ∑ j, ((M i j : ℝ) : ℂ) * v j := by
    intro i; simp [Mc, Matrix.mulVec, dotProduct]
  have hx : M *ᵥ x₀ = lam.re • x₀ - lam.im • y₀ := by
    ext i
    have := congrArg Complex.re (congrFun hv' i)
    rw [hcomp i, Complex.re_sum] at this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x₀, y₀]
    rw [this]
  have hy : M *ᵥ y₀ = lam.im • x₀ + lam.re • y₀ := by
    ext i
    have := congrArg Complex.im (congrFun hv' i)
    rw [hcomp i, Complex.im_sum] at this
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀, y₀]
    rw [this]; ring
  set Xr := b.equivFun.symm x₀
  set Yr := b.equivFun.symm y₀
  have hrep : ∀ w : V, b.equivFun (R w) = M *ᵥ b.equivFun w := by
    intro w
    simp only [Basis.equivFun_apply]
    exact (LinearMap.toMatrix_mulVec_repr b b R w).symm
  refine ⟨Xr, Yr, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply hv.2
    have hx0 : x₀ = 0 := by
      have h' : b.equivFun.symm x₀ = 0 := hc.1
      rw [← b.equivFun.apply_symm_apply x₀, h', map_zero]
    have hy0 : y₀ = 0 := by
      have h' : b.equivFun.symm y₀ = 0 := hc.2
      rw [← b.equivFun.apply_symm_apply y₀, h', map_zero]
    funext i
    apply Complex.ext
    · exact congrFun hx0 i
    · exact congrFun hy0 i
  · apply b.equivFun.injective
    rw [hrep, map_sub, map_smul, map_smul]
    simp only [Xr, Yr, LinearEquiv.apply_symm_apply]
    exact hx
  · apply b.equivFun.injective
    rw [hrep, map_add, map_smul, map_smul]
    simp only [Xr, Yr, LinearEquiv.apply_symm_apply]
    exact hy

include hsymm hR hpos in
/-- No non-real eigenvalue of modulus `> 1`. -/
lemma not_nonreal (lam : ℂ) (h : ((R.charpoly).map (algebraMap ℝ ℂ)).IsRoot lam) (him : lam.im ≠ 0)
    (hn : 1 < ‖lam‖) : False := by
  obtain ⟨Xr, Yr, hXY, hRX, hRY⟩ := exists_re_im R lam h
  set a := lam.re
  set b := lam.im
  have hn2 : 1 < a ^ 2 + b ^ 2 := by
    have : ‖lam‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg lam]
  have hYX : S Yr Xr = S Xr Yr := hsymm Yr Xr
  have E1 := hR Xr Xr
  have E2 := hR Yr Yr
  have E3 := hR Xr Yr
  rw [hRX] at E1 E3
  rw [hRY] at E2 E3
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hYX] at E1 E2 E3
  generalize hpd : S Xr Xr = p at E1 E2 E3
  generalize hqd : S Yr Yr = q at E1 E2 E3
  generalize hrd : S Xr Yr = r at E1 E2 E3
  have hpq : p + q = 0 := by
    have : (a ^ 2 + b ^ 2 - 1) * (p + q) = 0 := by linear_combination E1 + E2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by linarith)
    · exact h
  have hc : (a ^ 2 - b ^ 2 - 1) ^ 2 + (2 * a * b) ^ 2 ≠ 0 := by
    intro h0
    have h1 : 2 * a * b = 0 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - 1), sq_nonneg (2 * a * b)]
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact absurd h him
    have h2 : (a ^ 2 - b ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a * b)]
    rw [ha] at h2
    nlinarith [sq_nonneg b]
  have F1 : (a ^ 2 - b ^ 2 - 1) * p - 2 * a * b * r = 0 := by
    have : q = -p := by linarith
    rw [this] at E1; linear_combination E1
  have F2 : 2 * a * b * p + (a ^ 2 - b ^ 2 - 1) * r = 0 := by
    have : q = -p := by linarith
    rw [this] at E3; linear_combination E3
  have hp0 : p = 0 := by
    have : ((a ^ 2 - b ^ 2 - 1) ^ 2 + (2 * a * b) ^ 2) * p = 0 := by
      linear_combination (a ^ 2 - b ^ 2 - 1) * F1 + 2 * a * b * F2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · exact h
  have hr0 : r = 0 := by
    have : ((a ^ 2 - b ^ 2 - 1) ^ 2 + (2 * a * b) ^ 2) * r = 0 := by
      linear_combination (a ^ 2 - b ^ 2 - 1) * F2 - 2 * a * b * F1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · exact h
  have hq0 : q = 0 := by linarith
  rw [← hpd] at hp0
  rw [← hqd] at hq0
  rw [← hrd] at hr0
  have hp' := iso_pair S φ hpos hsymm hp0 hq0 hr0
  by_cases hφX : φ Xr = 0
  · have hX : Xr = 0 := iso_eq_zero S φ hpos hp0 hφX
    rw [hX, map_zero, smul_zero, zero_sub] at hRX
    have hY : Yr = 0 := by
      have : b • Yr = 0 := by rw [← neg_eq_zero, ← hRX]
      rcases smul_eq_zero.mp this with h | h
      · exact absurd h him
      · exact h
    rcases hXY with h | h
    · exact h hX
    · exact h hY
  · set c := φ Yr / φ Xr
    have hYc : Yr = c • Xr := by
      have : (φ Xr)⁻¹ • (φ Yr • Xr) = (φ Xr)⁻¹ • (φ Xr • Yr) := by rw [hp']
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hφX, one_smul] at this
      rw [← this]; congr 1; simp [c, div_eq_inv_mul]
    have hX0 : Xr = 0 := by
      have h1 : R Yr = c • R Xr := by rw [hYc, map_smul]
      rw [hRY, hRX, hYc] at h1
      have h2 : (b * (c ^ 2 + 1)) • Xr = 0 := by
        linear_combination (norm := module) h1
      rcases smul_eq_zero.mp h2 with h | h
      · exfalso
        rcases mul_eq_zero.mp h with h | h
        · exact him h
        · nlinarith [sq_nonneg c]
      · exact h
    rcases hXY with h | h
    · exact h hX0
    · exact h (by rw [hYc, hX0, smul_zero])

include hsymm hR hpos in
/-- **Source Theorem 3 (abstract form).** If `R` preserves a symmetric bilinear form `S` that is
positive definite on the kernel of a linear functional `φ` (a hyperplane), then at most one complex
root of the characteristic polynomial of `R`, counted with algebraic multiplicity, has modulus `> 1`. -/
theorem card_roots_norm_gt_one_le_one :
    (Multiset.filter (fun μ : ℂ => 1 < ‖μ‖) ((R.charpoly).map (algebraMap ℝ ℂ)).roots).card ≤ 1 := by
  classical
  set χ := (R.charpoly).map (algebraMap ℝ ℂ) with hχ
  have hχ0 : χ ≠ 0 := Polynomial.map_ne_zero (LinearMap.charpoly_monic R).ne_zero
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  set s := Multiset.filter (fun μ : ℂ => 1 < ‖μ‖) χ.roots with hs
  by_contra hcon
  push Not at hcon
  have hreal : ∀ μ : ℂ, μ ∈ χ.roots → μ.im = 0 → R.charpoly.IsRoot μ.re ∧ μ = algebraMap ℝ ℂ μ.re := by
    intro μ hμ him
    have hμ' : μ = algebraMap ℝ ℂ μ.re := by apply Complex.ext <;> simp [him]
    refine ⟨?_, hμ'⟩
    have := (Polynomial.mem_roots hχ0).mp hμ
    rw [hμ'] at this
    exact (Polynomial.isRoot_map_iff hinj).mp this
  have habs : ∀ μ : ℂ, μ.im = 0 → ‖μ‖ = |μ.re| := by
    intro μ him
    have : μ = (μ.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs]; simp
  obtain ⟨μ₁, hμ₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
  obtain ⟨hμ₁r, hμ₁n⟩ := Multiset.mem_filter.mp hμ₁
  by_cases h1 : μ₁.im = 0
  swap
  · exact not_nonreal R S hsymm hR φ hpos μ₁ ((Polynomial.mem_roots hχ0).mp hμ₁r) h1 hμ₁n
  have hcard' : 0 < (s.erase μ₁).card := by rw [Multiset.card_erase_of_mem hμ₁, Nat.pred_eq_sub_one]; omega
  obtain ⟨μ₂, hμ₂⟩ := Multiset.card_pos_iff_exists_mem.mp hcard'
  have hμ₂s := Multiset.mem_of_mem_erase hμ₂
  obtain ⟨hμ₂r, hμ₂n⟩ := Multiset.mem_filter.mp hμ₂s
  by_cases h2 : μ₂.im = 0
  swap
  · exact not_nonreal R S hsymm hR φ hpos μ₂ ((Polynomial.mem_roots hχ0).mp hμ₂r) h2 hμ₂n
  obtain ⟨hr1, he1⟩ := hreal μ₁ hμ₁r h1
  obtain ⟨hr2, he2⟩ := hreal μ₂ hμ₂r h2
  have ha1 : 1 < |μ₁.re| := by rw [← habs μ₁ h1]; exact hμ₁n
  have ha2 : 1 < |μ₂.re| := by rw [← habs μ₂ h2]; exact hμ₂n
  by_cases h12 : μ₁ = μ₂
  · -- a real eigenvalue of multiplicity at least two
    have hcount : 2 ≤ s.count μ₁ := by
      have h3 : 0 < (s.erase μ₁).count μ₁ := Multiset.count_pos.mpr (h12 ▸ hμ₂)
      have h4 := Multiset.count_erase_self μ₁ s
      have h5 : 0 < s.count μ₁ := Multiset.count_pos.mpr hμ₁
      omega
    have hcount' : 2 ≤ χ.roots.count μ₁ := by
      have : s.count μ₁ ≤ χ.roots.count μ₁ := Multiset.count_le_of_le μ₁ (Multiset.filter_le _ _)
      omega
    rw [Polynomial.count_roots, he1, hχ, ← Polynomial.eq_rootMultiplicity_map hinj] at hcount'
    have hsq : μ₁.re ^ 2 ≠ 1 := by
      intro h
      have : |μ₁.re| ^ 2 = 1 := by rw [sq_abs]; exact h
      nlinarith [abs_nonneg μ₁.re]
    have := rootMultiplicity_le_one R S hR φ hpos μ₁.re hsq
    omega
  · apply not_two_real R S hsymm hR φ hpos μ₁.re μ₂.re _ hr1 hr2 ha1 ha2
    intro h; apply h12; rw [he1, he2, h]

end Main

end QuiverMutation.PolyArea
