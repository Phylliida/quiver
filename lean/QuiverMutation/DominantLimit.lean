import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed

/-!
# Powers of a matrix with a simple, strictly dominant eigenvalue

Let `A` be a real `n × n` matrix and `ρ > 0` a simple root of its characteristic polynomial such
that every other complex root has modulus `< ρ`. Let `y` be a right and `ℓ` a left eigenvector for
`ρ`. Then
* every real eigenvector for `ρ` is a multiple of `y`;
* `ℓ(y) ≠ 0`;
* `ρ^{-k} A^k x → (ℓ(x)/ℓ(y)) y` for every `x`.

This is the linear algebra behind writeup Lemma `perron`(d).
-/

namespace QuiverMutation

open Matrix Filter Topology Polynomial Module ENNReal NNReal

variable {n : ℕ}

section Real

variable {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {y ℓ : Fin n → ℝ}

lemma maxGenEigenspace_eq_span (hsimple : A.charpoly.rootMultiplicity ρ = 1)
    (hy : A *ᵥ y = ρ • y) (hy0 : y ≠ 0) :
    Module.End.maxGenEigenspace (Matrix.toLin' A) ρ = Submodule.span ℝ {y} := by
  have hfin : finrank ℝ (Module.End.maxGenEigenspace (Matrix.toLin' A) ρ) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hsimple]
  have hle : Submodule.span ℝ {y} ≤ Module.End.maxGenEigenspace (Matrix.toLin' A) ρ := by
    rw [Submodule.span_singleton_le_iff_mem]
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hy]
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hy0, hfin])).symm

/-- Every real eigenvector for `ρ` is a multiple of `y`. -/
lemma eq_smul_of_eigvec (hsimple : A.charpoly.rootMultiplicity ρ = 1)
    (hy : A *ᵥ y = ρ • y) (hy0 : y ≠ 0) {v : Fin n → ℝ} (hv : A *ᵥ v = ρ • v) :
    ∃ t : ℝ, v = t • y := by
  have : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' A) ρ := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hv]
  rw [maxGenEigenspace_eq_span hsimple hy hy0, Submodule.mem_span_singleton] at this
  obtain ⟨t, rfl⟩ := this
  exact ⟨t, rfl⟩

/-- The functional `x ↦ ℓ ⬝ᵥ x`. -/
def dotL (ℓ : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ℓ ⬝ᵥ x
  map_add' x z := dotProduct_add ℓ x z
  map_smul' c x := by simp [dotProduct_smul]

/-- Left and right eigenvectors of a simple eigenvalue pair nontrivially. -/
lemma dot_left_right_ne_zero (hsimple : A.charpoly.rootMultiplicity ρ = 1)
    (hy : A *ᵥ y = ρ • y) (hy0 : y ≠ 0) (hℓ : ∀ x, ℓ ⬝ᵥ (A *ᵥ x) = ρ * (ℓ ⬝ᵥ x))
    (hℓ0 : ℓ ≠ 0) : ℓ ⬝ᵥ y ≠ 0 := by
  set f := Matrix.toLin' A
  set g := f - ρ • LinearMap.id
  have hker : LinearMap.ker g = Submodule.span ℝ {y} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : A *ᵥ v = ρ • v := by
        have := hv; simp only [g, f, LinearMap.sub_apply, Matrix.toLin'_apply,
          LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this; exact this
      obtain ⟨t, rfl⟩ := eq_smul_of_eigvec hsimple hy hy0 hv'
      exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self y)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      simp [g, f, Matrix.toLin'_apply, hy]
  -- `range g ⊆ ker ℓ`, with equal dimensions
  have hrange_le : LinearMap.range g ≤ LinearMap.ker (dotL ℓ) := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    simp [g, f, dotL, Matrix.toLin'_apply, dotProduct_sub, dotProduct_smul, hℓ]
  have hsurj : LinearMap.range (dotL ℓ) = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ 0 := by
      by_contra h; push Not at h; exact hℓ0 (funext h)
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / ℓ i) • (Pi.single i (1 : ℝ) : Fin n → ℝ), ?_⟩
    simp [dotL, dotProduct_single, hi]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker g
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (dotL ℓ)
  rw [hker, finrank_span_singleton hy0] at hrn1
  rw [hsurj, finrank_top, Module.finrank_self] at hrn2
  have heq : LinearMap.range g = LinearMap.ker (dotL ℓ) :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
  intro hzero
  have hy_mem : y ∈ LinearMap.range g := by
    rw [heq, LinearMap.mem_ker]; exact hzero
  obtain ⟨z, hz⟩ := hy_mem
  -- `z` is a generalized eigenvector, hence a multiple of `y`, hence `g z = 0`
  have hz2 : z ∈ Module.End.maxGenEigenspace f ρ := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    have h1 : (f - ρ • 1) z = y := hz
    have h2 : (f - ρ • 1) y = 0 := by
      have : y ∈ LinearMap.ker g := by rw [hker]; exact Submodule.mem_span_singleton_self y
      exact this
    rw [pow_two, Module.End.mul_apply, h1, h2]
  rw [maxGenEigenspace_eq_span hsimple hy hy0, Submodule.mem_span_singleton] at hz2
  obtain ⟨t, rfl⟩ := hz2
  have hgy : g y = 0 := by
    have : y ∈ LinearMap.ker g := by rw [hker]; exact Submodule.mem_span_singleton_self y
    exact this
  rw [map_smul, hgy, smul_zero] at hz
  exact hy0 hz.symm

end Real


/-! ### Matrices whose eigenvalues lie in the open unit disk -/

section Gelfand

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma norm_entry_le_linfty {M : Matrix (Fin n) (Fin n) ℂ} (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  rw [linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ j' : Fin n, ‖M i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖M i j'‖₊) (fun _ _ => zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin n, ‖M i j'‖₊ ≤
      (Finset.univ : Finset (Fin n)).sup fun i' => ∑ j' : Fin n, ‖M i' j'‖₊ :=
    Finset.le_sup (f := fun i' => ∑ j' : Fin n, ‖M i' j'‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- If every eigenvalue of `M` has modulus `< 1`, then `M^k → 0` entrywise (Gelfand's formula). -/
lemma tendsto_pow_entry_zero (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ z : ℂ, M.charpoly.IsRoot z → ‖z‖ < 1) (i j : Fin n) :
    Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  haveI : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
  -- a radius `s₀ < 1` beyond all eigenvalues
  set S := M.charpoly.roots.toFinset
  set s₁ : NNReal := S.sup fun z => ‖z‖₊
  have hs₁ : s₁ < 1 := by
    rw [Finset.sup_lt_iff zero_lt_one]
    intro z hz
    have hr : M.charpoly.IsRoot z := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero] at hz
      exact hz
    exact_mod_cast h z hr
  set s₀ : NNReal := (s₁ + 1) / 2
  have hs₀ : s₀ < 1 := by
    have : (s₁ + 1) / 2 < (1 + 1) / 2 := by gcongr
    simpa [s₀] using this
  have hs₁₀ : s₁ < s₀ := by
    show s₁ < (s₁ + 1) / 2
    rw [lt_div_iff₀ (by norm_num : (0 : NNReal) < 2)]
    have := hs₁; calc s₁ * 2 = s₁ + s₁ := by ring
      _ < s₁ + 1 := by gcongr
  have hspec : spectralRadius ℂ M < s₀ := by
    apply spectrum.spectralRadius_lt_of_forall_lt
    intro z hz
    have hr : M.charpoly.IsRoot z := (Matrix.mem_spectrum_iff_isRoot_charpoly).1 hz
    have hzS : z ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
      exact hr
    exact lt_of_le_of_lt (Finset.le_sup (f := fun z => ‖z‖₊) hzS) hs₁₀
  have hev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius M).eventually
    (gt_mem_nhds hspec)
  -- `‖M^k‖ ≤ s₀^k` eventually
  have hbound : ∀ᶠ k : ℕ in atTop, ‖M ^ k‖ ≤ (s₀ : ℝ) ^ k := by
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hk' : (‖M ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ) < (s₀ : ℝ≥0∞) := hk
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))] at hk'
    have hk'' : ‖M ^ k‖₊ ^ (1 / k : ℝ) < s₀ := by exact_mod_cast hk'
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have : ‖M ^ k‖₊ < s₀ ^ k := by
      have e : ‖M ^ k‖₊ = (‖M ^ k‖₊ ^ (1 / k : ℝ)) ^ k := by
        rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div_mul_cancel hkpos.ne', NNReal.rpow_one]
      rw [e]
      exact pow_lt_pow_left₀ hk'' (zero_le _) (by omega)
    have := this.le
    exact_mod_cast this
  have hzero : Tendsto (fun k : ℕ => (s₀ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by exact_mod_cast hs₀)
  have hnorm : Tendsto (fun k : ℕ => ‖M ^ k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hbound hzero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_entry_le_linfty i j) hnorm

end Gelfand


/-! ### The limit -/

section Limit

variable {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {y ℓ : Fin n → ℝ}

/-- Complexification of a real matrix. -/
noncomputable def toC (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofRealHom

/-- Complexification of a real vector. -/
noncomputable def vC (v : Fin n → ℝ) : Fin n → ℂ := fun i => (v i : ℂ)

lemma toC_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    toC M *ᵥ vC v = vC (M *ᵥ v) := by
  ext i; simp [toC, vC, mulVec, dotProduct]

lemma toC_pow (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : toC (M ^ k) = (toC M) ^ k :=
  map_pow (RingHom.mapMatrix Complex.ofRealHom) M k

lemma toC_charpoly (M : Matrix (Fin n) (Fin n) ℝ) :
    (toC M).charpoly = M.charpoly.map Complex.ofRealHom := Matrix.charpoly_map M _

lemma exists_eigvec_of_isRoot {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hz : M.charpoly.IsRoot z) :
    ∃ v ≠ 0, M *ᵥ v = z • v := by
  have hdet : (Matrix.scalar (Fin n) z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hv
  rw [← hv]; ext i; simp [Matrix.scalar_apply, mulVec_diagonal]

lemma isRoot_of_eigvec {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} {v : Fin n → ℂ} (hv0 : v ≠ 0)
    (hv : M *ᵥ v = z • v) : M.charpoly.IsRoot z := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, hv]; ext i; simp [Matrix.scalar_apply, mulVec_diagonal]

/-- **Dominant eigenvalue limit.** -/
theorem dominant_limit (hρ : 0 < ρ) (hsimple : A.charpoly.rootMultiplicity ρ = 1)
    (hdom : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → μ ≠ ρ → ‖μ‖ < ρ)
    (hy : A *ᵥ y = ρ • y) (hy0 : y ≠ 0) (hℓ : ∀ x, ℓ ⬝ᵥ (A *ᵥ x) = ρ * (ℓ ⬝ᵥ x))
    (hℓ0 : ℓ ≠ 0) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => (ρ ^ k)⁻¹ • (A ^ k *ᵥ x)) atTop (𝓝 ((ℓ ⬝ᵥ x / ℓ ⬝ᵥ y) • y)) := by
  have hc := dot_left_right_ne_zero hsimple hy hy0 hℓ hℓ0
  set c := ℓ ⬝ᵥ y with hcdef
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (funext fun i => Fin.elim0 i) hy0
    · exact h
  have hℓA : ℓ ᵥ* A = ρ • ℓ := by
    ext j
    have := hℓ (Pi.single j 1)
    simp only [dotProduct_mulVec, dotProduct_single, mul_one] at this
    simp [this]
  set E : Matrix (Fin n) (Fin n) ℝ := c⁻¹ • vecMulVec y ℓ with hEdef
  set N : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • A - E with hNdef
  have hEx : ∀ v, E *ᵥ v = (ℓ ⬝ᵥ v / c) • y := by
    intro v; rw [hEdef, smul_mulVec, vecMulVec_mulVec]; ext i; simp [div_eq_inv_mul]; ring
  have hAE : A * E = ρ • E := by
    rw [hEdef, Matrix.mul_smul, mul_vecMulVec, hy, smul_vecMulVec, smul_comm]
  have hEA : E * A = ρ • E := by
    rw [hEdef, Matrix.smul_mul, vecMulVec_mul, hℓA, vecMulVec_smul, smul_comm]
  have hEE : E * E = E := by
    rw [hEdef, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, vecMul_vecMulVec, smul_smul,
      vecMulVec_smul, smul_smul]
    rw [show c⁻¹ * c⁻¹ * c = c⁻¹ by field_simp]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hNE : N * E = 0 := by
    rw [hNdef, Matrix.sub_mul, Matrix.smul_mul, hAE, smul_smul, inv_mul_cancel₀ hρ0, one_smul,
      hEE, sub_self]
  have hEN : E * N = 0 := by
    rw [hNdef, Matrix.mul_sub, Matrix.mul_smul, hEA, smul_smul, inv_mul_cancel₀ hρ0, one_smul,
      hEE, sub_self]
  have hpow : ∀ k : ℕ, (ρ⁻¹ • A) ^ (k + 1) = E + N ^ (k + 1) := by
    intro k; induction k with
    | zero => simp [hNdef]
    | succ k ih =>
      rw [pow_succ, ih, show ρ⁻¹ • A = E + N by rw [hNdef]; abel]
      have h0 : N ^ (k + 1) * E = 0 := by rw [pow_succ, Matrix.mul_assoc, hNE, Matrix.mul_zero]
      rw [add_mul, mul_add, mul_add, hEE, hEN, h0, ← pow_succ]
      abel
  -- the eigenvalues of `N` lie in the open unit disk
  have hspec : ∀ z : ℂ, (toC N).charpoly.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_isRoot hz
    have hcC : (vC ℓ) ⬝ᵥ (vC y) = (c : ℂ) := by simp [vC, hcdef, dotProduct]
    have hℓAC : vC ℓ ᵥ* toC A = (ρ : ℂ) • vC ℓ := by
      ext j; have := congrFun hℓA j; simp [vC, toC, vecMul, dotProduct] at this ⊢
      exact_mod_cast this
    have hNC : toC N = (ρ : ℂ)⁻¹ • toC A - (c : ℂ)⁻¹ • vecMulVec (vC y) (vC ℓ) := by
      ext i j; simp [toC, hNdef, hEdef, vC, vecMulVec_apply]
    have hNv : toC N *ᵥ v = (ρ : ℂ)⁻¹ • (toC A *ᵥ v) - ((c : ℂ)⁻¹ * (vC ℓ ⬝ᵥ v)) • vC y := by
      rw [hNC, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec]
      ext i; simp; ring
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0
    have hcC0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hℓv : vC ℓ ⬝ᵥ (toC N *ᵥ v) = 0 := by
      rw [hNv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_mulVec, hℓAC,
        smul_dotProduct, hcC]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hv, dotProduct_smul, smul_eq_mul] at hℓv
    by_cases hz0 : z = 0
    · simp [hz0]
    have hℓv0 : vC ℓ ⬝ᵥ v = 0 := (mul_eq_zero.1 hℓv).resolve_left hz0
    have hAv : toC A *ᵥ v = ((ρ : ℂ) * z) • v := by
      have h1 := hNv
      rw [hℓv0, mul_zero, zero_smul, sub_zero, hv] at h1
      have h2 : toC A *ᵥ v = (ρ : ℂ) • (z • v) := by
        rw [h1, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hρ0), one_smul]
      rw [h2, smul_smul]
    have hroot : (A.charpoly.map Complex.ofRealHom).IsRoot ((ρ : ℂ) * z) := by
      rw [← toC_charpoly]; exact isRoot_of_eigvec hv0 hAv
    by_cases hz1 : (ρ : ℂ) * z = ρ
    · -- `z = 1`: real and imaginary parts are eigenvectors, killed by `ℓ`
      exfalso
      have hz1' : z = 1 := by
        have := mul_left_cancel₀ (by exact_mod_cast hρ0 : (ρ : ℂ) ≠ 0) (hz1.trans (mul_one _).symm)
        exact this
      subst hz1'
      set a : Fin n → ℝ := fun i => (v i).re
      set b : Fin n → ℝ := fun i => (v i).im
      have hAv' : toC A *ᵥ v = (ρ : ℂ) • v := by rw [hAv, mul_one]
      have hre : A *ᵥ a = ρ • a := by
        ext i; have := congrArg Complex.re (congrFun hAv' i)
        simp [toC, mulVec, dotProduct, Complex.re_sum, a] at this ⊢; exact this
      have him : A *ᵥ b = ρ • b := by
        ext i; have := congrArg Complex.im (congrFun hAv' i)
        simp [toC, mulVec, dotProduct, Complex.im_sum, b] at this ⊢; exact this
      obtain ⟨s, hs⟩ := eq_smul_of_eigvec hsimple hy hy0 hre
      obtain ⟨t, ht⟩ := eq_smul_of_eigvec hsimple hy hy0 him
      have hre0 : ℓ ⬝ᵥ a = 0 := by
        have := congrArg Complex.re hℓv0
        simp [vC, dotProduct, Complex.re_sum, a] at this ⊢; exact this
      have him0 : ℓ ⬝ᵥ b = 0 := by
        have := congrArg Complex.im hℓv0
        simp [vC, dotProduct, Complex.im_sum, b] at this ⊢; exact this
      rw [hs, dotProduct_smul, smul_eq_mul, ← hcdef] at hre0
      rw [ht, dotProduct_smul, smul_eq_mul, ← hcdef] at him0
      have hs0 : s = 0 := (mul_eq_zero.1 hre0).resolve_right hc
      have ht0 : t = 0 := (mul_eq_zero.1 him0).resolve_right hc
      apply hv0; ext i
      have ha : a i = 0 := by rw [hs, hs0]; simp
      have hb : b i = 0 := by rw [ht, ht0]; simp
      exact Complex.ext ha hb
    · have := hdom _ hroot hz1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at this
      have := lt_of_mul_lt_mul_left (by linarith : ρ * ‖z‖ < ρ * 1) hρ.le
      exact this
  -- `N^k x → 0`
  have hNk : Tendsto (fun k : ℕ => N ^ k *ᵥ x) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have hent : ∀ j, Tendsto (fun k : ℕ => (N ^ k) i j) atTop (𝓝 0) := by
      intro j
      have h := tendsto_pow_entry_zero hn (toC N) hspec i j
      have h' := (Complex.continuous_re.tendsto 0).comp h
      simp only [Function.comp_def, Complex.zero_re] at h'
      refine h'.congr fun k => ?_
      rw [← toC_pow]; simp [toC]
    have : Tendsto (fun k : ℕ => ∑ j, (N ^ k) i j * x j) atTop (𝓝 (∑ j : Fin n, (0 : ℝ) * x j)) :=
      tendsto_finset_sum _ fun j _ => (hent j).mul_const (x j)
    simpa [mulVec, dotProduct] using this
  -- assemble
  have hlim : Tendsto (fun k : ℕ => E *ᵥ x + N ^ (k + 1) *ᵥ x) atTop (𝓝 (E *ᵥ x)) := by
    simpa using tendsto_const_nhds.add ((tendsto_add_atTop_iff_nat 1).2 hNk)
  rw [← hEx x, ← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr fun k => ?_
  rw [← add_mulVec, ← hpow k, smul_pow, smul_mulVec, inv_pow]

end Limit

end QuiverMutation
