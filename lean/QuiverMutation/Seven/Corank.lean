import QuiverMutation.Seven.Orbit
import QuiverMutation.Plane.Laurent.Inertia
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Corank over the rationals and the affine mutation class theorem

`corank_one_iff` is valid for arbitrary symmetric positive semidefinite
integral matrices, not only companions. -/
namespace QuiverMutation.Seven
open FiniteType
open Plane.Laurent (ratM ratV form scaled_null)
open scoped Matrix
variable {n : ℕ} {S B : Mat n}

abbrev Kernel (S : Mat n) := LinearMap.ker (S.map (Int.cast : ℤ → ℚ)).mulVecLin

noncomputable def corank (S : Mat n) := Module.finrank ℚ (Kernel S)

noncomputable def coord (S : Mat n) (v : Fin n) : Kernel S →ₗ[ℚ] ℚ :=
  (LinearMap.proj v).comp (Kernel S).subtype

lemma form_zero_of_mem_kernel {x : Fin n → ℚ} (h : x ∈ Kernel S) : form (ratM S) x = 0 := by
  change (S.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 at h
  change x ⬝ᵥ ((S.map (Int.cast : ℤ → ℚ)) *ᵥ x) = 0
  rw [h];simp

lemma rat_zero {v : Vec n} : ratV v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext i;simpa [ratV] using congrFun h i
  · rintro rfl;funext i; simp [ratV]

lemma cast_null (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) {v : Vec n}
    (hv : bil S v v = 0) : ratV v ∈ Kernel S := by
  have zero : S *ᵥ v = 0 := by
    funext i
    have h := isotropic_bil_zero sy ps hv (simple i)
    rw [bil_symm_of sy] at h
    simpa [bil,simple] using h
  change (S.map (Int.cast : ℤ → ℚ)) *ᵥ ratV v = 0
  have e : (S.map (Int.cast : ℤ → ℚ)) *ᵥ ratV v = ratV (S *ᵥ v) := by
    funext i; simp [Matrix.mulVec,dotProduct,ratV]
  rw [e,rat_zero]; exact zero

lemma coord_iff (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) (v : Fin n) :
    RadAt S v ↔ Function.Injective (coord S v) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h x hx
    obtain ⟨d,w,hd,e,q⟩ := scaled_null (form_zero_of_mem_kernel x.property)
    change (x : Fin n → ℚ) v = 0 at hx
    have wv : w v = 0 := by simpa [ratV,hx] using congrFun e v
    have z : w = 0 := by by_contra hw; exact h w hw q wv
    rw [rat_zero.mpr z] at e
    exact Subtype.ext ((smul_eq_zero.mp e.symm).resolve_left hd.ne')
  · intro inj x ne q xv
    have h : (⟨ratV x,cast_null sy ps q⟩ : Kernel S) = 0 := by
      apply inj
      change (x v : ℚ) = 0
      simp [xv]
    exact ne (rat_zero.mp (congrArg Subtype.val h))

lemma pd_iff_ker_bot (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) :
    PosDef S ↔ Kernel S = ⊥ := by
  constructor
  · intro pd;apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨d,v,hd,e,q⟩ := scaled_null (form_zero_of_mem_kernel hx)
    have z : v = 0 := by by_contra hv; exact (pd v hv).ne' q
    rw [rat_zero.mpr z] at e
    rw [Submodule.mem_bot]; exact (smul_eq_zero.mp e.symm).resolve_left hd.ne'
  · intro h x hx
    refine lt_of_le_of_ne (ps x) (fun eq => hx ?_)
    have mem := cast_null sy ps eq.symm
    rw [h,Submodule.mem_bot,rat_zero] at mem
    exact mem

/-- Corank one is the singular case in which deleting some coordinate
makes the quadratic form positive definite. -/
theorem corank_one_iff (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) :
    corank S = 1 ↔ (∃ v, RadAt S v) ∧ ¬ PosDef S := by
  rw [pd_iff_ker_bot sy ps,←Submodule.finrank_eq_zero]
  unfold corank
  constructor
  · intro h
    have nz : Module.finrank ℚ (Kernel S) ≠ 0 := by omega
    obtain ⟨x,mem,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun e => nz (Submodule.finrank_eq_zero.mpr e)) (p := Kernel S)
    obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := by by_contra! g;exact x0 (funext g)
    refine ⟨⟨v,(coord_iff sy ps v).mpr ?_⟩,nz⟩
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℚ (Kernel S) = Module.finrank ℚ ℚ by simpa using h)).mpr
    apply LinearMap.surjective_iff_ne_zero.mpr
    intro z; exact hv (DFunLike.congr_fun z ⟨x,mem⟩)
  · rintro ⟨⟨v,hv⟩,nz⟩
    have le : Module.finrank ℚ (Kernel S) ≤ 1 := by
      simpa using LinearMap.finrank_le_finrank_of_injective ((coord_iff sy ps v).mp hv)
    omega

/-- Seven, arXiv:0804.1456, Thm 3.3. The quantifier ranges over the whole
mutation class, including relabellings, *not* just the original quiver. -/
theorem theorem_3_3 (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n) :
    AffineClass B ↔ ∀ M : Mat n, MutEquiv B M → ∃ S : Mat n,
      Admissible S M ∧ (∀ i j, S i j = S j i) ∧ IsPSD S ∧ corank S = 1 := by
  rw [affine_iff_thin_singular sk co hn]
  constructor
  · intro h M hm
    obtain ⟨S,t,sing⟩ := h M hm
    exact ⟨S,t.adm,t.sym,t.psd,(corank_one_iff t.sym t.psd).mpr ⟨t.regular,sing⟩⟩
  · intro h M hm
    obtain ⟨S,a,sy,ps,one⟩ := h M hm
    obtain ⟨reg,sing⟩ := (corank_one_iff sy ps).mp one
    exact ⟨S,⟨a,sy,ps,reg⟩,sing⟩
end QuiverMutation.Seven
