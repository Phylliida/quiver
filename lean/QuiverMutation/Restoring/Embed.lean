import QuiverMutation.Restoring.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The kernel representation of the restoring group and its faithfulness (RESTO, T1)

* `kernelRep hs he : restoringGroup P →* (kerLat P ≃ₗ[ℤ] kerLat P)`: kernel transport along any word inducing the
  element (well defined by charge conservation, `tr_eq_of_actPerm_eq`).
* `kernelRep_injective`, `orbit_injective` (**T1**): for a strict source `(P, v)` the representation is faithful;
  already the orbit map `g ↦ R_g v` is injective.
* `restoringGroup_embeds_GL` (**T1**, wiki "kernel determination ... embeds in GL_r(ℤ), r = corank"):
  an injective homomorphism `restoringGroup P →* GL (Fin r) ℤ` with `r = finrank ℤ (ker P)`, and
  `finrank_kerLat_add_rank : r + rank P = n`.
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ} {P : Mat n}

/-! ### Kernel transport as a linear automorphism of `ker P` -/

/-- Kernel transport along a restoring word, as a linear endomorphism of `ker P`. -/
def trK (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w) :
    kerLat P →ₗ[ℤ] kerLat P where
  toFun x := ⟨tr P w x, tr_mem hs he hw x.2⟩
  map_add' x y := Subtype.ext (tr_add P w x y)
  map_smul' c x := Subtype.ext (tr_smul P w c x)

@[simp] lemma trK_apply (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w)
    (x : kerLat P) : (trK hs he hw x : Vec n) = tr P w x := rfl

/-- Kernel transport along a restoring word, as a linear automorphism of `ker P`. -/
def trKEquiv (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w) :
    kerLat P ≃ₗ[ℤ] kerLat P :=
  { trK hs he hw with
    invFun := trK hs he hw.reverse
    left_inv := fun x => Subtype.ext (tr_reverse_tr hs he hw x.2)
    right_inv := fun x => Subtype.ext (by
      have := tr_reverse_tr hs he hw.reverse x.2
      rwa [List.reverse_reverse] at this) }

@[simp] lemma trKEquiv_apply (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w)
    (x : kerLat P) : (trKEquiv hs he hw x : Vec n) = tr P w x := rfl

/-! ### The representation -/

/-- A word inducing a given element of the restoring group. -/
noncomputable def word (σ : restoringGroup P) : List (Fin n) := Classical.choose σ.2

lemma word_restores (σ : restoringGroup P) : Restores P (word σ) :=
  Classical.choose (Classical.choose_spec σ.2)

lemma actPerm_word (σ : restoringGroup P) : actPerm (word_restores σ) = σ :=
  Classical.choose_spec (Classical.choose_spec σ.2)

/-- **The kernel representation** `𝒢(P) → GL(ker P)`. -/
noncomputable def kernelRep (hs : IsSkew P) (he : AllEven P) :
    restoringGroup P →* (kerLat P ≃ₗ[ℤ] kerLat P) where
  toFun σ := trKEquiv hs he (word_restores σ)
  map_one' := by
    have h1 : actPerm (word_restores (1 : restoringGroup P)) = actPerm (Restores.nil P) := by
      rw [actPerm_word, actPerm_nil]; rfl
    refine LinearEquiv.ext fun x => Subtype.ext ?_
    show tr P (word (1 : restoringGroup P)) x = x
    exact tr_eq_of_actPerm_eq hs he _ (Restores.nil P) h1 x.2
  map_mul' σ τ := by
    have h : actPerm (word_restores (σ * τ)) = actPerm ((word_restores τ).append (word_restores σ)) := by
      rw [actPerm_append (word_restores τ) (word_restores σ), actPerm_word, actPerm_word, actPerm_word]
      rfl
    refine LinearEquiv.ext fun x => Subtype.ext ?_
    show tr P (word (σ * τ)) x = tr P (word σ) (tr P (word τ) x)
    rw [tr_eq_of_actPerm_eq hs he (word_restores (σ * τ))
      ((word_restores τ).append (word_restores σ)) h x.2, tr_append,
      (word_restores τ : mutateSeq (word τ) P = P)]

/-- The kernel representation is transport along any word inducing the element. -/
lemma kernelRep_apply (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w)
    (x : kerLat P) :
    (kernelRep hs he ⟨actPerm hw, actPerm_mem hw⟩ x : Vec n) = tr P w x := by
  show tr P (word _) x = tr P w x
  exact tr_eq_of_actPerm_eq hs he _ hw (actPerm_word _) x.2

/-! ### Faithfulness (T1) -/

section Strict

variable {v : Vec n}

/-- **Kernel determination, orbit form (T1).** For a strict source `(P, v)`, an element of the restoring group
is determined by the transported vector `R_g v`. -/
theorem orbit_injective (hP : IsStrictSource P v) :
    Function.Injective (fun σ : restoringGroup P =>
      (kernelRep hP.skew hP.even σ ⟨v, strict_mem_kerLat hP⟩ : Vec n)) := by
  rintro ⟨σ, w₁, h₁, rfl⟩ ⟨τ, w₂, h₂, rfl⟩ h
  simp only [kernelRep_apply] at h
  exact Subtype.ext (actPerm_eq_of_tr_eq hP h₁ h₂ h)

/-- **Kernel determination (T1).** The kernel representation of the restoring group of a strict source
is faithful. -/
theorem kernelRep_injective (hP : IsStrictSource P v) : Function.Injective (kernelRep hP.skew hP.even) := by
  intro σ τ h
  apply orbit_injective hP
  simp only [h]

end Strict

/-! ### `GL_r(ℤ)` form -/

instance kerLat_finite (P : Mat n) : Module.Finite ℤ (kerLat P) := inferInstance

instance kerLat_free (P : Mat n) : Module.Free ℤ (kerLat P) := inferInstance

/-- Linear automorphisms of a free module with a basis indexed by `Fin r` are `GL_r(ℤ)`. -/
noncomputable def autEquivGL {M : Type*} [AddCommGroup M] [Module ℤ M] {r : ℕ} (b : Module.Basis (Fin r) ℤ M) :
    (M ≃ₗ[ℤ] M) ≃* GL (Fin r) ℤ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ M).symm.trans (Matrix.GeneralLinearGroup.toLin' b).symm

/-- **T1, `GL_r(ℤ)` form** (wiki "kernel determination"): the restoring group of a strict source embeds in
`GL_r(ℤ)`, `r = finrank ℤ (ker P)` (the corank, see `finrank_kerLat_add_rank`). -/
theorem restoringGroup_embeds_GL {v : Vec n} (hP : IsStrictSource P v) :
    ∃ f : restoringGroup P →* GL (Fin (Module.finrank ℤ (kerLat P))) ℤ, Function.Injective f :=
  ⟨(autEquivGL (Module.finBasis ℤ (kerLat P))).toMonoidHom.comp (kernelRep hP.skew hP.even),
    fun _ _ h => kernelRep_injective hP ((autEquivGL _).injective h)⟩

/-- `r + rank P = n`: the rank of the kernel lattice is the corank. -/
theorem finrank_kerLat_add_rank (P : Mat n) : Module.finrank ℤ (kerLat P) + Matrix.rank P = n := by
  have h := LinearMap.rank_range_add_rank_ker P.mulVecLin
  rw [rank_fin_fun, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  have h' : Module.finrank ℤ (LinearMap.range P.mulVecLin) + Module.finrank ℤ (kerLat P) = n := by
    exact_mod_cast h
  rw [Matrix.rank]; omega

end Restoring
