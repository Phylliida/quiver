import QuiverMutation.Skew.ST.RepS3

/-!
# Kernels, cokernels and images of morphisms of species representations (SKEW, M1)

The species version of `ST/SubRep.lean`. For `φ : X → Y`:

* `kerRepS φ` (`i ↦ ker φᵢ`; arrows `E ⊗ ker φ_s → ker φ_t` by corestriction of `X_p ∘ (1 ⊗ incl)`);
* `cokerRepS φ` (`i ↦ Yᵢ / im φᵢ`; the arrow `E ⊗ (Y_s / im φ_s) → Y_t / im φ_t` is induced from
  `Y_p : E ⊗ Y_s → Y_t` through the surjection `1 ⊗ mkQ`, whose kernel is the image of `E ⊗ im φ_s` by right
  exactness of `E ⊗ -`, `cokerArr_mk`);
* `imRepS φ` (`i ↦ im φᵢ`);
* the morphisms `kerInclS`, `cokerProjS`, `imInclS`, `imProjS`, the short exact sequences `kerSESS`, `cokerSESS`,
  `imSESLeftS`, `imSESRightS`, and `SESS.kerIso`, `SESS.cokerIso`.
-/

namespace QuiverMutation.Skew

open Module TensorProduct

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

@[simp] lemma tens1_zero (p : S.Arr) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] : tens1 p (0 : M →ₗ[S.F (S.src p)] N) = 0 := by
  apply LinearMap.coe_injective
  rw [tens1_coe, LinearMap.lTensor_zero]; rfl

section Defs

variable {X Y : RepS S} (φ : HomSpS X Y)

lemma HomSpS.arr_tens1_ker (p : S.Arr) (t : S.E p ⊗[S.F (S.src p)] LinearMap.ker (φ.1 (S.src p))) :
    X.arr p (tens1 p (LinearMap.ker (φ.1 (S.src p))).subtype t) ∈ LinearMap.ker (φ.1 (S.tgt p)) := by
  rw [LinearMap.mem_ker, ← HomSpS.comm, ← LinearMap.comp_apply (tens1 p (φ.1 (S.src p))), ← tens1_comp]
  have h0 : φ.1 (S.src p) ∘ₗ (LinearMap.ker (φ.1 (S.src p))).subtype = 0 := by
    ext x; exact x.2
  rw [h0, tens1_zero, LinearMap.zero_apply, map_zero]

lemma HomSpS.arr_tens1_range (p : S.Arr) (t : S.E p ⊗[S.F (S.src p)] LinearMap.range (φ.1 (S.src p))) :
    Y.arr p (tens1 p (LinearMap.range (φ.1 (S.src p))).subtype t) ∈ LinearMap.range (φ.1 (S.tgt p)) := by
  obtain ⟨u, rfl⟩ := tens1_surjective p (LinearMap.surjective_rangeRestrict (φ.1 (S.src p))) t
  rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp,
    show (LinearMap.range (φ.1 (S.src p))).subtype ∘ₗ (φ.1 (S.src p)).rangeRestrict = φ.1 (S.src p) from
      LinearMap.ext fun _ => rfl, HomSpS.comm]
  exact LinearMap.mem_range_self _ _

/-- The kernel of `1 ⊗ mkQ` is contained in the kernel of `mkQ ∘ Y_p`. -/
lemma HomSpS.ker_le_coker (p : S.Arr) :
    LinearMap.ker (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ) ≤
      LinearMap.ker ((LinearMap.range (φ.1 (S.tgt p))).mkQ ∘ₗ Y.arr p) := by
  intro t ht
  have hex := tens1_exact p (LinearMap.exact_subtype_mkQ (LinearMap.range (φ.1 (S.src p))))
    (Submodule.mkQ_surjective _)
  obtain ⟨u, rfl⟩ := (hex t).1 ht
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact HomSpS.arr_tens1_range φ p u

/-- The arrow of the cokernel. -/
noncomputable def cokerArr (p : S.Arr) :
    (S.E p ⊗[S.F (S.src p)] (Y.V (S.src p) ⧸ LinearMap.range (φ.1 (S.src p)))) →ₗ[S.F (S.tgt p)]
      (Y.V (S.tgt p) ⧸ LinearMap.range (φ.1 (S.tgt p))) :=
  (LinearMap.ker (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ)).liftQ
      ((LinearMap.range (φ.1 (S.tgt p))).mkQ ∘ₗ Y.arr p) (HomSpS.ker_le_coker φ p) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ)
      (tens1_surjective p (Submodule.mkQ_surjective _))).symm.toLinearMap

lemma cokerArr_mk (p : S.Arr) (t : S.E p ⊗[S.F (S.src p)] Y.V (S.src p)) :
    cokerArr φ p (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ t) =
      (LinearMap.range (φ.1 (S.tgt p))).mkQ (Y.arr p t) := by
  unfold cokerArr
  rw [LinearMap.comp_apply]
  have : (LinearMap.quotKerEquivOfSurjective (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ)
      (tens1_surjective p (Submodule.mkQ_surjective _))).symm
        (tens1 p (LinearMap.range (φ.1 (S.src p))).mkQ t) = Submodule.Quotient.mk t := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  erw [this, Submodule.liftQ_apply]

/-- The kernel of a morphism. -/
noncomputable abbrev kerRepS : RepS S where
  V i := LinearMap.ker (φ.1 i)
  arr p := LinearMap.codRestrict _ (X.arr p ∘ₗ tens1 p (LinearMap.ker (φ.1 (S.src p))).subtype)
    (HomSpS.arr_tens1_ker φ p)

/-- The cokernel of a morphism. -/
noncomputable abbrev cokerRepS : RepS S where
  V i := Y.V i ⧸ LinearMap.range (φ.1 i)
  arr p := cokerArr φ p

/-- The image of a morphism. -/
noncomputable abbrev imRepS : RepS S where
  V i := LinearMap.range (φ.1 i)
  arr p := LinearMap.codRestrict _ (Y.arr p ∘ₗ tens1 p (LinearMap.range (φ.1 (S.src p))).subtype)
    (HomSpS.arr_tens1_range φ p)

/-- The inclusion `ker φ → X`. -/
noncomputable def kerInclS : HomSpS (kerRepS φ) X :=
  ⟨fun i => (LinearMap.ker (φ.1 i)).subtype, mem_HomSpS.2 fun _ => LinearMap.ext fun _ => rfl⟩

/-- The projection `Y → coker φ`. -/
noncomputable def cokerProjS : HomSpS Y (cokerRepS φ) :=
  ⟨fun i => (LinearMap.range (φ.1 i)).mkQ, mem_HomSpS.2 fun p => LinearMap.ext fun t => cokerArr_mk φ p t⟩

/-- The inclusion `im φ → Y`. -/
noncomputable def imInclS : HomSpS (imRepS φ) Y :=
  ⟨fun i => (LinearMap.range (φ.1 i)).subtype, mem_HomSpS.2 fun _ => LinearMap.ext fun _ => rfl⟩

/-- The corestriction `X → im φ`. -/
noncomputable def imProjS : HomSpS X (imRepS φ) :=
  ⟨fun i => (φ.1 i).rangeRestrict, mem_HomSpS.2 fun p => LinearMap.ext fun t => Subtype.ext <| by
    change Y.arr p (tens1 p (LinearMap.range (φ.1 (S.src p))).subtype
      (tens1 p (φ.1 (S.src p)).rangeRestrict t)) = φ.1 (S.tgt p) (X.arr p t)
    rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp,
      show (LinearMap.range (φ.1 (S.src p))).subtype ∘ₗ (φ.1 (S.src p)).rangeRestrict = φ.1 (S.src p) from
        LinearMap.ext fun _ => rfl, HomSpS.comm]⟩

@[simp] lemma kerInclS_apply (i : Fin n) (x : (kerRepS φ).V i) : (kerInclS φ).1 i x = (x : X.V i) := rfl

@[simp] lemma cokerProjS_apply (i : Fin n) (y : Y.V i) :
    (cokerProjS φ).1 i y = (Submodule.Quotient.mk y : Y.V i ⧸ LinearMap.range (φ.1 i)) := rfl

@[simp] lemma imInclS_apply (i : Fin n) (y : (imRepS φ).V i) : (imInclS φ).1 i y = (y : Y.V i) := rfl

@[simp] lemma imProjS_apply_coe (i : Fin n) (x : X.V i) :
    (((imProjS φ).1 i x : LinearMap.range (φ.1 i)) : Y.V i) = φ.1 i x := rfl

lemma imInclS_comp_imProjS : HomSpS.comp (imInclS φ) (imProjS φ) = φ := rfl

lemma kerInclS_injective (i : Fin n) : Function.Injective ((kerInclS φ).1 i) := Submodule.injective_subtype _

lemma imInclS_injective (i : Fin n) : Function.Injective ((imInclS φ).1 i) := Submodule.injective_subtype _

lemma cokerProjS_surjective (i : Fin n) : Function.Surjective ((cokerProjS φ).1 i) := Submodule.mkQ_surjective _

lemma imProjS_surjective (i : Fin n) : Function.Surjective ((imProjS φ).1 i) :=
  LinearMap.surjective_rangeRestrict _

lemma comp_kerInclS : HomSpS.comp φ (kerInclS φ) = 0 :=
  Subtype.ext <| funext fun _ => LinearMap.ext fun x => x.2

lemma cokerProjS_comp : HomSpS.comp (cokerProjS φ) φ = 0 :=
  Subtype.ext <| funext fun _ => LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x)

end Defs

section SESs

variable {A B C X Y : RepS S}

/-- `0 → ker g → B → C → 0` for vertexwise surjective `g`. -/
noncomputable def kerSESS (g : HomSpS B C) (hg : ∀ i, Function.Surjective (g.1 i)) : SESS (kerRepS g) B C where
  f := kerInclS g
  g := g
  inj := kerInclS_injective g
  surj := hg
  exact _ := LinearMap.exact_subtype_ker_map _

/-- `0 → A → B → coker f → 0` for vertexwise injective `f`. -/
noncomputable def cokerSESS (f : HomSpS A B) (hf : ∀ i, Function.Injective (f.1 i)) :
    SESS A B (cokerRepS f) where
  f := f
  g := cokerProjS f
  inj := hf
  surj := cokerProjS_surjective f
  exact _ := LinearMap.exact_map_mkQ_range _

/-- `0 → ker φ → X → im φ → 0`. -/
noncomputable def imSESLeftS (φ : HomSpS X Y) : SESS (kerRepS φ) X (imRepS φ) where
  f := kerInclS φ
  g := imProjS φ
  inj := kerInclS_injective φ
  surj := imProjS_surjective φ
  exact i := LinearMap.exact_iff.2 <| by
    change LinearMap.ker (φ.1 i).rangeRestrict = LinearMap.range (LinearMap.ker (φ.1 i)).subtype
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]

/-- `0 → im φ → Y → coker φ → 0`. -/
noncomputable def imSESRightS (φ : HomSpS X Y) : SESS (imRepS φ) Y (cokerRepS φ) where
  f := imInclS φ
  g := cokerProjS φ
  inj := imInclS_injective φ
  surj := cokerProjS_surjective φ
  exact _ := LinearMap.exact_subtype_mkQ _

@[simp] lemma kerSESS_f (g : HomSpS B C) (hg) : (kerSESS g hg).f = kerInclS g := rfl
@[simp] lemma kerSESS_g (g : HomSpS B C) (hg) : (kerSESS g hg).g = g := rfl
@[simp] lemma cokerSESS_f (f : HomSpS A B) (hf) : (cokerSESS f hf).f = f := rfl
@[simp] lemma cokerSESS_g (f : HomSpS A B) (hf) : (cokerSESS f hf).g = cokerProjS f := rfl

lemma dimv_kerRepS (g : HomSpS B C) (hg : ∀ i, Function.Surjective (g.1 i)) :
    (kerRepS g).dimv = B.dimv - C.dimv := by
  rw [(kerSESS g hg).dimv_eq]; abel

lemma dimv_cokerRepS (f : HomSpS A B) (hf : ∀ i, Function.Injective (f.1 i)) :
    (cokerRepS f).dimv = B.dimv - A.dimv := by
  rw [(cokerSESS f hf).dimv_eq]; abel

lemma dimv_imRepS (φ : HomSpS X Y) : X.dimv = (kerRepS φ).dimv + (imRepS φ).dimv := (imSESLeftS φ).dimv_eq

lemma dimv_imRepS' (φ : HomSpS X Y) : Y.dimv = (imRepS φ).dimv + (cokerRepS φ).dimv := (imSESRightS φ).dimv_eq

/-- Every short exact sequence has `A ≅ ker (B → C)`. -/
noncomputable def SESS.kerIso (E : SESS A B C) : RepIsoS A (kerRepS E.g) where
  e i := (LinearEquiv.ofInjective (E.f.1 i) (E.inj i)).trans
    (LinearEquiv.ofEq _ _ (E.exact i).linearMap_ker_eq.symm)
  comm p t := Subtype.ext <| by
    change B.arr p (tens1 p (LinearMap.ker (E.g.1 (S.src p))).subtype (tens1 p _ t)) = E.f.1 (S.tgt p) (A.arr p t)
    rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp]
    have : (LinearMap.ker (E.g.1 (S.src p))).subtype ∘ₗ
        (((LinearEquiv.ofInjective (E.f.1 (S.src p)) (E.inj (S.src p))).trans
          (LinearEquiv.ofEq _ _ (E.exact (S.src p)).linearMap_ker_eq.symm)) :
            A.V (S.src p) →ₗ[S.F (S.src p)] LinearMap.ker (E.g.1 (S.src p))) = E.f.1 (S.src p) := by
      ext x; rfl
    rw [this, HomSpS.comm]

/-- Every short exact sequence has `coker (A → B) ≅ C`. -/
noncomputable def SESS.cokerIso (E : SESS A B C) : RepIsoS (cokerRepS E.f) C where
  e i := (Submodule.quotEquivOfEq _ _ (E.exact i).linearMap_ker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective (E.g.1 i) (E.surj i))
  comm p x := by
    obtain ⟨u, rfl⟩ := tens1_surjective p (Submodule.mkQ_surjective (LinearMap.range (E.f.1 (S.src p)))) x
    erw [cokerArr_mk]
    rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp]
    have : (((Submodule.quotEquivOfEq _ _ (E.exact (S.src p)).linearMap_ker_eq.symm).trans
        (LinearMap.quotKerEquivOfSurjective (E.g.1 (S.src p)) (E.surj (S.src p)))) :
          (B.V (S.src p) ⧸ LinearMap.range (E.f.1 (S.src p))) →ₗ[S.F (S.src p)] C.V (S.src p)) ∘ₗ
        (LinearMap.range (E.f.1 (S.src p))).mkQ = E.g.1 (S.src p) := by
      ext y; rfl
    rw [this, HomSpS.comm]
    rfl

end SESs

end QuiverMutation.Skew
