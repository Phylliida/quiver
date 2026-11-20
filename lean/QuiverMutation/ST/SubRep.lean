import QuiverMutation.ST.Rep

/-!
# Kernels, cokernels and images of morphisms of representations

Milestone M2 (first part). For a morphism `φ : X → Y` of representations (an element of
`HomSp X Y`) we build, vertexwise,
* the kernel `kerRep φ` (a subrepresentation of `X`) with the inclusion `kerIncl φ`;
* the cokernel `cokerRep φ` (a quotient of `Y`) with the projection `cokerProj φ`;
* the image `imRep φ` (a subrepresentation of `Y`) with `imProj φ : X → im φ` and
  `imIncl φ : im φ → Y`, and `imIncl φ ∘ imProj φ = φ`.

Short exact sequences:
* `kerSES g hg : SES (kerRep g) B C` for `g` vertexwise surjective;
* `cokerSES f hf : SES A B (cokerRep f)` for `f` vertexwise injective;
* `imSESLeft φ : SES (kerRep φ) X (imRep φ)` and `imSESRight φ : SES (imRep φ) Y (cokerRep φ)`.

Every short exact sequence is isomorphic to these: `SES.kerIso E : RepIso A (kerRep E.g)` and
`SES.cokerIso E : RepIso (cokerRep E.f) C`.
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

section Defs

variable {X Y : Rep k B0} (φ : HomSp X Y)

lemma HomSp.map_mem_ker (i j : Fin n) (a : Fin (B0 i j).toNat) (x : X.V i)
    (hx : x ∈ LinearMap.ker (φ.1 i)) : X.arr i j a x ∈ LinearMap.ker (φ.1 j) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← HomSp.comm, hx, map_zero]

lemma HomSp.range_le_comap (i j : Fin n) (a : Fin (B0 i j).toNat) :
    LinearMap.range (φ.1 i) ≤ (LinearMap.range (φ.1 j)).comap (Y.arr i j a) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨X.arr i j a x, (HomSp.comm φ i j a x).symm⟩

/-- The kernel of a morphism: the subrepresentation `i ↦ ker φᵢ` of the source. -/
abbrev kerRep : Rep k B0 where
  V i := LinearMap.ker (φ.1 i)
  arr i j a := (X.arr i j a).restrict fun x hx => HomSp.map_mem_ker φ i j a x hx

/-- The cokernel of a morphism: the quotient representation `i ↦ Yᵢ / im φᵢ`. -/
abbrev cokerRep : Rep k B0 where
  V i := Y.V i ⧸ LinearMap.range (φ.1 i)
  arr i j a := Submodule.mapQ _ _ (Y.arr i j a) (HomSp.range_le_comap φ i j a)

/-- The image of a morphism: the subrepresentation `i ↦ im φᵢ` of the target. -/
abbrev imRep : Rep k B0 where
  V i := LinearMap.range (φ.1 i)
  arr i j a := (Y.arr i j a).restrict fun _ hy => HomSp.range_le_comap φ i j a hy

@[simp] lemma kerRep_arr_coe (i j : Fin n) (a : Fin (B0 i j).toNat) (x : (kerRep φ).V i) :
    (((kerRep φ).arr i j a x : LinearMap.ker (φ.1 j)) : X.V j) = X.arr i j a x := rfl

@[simp] lemma imRep_arr_coe (i j : Fin n) (a : Fin (B0 i j).toNat) (y : (imRep φ).V i) :
    (((imRep φ).arr i j a y : LinearMap.range (φ.1 j)) : Y.V j) = Y.arr i j a y := rfl

lemma cokerRep_arr_mk (i j : Fin n) (a : Fin (B0 i j).toNat) (y : Y.V i) :
    (cokerRep φ).arr i j a (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk (Y.arr i j a y) : Y.V j ⧸ LinearMap.range (φ.1 j)) := rfl

/-- The inclusion `ker φ → X`. -/
def kerIncl : HomSp (kerRep φ) X :=
  ⟨fun i => (LinearMap.ker (φ.1 i)).subtype, mem_HomSp.2 fun _ _ _ => LinearMap.ext fun _ => rfl⟩

/-- The projection `Y → coker φ`. -/
def cokerProj : HomSp Y (cokerRep φ) :=
  ⟨fun i => (LinearMap.range (φ.1 i)).mkQ, mem_HomSp.2 fun _ _ _ => LinearMap.ext fun _ => rfl⟩

/-- The inclusion `im φ → Y`. -/
def imIncl : HomSp (imRep φ) Y :=
  ⟨fun i => (LinearMap.range (φ.1 i)).subtype, mem_HomSp.2 fun _ _ _ => LinearMap.ext fun _ => rfl⟩

/-- The corestriction `X → im φ`. -/
def imProj : HomSp X (imRep φ) :=
  ⟨fun i => (φ.1 i).rangeRestrict, mem_HomSp.2 fun i j a => LinearMap.ext fun x =>
    Subtype.ext (HomSp.comm φ i j a x)⟩

@[simp] lemma kerIncl_apply (i : Fin n) (x : (kerRep φ).V i) :
    (kerIncl φ).1 i x = (x : X.V i) := rfl

@[simp] lemma cokerProj_apply (i : Fin n) (y : Y.V i) :
    (cokerProj φ).1 i y = (Submodule.Quotient.mk y : Y.V i ⧸ LinearMap.range (φ.1 i)) := rfl

@[simp] lemma imIncl_apply (i : Fin n) (y : (imRep φ).V i) :
    (imIncl φ).1 i y = (y : Y.V i) := rfl

@[simp] lemma imProj_apply_coe (i : Fin n) (x : X.V i) :
    (((imProj φ).1 i x : LinearMap.range (φ.1 i)) : Y.V i) = φ.1 i x := rfl

/-- `φ = (im φ → Y) ∘ (X → im φ)`. -/
lemma imIncl_comp_imProj : HomSp.comp (imIncl φ) (imProj φ) = φ := rfl

lemma kerIncl_injective (i : Fin n) : Function.Injective ((kerIncl φ).1 i) :=
  Submodule.injective_subtype _

lemma imIncl_injective (i : Fin n) : Function.Injective ((imIncl φ).1 i) :=
  Submodule.injective_subtype _

lemma cokerProj_surjective (i : Fin n) : Function.Surjective ((cokerProj φ).1 i) :=
  Submodule.mkQ_surjective _

lemma imProj_surjective (i : Fin n) : Function.Surjective ((imProj φ).1 i) :=
  LinearMap.surjective_rangeRestrict _

/-- `φ ∘ (ker φ → X) = 0`. -/
lemma comp_kerIncl : HomSp.comp φ (kerIncl φ) = 0 :=
  Subtype.ext <| funext fun _ => LinearMap.ext fun x => x.2

/-- `(Y → coker φ) ∘ φ = 0`. -/
lemma cokerProj_comp : HomSp.comp (cokerProj φ) φ = 0 :=
  Subtype.ext <| funext fun _ => LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x)

end Defs

/-! ### The induced short exact sequences -/

section SESs

variable {A B C X Y : Rep k B0}

/-- The kernel short exact sequence `0 → ker g → B → C → 0` of a vertexwise surjective `g`. -/
def kerSES (g : HomSp B C) (hg : ∀ i, Function.Surjective (g.1 i)) : SES (kerRep g) B C where
  f := kerIncl g
  g := g
  inj := kerIncl_injective g
  surj := hg
  exact _ := LinearMap.exact_subtype_ker_map _

/-- The cokernel short exact sequence `0 → A → B → coker f → 0` of a vertexwise injective `f`. -/
def cokerSES (f : HomSp A B) (hf : ∀ i, Function.Injective (f.1 i)) : SES A B (cokerRep f) where
  f := f
  g := cokerProj f
  inj := hf
  surj := cokerProj_surjective f
  exact _ := LinearMap.exact_map_mkQ_range _

/-- `0 → ker φ → X → im φ → 0`. -/
def imSESLeft (φ : HomSp X Y) : SES (kerRep φ) X (imRep φ) where
  f := kerIncl φ
  g := imProj φ
  inj := kerIncl_injective φ
  surj := imProj_surjective φ
  exact i := LinearMap.exact_iff.2 <| by
    change LinearMap.ker (φ.1 i).rangeRestrict = LinearMap.range (LinearMap.ker (φ.1 i)).subtype
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]

/-- `0 → im φ → Y → coker φ → 0`. -/
def imSESRight (φ : HomSp X Y) : SES (imRep φ) Y (cokerRep φ) where
  f := imIncl φ
  g := cokerProj φ
  inj := imIncl_injective φ
  surj := cokerProj_surjective φ
  exact _ := LinearMap.exact_subtype_mkQ _

@[simp] lemma kerSES_f (g : HomSp B C) (hg) : (kerSES g hg).f = kerIncl g := rfl
@[simp] lemma kerSES_g (g : HomSp B C) (hg) : (kerSES g hg).g = g := rfl
@[simp] lemma cokerSES_f (f : HomSp A B) (hf) : (cokerSES f hf).f = f := rfl
@[simp] lemma cokerSES_g (f : HomSp A B) (hf) : (cokerSES f hf).g = cokerProj f := rfl

lemma dimv_kerRep (g : HomSp B C) (hg : ∀ i, Function.Surjective (g.1 i)) :
    (kerRep g).dimv = B.dimv - C.dimv := by
  rw [(kerSES g hg).dimv_eq]; abel

lemma dimv_cokerRep (f : HomSp A B) (hf : ∀ i, Function.Injective (f.1 i)) :
    (cokerRep f).dimv = B.dimv - A.dimv := by
  rw [(cokerSES f hf).dimv_eq]; abel

lemma dimv_imRep (φ : HomSp X Y) : X.dimv = (kerRep φ).dimv + (imRep φ).dimv :=
  (imSESLeft φ).dimv_eq

lemma dimv_imRep' (φ : HomSp X Y) : Y.dimv = (imRep φ).dimv + (cokerRep φ).dimv :=
  (imSESRight φ).dimv_eq

/-- Every short exact sequence `0 → A → B → C → 0` has `A ≅ ker (B → C)`. -/
noncomputable def SES.kerIso (E : SES A B C) : RepIso A (kerRep E.g) where
  e i := (LinearEquiv.ofInjective (E.f.1 i) (E.inj i)).trans
    (LinearEquiv.ofEq _ _ (E.exact i).linearMap_ker_eq.symm)
  comm i j a x := Subtype.ext (HomSp.comm E.f i j a x)

@[simp] lemma SES.kerIso_apply_coe (E : SES A B C) (i : Fin n) (x : A.V i) :
    ((E.kerIso.e i x : LinearMap.ker (E.g.1 i)) : B.V i) = E.f.1 i x := rfl

/-- Every short exact sequence `0 → A → B → C → 0` has `coker (A → B) ≅ C`. -/
noncomputable def SES.cokerIso (E : SES A B C) : RepIso (cokerRep E.f) C where
  e i := (Submodule.quotEquivOfEq _ _ (E.exact i).linearMap_ker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective (E.g.1 i) (E.surj i))
  comm i j a x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact HomSp.comm E.g i j a y

@[simp] lemma SES.cokerIso_apply_mk (E : SES A B C) (i : Fin n) (y : B.V i) :
    E.cokerIso.e i (Submodule.Quotient.mk y) = E.g.1 i y := rfl

end SESs

end QuiverMutation.ST
