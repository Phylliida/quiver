import QuiverMutation.ST.Prelim
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LeftExact
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Representations of an acyclic quiver, `Hom`, `Ext¹` and the Euler form

BLUEPRINT §4.2 and milestone M1. Fix `B0 : Mat n` (skew-symmetric and upper labelled in all
applications) and a field `k`. A representation `X` of the quiver of `B0` is a family of
finite-dimensional `k`-spaces `X.V i` with `(B0 i j).toNat` linear maps `X.V i → X.V j`.

`Hom` and `Ext¹` are the kernel and cokernel of **Ringel's map**
`δ : C0 X Y = ⊕ᵢ Hom_k(Xᵢ, Yᵢ) → C1 X Y = ⊕_{a : i → j} Hom_k(Xᵢ, Yⱼ)`,
`δ(f)_a = Y_a fᵢ - fⱼ X_a` (the standard projective resolution of a representation). Hence the
category is hereditary by construction and the **Euler formula** (`euler`) is rank–nullity.

Main results:
* `euler_general`, `euler`: `dim Hom(X, Y) - dim Ext¹(X, Y) = χ(dim X, dim Y)`, with
  `χ = bil (companion B0)` for skew upper labelled `B0`;
* `dimv_simpleRep`, `homDim_simple`, `extDim1_simple`, `isExc_simpleRep`;
* `homDim_pow_left`, `homDim_pow_right`, `extDim1_pow_left`, `extDim1_pow_right`: `X^p`.

Interface for M2 (long exact sequences via Mathlib's module snake lemma):
* morphisms are elements of `HomSp X Y` (`HomSp.id`, `HomSp.comp`, bilinear `HomSp.compL`);
* short exact sequences `SES A B C` (vertexwise), with `SES.dimv_eq`;
* Ringel's complexes are functorial: `postC0`/`postC1` (postcomposition, fixed source) and
  `preC0`/`preC1` (precomposition, fixed target) commute with `δ` (`delta_comp_postC0`,
  `delta_comp_preC0`) and induce `homPost`, `extPost`, `homPre`, `extPre`;
* an `SES` gives short exact rows of Ringel complexes (`SES.postC0_exact`, `SES.preC1_surjective`,
  …), the input of `SnakeLemma.δ'`;
* `RepIso` with `homDim_congr`, `extDim1_congr`.

Shifted objects (`SRep`), triangles (`IsTri`), exceptional sequences (`IsExcSeq`) and noncrossing
families (`IsNoncrossing`) are defined at the end (BLUEPRINT §4.2).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} (k : Type) [Field k]

/-- A finite-dimensional representation of the quiver of `B0`: `(B0 i j).toNat` arrows `i → j`.
(For skew upper labelled `B0` all arrows go from smaller to larger labels.) -/
structure Rep (B0 : Mat n) where
  /-- The space at vertex `i`. -/
  V : Fin n → Type
  [acg : ∀ i, AddCommGroup (V i)]
  [mod : ∀ i, Module k (V i)]
  [fd : ∀ i, FiniteDimensional k (V i)]
  /-- The linear map of the `a`-th arrow `i → j`. -/
  arr : ∀ i j : Fin n, Fin (B0 i j).toNat → V i →ₗ[k] V j

attribute [instance] Rep.acg Rep.mod Rep.fd

variable {k} {B0 : Mat n}

/-- The dimension vector. -/
noncomputable def Rep.dimv (X : Rep k B0) : Vec n := fun i => (finrank k (X.V i) : ℤ)

/-- The arrows of the quiver of `B0`: triples `⟨i, j, a⟩` with `a < (B0 i j).toNat`. -/
abbrev Arrow (B0 : Mat n) := (i : Fin n) × (j : Fin n) × Fin (B0 i j).toNat

/-! ### Ringel's complex -/

/-- Degree `0` of Ringel's complex: `⊕ᵢ Hom_k(Xᵢ, Yᵢ)`. -/
abbrev C0 (X Y : Rep k B0) := (i : Fin n) → X.V i →ₗ[k] Y.V i

/-- Degree `1` of Ringel's complex: `⊕_{a : i → j} Hom_k(Xᵢ, Yⱼ)`. -/
abbrev C1 (X Y : Rep k B0) := (p : Arrow B0) → X.V p.1 →ₗ[k] Y.V p.2.1

/-- Ringel's map `δ(f)_a = Y_a fᵢ - fⱼ X_a`. -/
def delta (X Y : Rep k B0) : C0 X Y →ₗ[k] C1 X Y where
  toFun f p := Y.arr p.1 p.2.1 p.2.2 ∘ₗ f p.1 - f p.2.1 ∘ₗ X.arr p.1 p.2.1 p.2.2
  map_add' f g := by ext p x; simp; abel
  map_smul' c f := by ext p x; simp [smul_sub]

@[simp] lemma delta_apply (X Y : Rep k B0) (f : C0 X Y) (p : Arrow B0) :
    delta X Y f p = Y.arr p.1 p.2.1 p.2.2 ∘ₗ f p.1 - f p.2.1 ∘ₗ X.arr p.1 p.2.1 p.2.2 := rfl

/-- `Hom(X, Y) = ker δ`: families of linear maps commuting with the arrows. -/
abbrev HomSp (X Y : Rep k B0) := LinearMap.ker (delta X Y)

/-- `Ext¹(X, Y) = coker δ`. -/
abbrev ExtSp (X Y : Rep k B0) := C1 X Y ⧸ LinearMap.range (delta X Y)

/-- `dim Hom(X, Y)`. -/
noncomputable def homDim (X Y : Rep k B0) : ℕ := finrank k (HomSp X Y)

/-- `dim Ext¹(X, Y)`. -/
noncomputable def extDim1 (X Y : Rep k B0) : ℕ := finrank k (ExtSp X Y)

/-- An exceptional representation ([CB92]): `End X = k` and `Ext¹(X, X) = 0`. -/
def IsExc (X : Rep k B0) : Prop := homDim X X = 1 ∧ extDim1 X X = 0

instance (X Y : Rep k B0) : FiniteDimensional k (C0 X Y) := inferInstance
instance (X Y : Rep k B0) : FiniteDimensional k (C1 X Y) := inferInstance
instance (X Y : Rep k B0) : FiniteDimensional k (HomSp X Y) := inferInstance
instance (X Y : Rep k B0) : FiniteDimensional k (ExtSp X Y) := inferInstance

lemma mem_HomSp {X Y : Rep k B0} {f : C0 X Y} :
    f ∈ HomSp X Y ↔ ∀ i j (a : Fin (B0 i j).toNat), Y.arr i j a ∘ₗ f i = f j ∘ₗ X.arr i j a := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i j a
    exact sub_eq_zero.1 (congrFun h ⟨i, j, a⟩)
  · intro h
    funext p
    exact sub_eq_zero.2 (h p.1 p.2.1 p.2.2)

/-- The naturality square of a morphism, applied to a vector. -/
lemma HomSp.comm {X Y : Rep k B0} (f : HomSp X Y) (i j : Fin n) (a : Fin (B0 i j).toNat)
    (x : X.V i) : Y.arr i j a (f.1 i x) = f.1 j (X.arr i j a x) :=
  LinearMap.congr_fun (mem_HomSp.1 f.2 i j a) x

/-! ### Morphisms: identity and composition -/

/-- The identity morphism. -/
def HomSp.id (X : Rep k B0) : HomSp X X :=
  ⟨fun _ => LinearMap.id, mem_HomSp.2 fun _ _ _ => rfl⟩

@[simp] lemma HomSp.id_apply (X : Rep k B0) (i : Fin n) : (HomSp.id X).1 i = LinearMap.id := rfl

/-- Composition `g ∘ f` of morphisms. -/
def HomSp.comp {X Y Z : Rep k B0} (g : HomSp Y Z) (f : HomSp X Y) : HomSp X Z :=
  ⟨fun i => g.1 i ∘ₗ f.1 i, mem_HomSp.2 fun i j a => by
    rw [← LinearMap.comp_assoc, mem_HomSp.1 g.2, LinearMap.comp_assoc, mem_HomSp.1 f.2,
      LinearMap.comp_assoc]⟩

@[simp] lemma HomSp.comp_apply {X Y Z : Rep k B0} (g : HomSp Y Z) (f : HomSp X Y) (i : Fin n) :
    (HomSp.comp g f).1 i = g.1 i ∘ₗ f.1 i := rfl

lemma HomSp.comp_id {X Y : Rep k B0} (f : HomSp X Y) : HomSp.comp f (HomSp.id X) = f := rfl

lemma HomSp.id_comp {X Y : Rep k B0} (f : HomSp X Y) : HomSp.comp (HomSp.id Y) f = f := rfl

lemma HomSp.comp_assoc {W X Y Z : Rep k B0} (h : HomSp Y Z) (g : HomSp X Y) (f : HomSp W X) :
    HomSp.comp (HomSp.comp h g) f = HomSp.comp h (HomSp.comp g f) := rfl

/-- Composition is bilinear. -/
def HomSp.compL (X Y Z : Rep k B0) : HomSp Y Z →ₗ[k] HomSp X Y →ₗ[k] HomSp X Z :=
  LinearMap.mk₂ k HomSp.comp
    (fun g g' f => by ext i x; simp [HomSp.comp])
    (fun c g f => by ext i x; simp [HomSp.comp])
    (fun g f f' => by ext i x; simp [HomSp.comp])
    (fun c g f => by ext i x; simp [HomSp.comp])

@[simp] lemma HomSp.compL_apply {X Y Z : Rep k B0} (g : HomSp Y Z) (f : HomSp X Y) :
    HomSp.compL X Y Z g f = HomSp.comp g f := rfl

/-! ### Short exact sequences -/

/-- A short exact sequence `0 → A → B → C → 0`, vertexwise. -/
structure SES (A B C : Rep k B0) where
  /-- The monomorphism `A → B`. -/
  f : HomSp A B
  /-- The epimorphism `B → C`. -/
  g : HomSp B C
  inj : ∀ i, Function.Injective (f.1 i)
  surj : ∀ i, Function.Surjective (g.1 i)
  exact : ∀ i, Function.Exact (f.1 i) (g.1 i)

/-! ### Functoriality of Ringel's complex (interface for the long exact sequences, M2)

For a fixed source `X`, postcomposition with `φ : C0 Y Z` gives `postC0 X φ : C0 X Y → C0 X Z`
and `postC1 X φ : C1 X Y → C1 X Z`. For a fixed target `Y`, precomposition with `ψ : C0 W X`
gives `preC0 Y ψ : C0 X Y → C0 W Y` and `preC1 Y ψ : C1 X Y → C1 W Y`. When `φ`, `ψ` are
morphisms these commute with `δ`, so they induce maps on `Hom` and `Ext¹`. -/

section Functoriality

variable (X : Rep k B0) {Y Z : Rep k B0}

/-- Postcomposition with a family of linear maps `φ`, in degree `0`. -/
def postC0 (φ : C0 Y Z) : C0 X Y →ₗ[k] C0 X Z where
  toFun f i := φ i ∘ₗ f i
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

/-- Postcomposition with a family of linear maps `φ`, in degree `1`. -/
def postC1 (φ : C0 Y Z) : C1 X Y →ₗ[k] C1 X Z where
  toFun h p := φ p.2.1 ∘ₗ h p
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

@[simp] lemma postC0_apply (φ : C0 Y Z) (f : C0 X Y) (i : Fin n) :
    postC0 X φ f i = φ i ∘ₗ f i := rfl

@[simp] lemma postC1_apply (φ : C0 Y Z) (h : C1 X Y) (p : Arrow B0) :
    postC1 X φ h p = φ p.2.1 ∘ₗ h p := rfl

/-- Postcomposition with a morphism commutes with `δ`. -/
lemma delta_comp_postC0 {φ : C0 Y Z} (hφ : φ ∈ HomSp Y Z) :
    delta X Z ∘ₗ postC0 X φ = postC1 X φ ∘ₗ delta X Y := by
  refine LinearMap.ext fun f => funext fun p => LinearMap.ext fun x => ?_
  have := LinearMap.congr_fun (mem_HomSp.1 hφ p.1 p.2.1 p.2.2) (f p.1 x)
  simp only [LinearMap.comp_apply, delta_apply, postC0_apply, postC1_apply, LinearMap.sub_apply,
    map_sub] at this ⊢
  rw [this]

/-- `Hom(X, -)` on morphisms: postcomposition. -/
def homPost (φ : HomSp Y Z) : HomSp X Y →ₗ[k] HomSp X Z :=
  (postC0 X φ.1).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [← LinearMap.comp_apply, delta_comp_postC0 X φ.2, LinearMap.comp_apply, hf, map_zero]

@[simp] lemma homPost_apply (φ : HomSp Y Z) (f : HomSp X Y) :
    homPost X φ f = HomSp.comp φ f := rfl

/-- `Ext¹(X, -)` on morphisms. -/
def extPost (φ : HomSp Y Z) : ExtSp X Y →ₗ[k] ExtSp X Z :=
  Submodule.mapQ _ _ (postC1 X φ.1) fun h hh => by
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hh
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← delta_comp_postC0 X φ.2]
    exact LinearMap.mem_range_self _ _

@[simp] lemma extPost_mk (φ : HomSp Y Z) (h : C1 X Y) :
    extPost X φ (Submodule.Quotient.mk h) = Submodule.Quotient.mk (postC1 X φ.1 h) := rfl

end Functoriality

section FunctorialityPre

variable (Y : Rep k B0) {W X : Rep k B0}

/-- Precomposition with a family of linear maps `ψ`, in degree `0`. -/
def preC0 (ψ : C0 W X) : C0 X Y →ₗ[k] C0 W Y where
  toFun f i := f i ∘ₗ ψ i
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

/-- Precomposition with a family of linear maps `ψ`, in degree `1`. -/
def preC1 (ψ : C0 W X) : C1 X Y →ₗ[k] C1 W Y where
  toFun h p := h p ∘ₗ ψ p.1
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

@[simp] lemma preC0_apply (ψ : C0 W X) (f : C0 X Y) (i : Fin n) :
    preC0 Y ψ f i = f i ∘ₗ ψ i := rfl

@[simp] lemma preC1_apply (ψ : C0 W X) (h : C1 X Y) (p : Arrow B0) :
    preC1 Y ψ h p = h p ∘ₗ ψ p.1 := rfl

/-- Precomposition with a morphism commutes with `δ`. -/
lemma delta_comp_preC0 {ψ : C0 W X} (hψ : ψ ∈ HomSp W X) :
    delta W Y ∘ₗ preC0 Y ψ = preC1 Y ψ ∘ₗ delta X Y := by
  refine LinearMap.ext fun f => funext fun p => LinearMap.ext fun x => ?_
  have := LinearMap.congr_fun (mem_HomSp.1 hψ p.1 p.2.1 p.2.2) x
  simp only [LinearMap.comp_apply, delta_apply, preC0_apply, preC1_apply, LinearMap.sub_apply]
    at this ⊢
  rw [this]

/-- `Hom(-, Y)` on morphisms: precomposition. -/
def homPre (ψ : HomSp W X) : HomSp X Y →ₗ[k] HomSp W Y :=
  (preC0 Y ψ.1).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [← LinearMap.comp_apply, delta_comp_preC0 Y ψ.2, LinearMap.comp_apply, hf, map_zero]

@[simp] lemma homPre_apply (ψ : HomSp W X) (f : HomSp X Y) :
    homPre Y ψ f = HomSp.comp f ψ := rfl

/-- `Ext¹(-, Y)` on morphisms. -/
def extPre (ψ : HomSp W X) : ExtSp X Y →ₗ[k] ExtSp W Y :=
  Submodule.mapQ _ _ (preC1 Y ψ.1) fun h hh => by
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hh
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← delta_comp_preC0 Y ψ.2]
    exact LinearMap.mem_range_self _ _

@[simp] lemma extPre_mk (ψ : HomSp W X) (h : C1 X Y) :
    extPre Y ψ (Submodule.Quotient.mk h) = Submodule.Quotient.mk (preC1 Y ψ.1 h) := rfl

end FunctorialityPre

/-! ### Exactness of the rows of Ringel's complex (interface for M2)

Over a field `Hom_k(V, -)` and `Hom_k(-, V)` are exact, so a short exact sequence
`0 → A → B → C → 0` gives short exact sequences of Ringel complexes
`0 → C•(X, A) → C•(X, B) → C•(X, C) → 0` and `0 → C•(C, Y) → C•(B, Y) → C•(A, Y) → 0`. With
`delta_comp_postC0` / `delta_comp_preC0` these are the inputs of Mathlib's snake lemma
(`Mathlib/Algebra/Module/SnakeLemma.lean`). -/

section Rows

section Generic

variable {V M₁ M₂ M₃ : Type*} [AddCommGroup V] [Module k V] [AddCommGroup M₁] [Module k M₁]
  [AddCommGroup M₂] [Module k M₂] [AddCommGroup M₃] [Module k M₃]
  {f : M₁ →ₗ[k] M₂} {g : M₂ →ₗ[k] M₃}

lemma postcomp_injective (hf : Function.Injective f) :
    Function.Injective fun h : V →ₗ[k] M₁ => f ∘ₗ h :=
  fun _ _ e => LinearMap.ext fun v => hf (LinearMap.congr_fun e v)

lemma postcomp_exact (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (fun h : V →ₗ[k] M₁ => f ∘ₗ h) (fun h : V →ₗ[k] M₂ => g ∘ₗ h) := by
  intro h
  constructor
  · intro hh
    have hr : ∀ v, h v ∈ LinearMap.range f := fun v =>
      (hfg (h v)).1 (LinearMap.congr_fun hh v)
    refine ⟨(LinearEquiv.ofInjective f hf).symm ∘ₗ LinearMap.codRestrict _ h hr, ?_⟩
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply]
    exact LinearEquiv.ofInjective_symm_apply (f := f) (h := hf) (⟨h v, hr v⟩ : LinearMap.range f)
  · rintro ⟨h', rfl⟩
    exact LinearMap.ext fun v => hfg.apply_apply_eq_zero (h' v)

lemma postcomp_surjective (hg : Function.Surjective g) :
    Function.Surjective fun h : V →ₗ[k] M₂ => g ∘ₗ h := fun h =>
  Module.projective_lifting_property g h hg

lemma precomp_injective (hg : Function.Surjective g) :
    Function.Injective fun h : M₃ →ₗ[k] V => h ∘ₗ g :=
  LinearMap.lcomp_injective_of_surjective (S := k) (N := V) g hg

lemma precomp_exact (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (fun h : M₃ →ₗ[k] V => h ∘ₗ g) (fun h : M₂ →ₗ[k] V => h ∘ₗ f) :=
  LinearMap.exact_lcomp_of_exact_of_surjective V hfg hg

lemma precomp_surjective (hf : Function.Injective f) :
    Function.Surjective fun h : M₂ →ₗ[k] V => h ∘ₗ f := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.2 hf)
  intro h
  refine ⟨h ∘ₗ r, ?_⟩
  change (h ∘ₗ r) ∘ₗ f = h
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

end Generic

/-- Componentwise exact maps of families are exact. -/
lemma exact_piMap {ι : Type*} {A B C : ι → Type*} [∀ i, Zero (C i)] {F : ∀ i, A i → B i}
    {G : ∀ i, B i → C i} (h : ∀ i, Function.Exact (F i) (G i)) :
    Function.Exact (Pi.map F) (Pi.map G) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun i => (h i (y i)).1 (congrFun hy i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (h i (F i (x i))).2 ⟨x i, rfl⟩

variable {A B C : Rep k B0} (E : SES A B C)

lemma SES.postC0_injective (X : Rep k B0) : Function.Injective (postC0 X E.f.1) :=
  Function.Injective.piMap fun i => postcomp_injective (E.inj i)

lemma SES.postC0_exact (X : Rep k B0) : Function.Exact (postC0 X E.f.1) (postC0 X E.g.1) :=
  exact_piMap fun i => postcomp_exact (E.inj i) (E.exact i)

lemma SES.postC0_surjective (X : Rep k B0) : Function.Surjective (postC0 X E.g.1) :=
  Function.Surjective.piMap fun i => postcomp_surjective (E.surj i)

lemma SES.postC1_injective (X : Rep k B0) : Function.Injective (postC1 X E.f.1) :=
  Function.Injective.piMap fun p => postcomp_injective (E.inj p.2.1)

lemma SES.postC1_exact (X : Rep k B0) : Function.Exact (postC1 X E.f.1) (postC1 X E.g.1) :=
  exact_piMap fun p => postcomp_exact (E.inj p.2.1) (E.exact p.2.1)

lemma SES.postC1_surjective (X : Rep k B0) : Function.Surjective (postC1 X E.g.1) :=
  Function.Surjective.piMap fun p => postcomp_surjective (E.surj p.2.1)

lemma SES.preC0_injective (Y : Rep k B0) : Function.Injective (preC0 Y E.g.1) :=
  Function.Injective.piMap fun i => precomp_injective (E.surj i)

lemma SES.preC0_exact (Y : Rep k B0) : Function.Exact (preC0 Y E.g.1) (preC0 Y E.f.1) :=
  exact_piMap fun i => precomp_exact (E.surj i) (E.exact i)

lemma SES.preC0_surjective (Y : Rep k B0) : Function.Surjective (preC0 Y E.f.1) :=
  Function.Surjective.piMap fun i => precomp_surjective (E.inj i)

lemma SES.preC1_injective (Y : Rep k B0) : Function.Injective (preC1 Y E.g.1) :=
  Function.Injective.piMap fun p => precomp_injective (E.surj p.1)

lemma SES.preC1_exact (Y : Rep k B0) : Function.Exact (preC1 Y E.g.1) (preC1 Y E.f.1) :=
  exact_piMap fun p => precomp_exact (E.surj p.1) (E.exact p.1)

lemma SES.preC1_surjective (Y : Rep k B0) : Function.Surjective (preC1 Y E.f.1) :=
  Function.Surjective.piMap fun p => precomp_surjective (E.inj p.1)

/-- Dimension vectors are additive on short exact sequences. -/
theorem SES.dimv_eq (E : SES A B C) : B.dimv = A.dimv + C.dimv := by
  funext i
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.g.1 i)
  rw [LinearMap.range_eq_top.2 (E.surj i), finrank_top, (E.exact i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (E.inj i)] at h1
  simp only [Rep.dimv, Pi.add_apply]
  omega

end Rows

/-! ### Dimension counts -/

section LinAlg

variable {M₀ M₁ N₀ N₁ : Type*} [AddCommGroup M₀] [Module k M₀] [AddCommGroup M₁] [Module k M₁]
  [AddCommGroup N₀] [Module k N₀] [AddCommGroup N₁] [Module k N₁]
  [FiniteDimensional k M₀] [FiniteDimensional k M₁]

/-- Rank–nullity for a map and its cokernel: `dim coker d = dim M₁ - dim M₀ + dim ker d`. -/
lemma finrank_coker_eq (d : M₀ →ₗ[k] M₁) :
    (finrank k (M₁ ⧸ LinearMap.range d) : ℤ) =
      finrank k M₁ - finrank k M₀ + finrank k (LinearMap.ker d) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
  have h2 := LinearMap.finrank_range_add_finrank_ker d
  omega

omit [FiniteDimensional k M₀] [FiniteDimensional k M₁] in
/-- Kernels of maps related by linear equivalences have the same dimension. -/
lemma finrank_ker_eq_of_comm (d : M₀ →ₗ[k] M₁) (d' : N₀ →ₗ[k] N₁) (e₀ : M₀ ≃ₗ[k] N₀)
    (e₁ : M₁ ≃ₗ[k] N₁) (h : ∀ x, e₁ (d x) = d' (e₀ x)) :
    finrank k (LinearMap.ker d) = finrank k (LinearMap.ker d') := by
  have hmap : (LinearMap.ker d).map (e₀ : M₀ →ₗ[k] N₀) = LinearMap.ker d' := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    have := h (e₀.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this, LinearEquiv.map_eq_zero_iff]
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Cokernels of maps related by linear equivalences have the same dimension. -/
lemma finrank_coker_eq_of_comm [FiniteDimensional k N₀] [FiniteDimensional k N₁]
    (d : M₀ →ₗ[k] M₁) (d' : N₀ →ₗ[k] N₁) (e₀ : M₀ ≃ₗ[k] N₀)
    (e₁ : M₁ ≃ₗ[k] N₁) (h : ∀ x, e₁ (d x) = d' (e₀ x)) :
    finrank k (M₁ ⧸ LinearMap.range d) = finrank k (N₁ ⧸ LinearMap.range d') := by
  have h1 := finrank_coker_eq d
  have h2 := finrank_coker_eq d'
  have h3 := finrank_ker_eq_of_comm d d' e₀ e₁ h
  have h4 := e₀.finrank_eq
  have h5 := e₁.finrank_eq
  omega

/-- The kernel of a diagonal map `d^ι` is `(ker d)^ι`. -/
def kerPiMapEquiv (d : M₀ →ₗ[k] M₁) (ι : Type*) :
    LinearMap.ker (LinearMap.piMap fun _ : ι => d) ≃ₗ[k] (ι → LinearMap.ker d) where
  toFun x c := ⟨x.1 c, by
    have hx := x.2
    rw [LinearMap.mem_ker] at hx ⊢
    exact congrFun hx c⟩
  invFun y := ⟨fun c => (y c).1, by
    rw [LinearMap.mem_ker]
    funext c
    exact (y c).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_fun (ι : Type*) [Fintype ι] (M : Type*) [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] : finrank k (ι → M) = Fintype.card ι * finrank k M := by
  rw [Module.finrank_pi_fintype]
  simp

omit [FiniteDimensional k M₁] in
lemma finrank_ker_piMap (d : M₀ →ₗ[k] M₁) (ι : Type*) [Fintype ι] :
    finrank k (LinearMap.ker (LinearMap.piMap fun _ : ι => d)) =
      Fintype.card ι * finrank k (LinearMap.ker d) := by
  rw [(kerPiMapEquiv d ι).finrank_eq, finrank_fun]

lemma finrank_coker_piMap (d : M₀ →ₗ[k] M₁) (ι : Type*) [Fintype ι] :
    finrank k ((ι → M₁) ⧸ LinearMap.range (LinearMap.piMap fun _ : ι => d)) =
      Fintype.card ι * finrank k (M₁ ⧸ LinearMap.range d) := by
  have h1 := finrank_coker_eq (LinearMap.piMap fun _ : ι => d)
  have h2 := finrank_coker_eq d
  rw [finrank_ker_piMap, finrank_fun, finrank_fun] at h1
  zify
  rw [h1, h2]
  push_cast
  ring

end LinAlg

lemma finrank_C0 (X Y : Rep k B0) :
    finrank k (C0 X Y) = ∑ i, finrank k (X.V i) * finrank k (Y.V i) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_linearMap]

lemma finrank_C1 (X Y : Rep k B0) :
    finrank k (C1 X Y) =
      ∑ i, ∑ j, (B0 i j).toNat * (finrank k (X.V i) * finrank k (Y.V j)) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_linearMap]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ _a : Fin (B0 i j).toNat, finrank k (X.V i) * finrank k (Y.V j)
  · rfl
  · simp

lemma homDim_add_finrank_range (X Y : Rep k B0) :
    homDim X Y + finrank k (LinearMap.range (delta X Y)) = finrank k (C0 X Y) := by
  rw [homDim, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

lemma extDim1_add_finrank_range (X Y : Rep k B0) :
    extDim1 X Y + finrank k (LinearMap.range (delta X Y)) = finrank k (C1 X Y) :=
  Submodule.finrank_quotient_add_finrank _

/-- `dim Ext¹(X, Y) = dim Hom(X, Y) - dim C0 + dim C1`. -/
lemma extDim1_eq (X Y : Rep k B0) :
    (extDim1 X Y : ℤ) = homDim X Y - finrank k (C0 X Y) + finrank k (C1 X Y) := by
  have h1 := homDim_add_finrank_range X Y
  have h2 := extDim1_add_finrank_range X Y
  omega

/-- **Euler formula**, for any `B0`:
`dim Hom(X, Y) - dim Ext¹(X, Y) = Σᵢ xᵢ yᵢ - Σ_{i,j} (B0 i j)₊ xᵢ yⱼ`. -/
theorem euler_general (X Y : Rep k B0) :
    (homDim X Y : ℤ) - extDim1 X Y =
      ∑ i, X.dimv i * Y.dimv i - ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (X.dimv i * Y.dimv j) := by
  have h1 := homDim_add_finrank_range X Y
  have h2 := extDim1_add_finrank_range X Y
  have h3 := finrank_C0 X Y
  have h4 := finrank_C1 X Y
  have e3 : (finrank k (C0 X Y) : ℤ) = ∑ i, X.dimv i * Y.dimv i := by
    rw [h3]; push_cast; rfl
  have e4 : (finrank k (C1 X Y) : ℤ) =
      ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (X.dimv i * Y.dimv j) := by
    rw [h4]; push_cast; rfl
  rw [← e3, ← e4]
  omega

/-- For skew upper labelled `B0`, `companion B0 = 1 - (B0)₊` entrywise. -/
lemma companion_eq_sub_toNat (hskew : IsSkew B0) (hup : UpperLabelled B0) (a b : Fin n) :
    companion B0 a b = (if a = b then 1 else 0) - ((B0 a b).toNat : ℤ) := by
  unfold companion
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_lt h), Int.toNat_of_nonneg (hup a b h)]
    ring
  · have : B0 a a = 0 := by have := hskew a a; omega
    simp [this]
  · have h0 : B0 a b ≤ 0 := by have := hup b a h; have := hskew b a; omega
    rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_gt h),
      Int.toNat_of_nonpos h0]
    simp

/-- **Euler formula** (M1): `dim Hom(X, Y) - dim Ext¹(X, Y) = χ(dim X, dim Y)`. -/
theorem euler (hskew : IsSkew B0) (hup : UpperLabelled B0) (X Y : Rep k B0) :
    (homDim X Y : ℤ) - extDim1 X Y = bil (companion B0) X.dimv Y.dimv := by
  rw [euler_general]
  simp only [bil, dotProduct, Matrix.mulVec, companion_eq_sub_toNat hskew hup, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Isomorphic representations have the same `Hom` and `Ext¹` dimensions -/

/-- An isomorphism of representations: vertexwise linear equivalences commuting with the arrows. -/
structure RepIso (X Y : Rep k B0) where
  /-- The linear equivalence at vertex `i`. -/
  e : ∀ i, X.V i ≃ₗ[k] Y.V i
  comm : ∀ i j (a : Fin (B0 i j).toNat) (x : X.V i), Y.arr i j a (e i x) = e j (X.arr i j a x)

/-- The identity isomorphism. -/
def RepIso.refl (X : Rep k B0) : RepIso X X := ⟨fun _ => LinearEquiv.refl k _, fun _ _ _ _ => rfl⟩

/-- The inverse isomorphism. -/
def RepIso.symm {X Y : Rep k B0} (e : RepIso X Y) : RepIso Y X where
  e i := (e.e i).symm
  comm i j a y := by
    rw [LinearEquiv.eq_symm_apply, ← e.comm, LinearEquiv.apply_symm_apply]

lemma RepIso.dimv_eq {X Y : Rep k B0} (e : RepIso X Y) : X.dimv = Y.dimv :=
  funext fun i => by simp only [Rep.dimv, (e.e i).finrank_eq]

section Iso

variable {X X' Y Y' : Rep k B0} (eX : RepIso X X') (eY : RepIso Y Y')

/-- Transport of `C0` along isomorphisms. -/
def isoE0 : C0 X Y ≃ₗ[k] C0 X' Y' where
  toFun f i := (eY.e i : Y.V i →ₗ[k] Y'.V i) ∘ₗ f i ∘ₗ ((eX.e i).symm : X'.V i →ₗ[k] X.V i)
  invFun g i := ((eY.e i).symm : Y'.V i →ₗ[k] Y.V i) ∘ₗ g i ∘ₗ (eX.e i : X.V i →ₗ[k] X'.V i)
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp
  left_inv f := by ext i x; simp
  right_inv g := by ext i x; simp

/-- Transport of `C1` along isomorphisms. -/
def isoE1 : C1 X Y ≃ₗ[k] C1 X' Y' where
  toFun f p := (eY.e p.2.1 : Y.V p.2.1 →ₗ[k] Y'.V p.2.1) ∘ₗ f p ∘ₗ
    ((eX.e p.1).symm : X'.V p.1 →ₗ[k] X.V p.1)
  invFun g p := ((eY.e p.2.1).symm : Y'.V p.2.1 →ₗ[k] Y.V p.2.1) ∘ₗ g p ∘ₗ
    (eX.e p.1 : X.V p.1 →ₗ[k] X'.V p.1)
  map_add' f g := by ext p x; simp
  map_smul' c f := by ext p x; simp
  left_inv f := by ext p x; simp
  right_inv g := by ext p x; simp

lemma iso_comm (f : C0 X Y) : isoE1 eX eY (delta X Y f) = delta X' Y' (isoE0 eX eY f) := by
  funext p
  refine LinearMap.ext fun y => ?_
  obtain ⟨i, j, a⟩ := p
  have h1 := eY.comm i j a (f i ((eX.e i).symm y))
  have h2 : (eX.e j).symm (X'.arr i j a y) = X.arr i j a ((eX.e i).symm y) := by
    rw [LinearEquiv.symm_apply_eq, ← eX.comm, LinearEquiv.apply_symm_apply]
  simp only [isoE1, isoE0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, delta_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub, h1, h2]

include eX eY in
theorem homDim_congr : homDim X Y = homDim X' Y' :=
  finrank_ker_eq_of_comm _ _ (isoE0 eX eY) (isoE1 eX eY) (iso_comm eX eY)

include eX eY in
theorem extDim1_congr : extDim1 X Y = extDim1 X' Y' :=
  finrank_coker_eq_of_comm _ _ (isoE0 eX eY) (isoE1 eX eY) (iso_comm eX eY)

end Iso

/-! ### Simple representations -/

/-- The simple representation at `i`. -/
def simpleRep (i : Fin n) : Rep k B0 where
  V j := Fin (if j = i then 1 else 0) → k
  arr _ _ _ := 0

@[simp] lemma simpleRep_arr (i a b : Fin n) (c : Fin (B0 a b).toNat) :
    (simpleRep (k := k) (B0 := B0) i).arr a b c = 0 := rfl

lemma finrank_simpleRep (i j : Fin n) :
    finrank k ((simpleRep (k := k) (B0 := B0) i).V j) = if j = i then 1 else 0 :=
  Module.finrank_fin_fun k

theorem dimv_simpleRep (i : Fin n) : (simpleRep (k := k) (B0 := B0) i).dimv = simple i := by
  ext j
  simp only [Rep.dimv, finrank_simpleRep, simple, Pi.single_apply]
  split_ifs <;> simp

lemma delta_simpleRep (i j : Fin n) :
    delta (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = 0 := by
  refine LinearMap.ext fun f => funext fun p => LinearMap.ext fun x => ?_
  simp [delta_apply]

theorem homDim_simple (i j : Fin n) :
    homDim (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = if i = j then 1 else 0 := by
  have h := homDim_add_finrank_range (simpleRep (k := k) (B0 := B0) i) (simpleRep j)
  rw [delta_simpleRep, LinearMap.range_zero, finrank_bot, add_zero, finrank_C0] at h
  rw [h]
  simp only [finrank_simpleRep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem extDim1_simple (i j : Fin n) :
    extDim1 (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = (B0 i j).toNat := by
  have h := extDim1_add_finrank_range (simpleRep (k := k) (B0 := B0) i) (simpleRep j)
  rw [delta_simpleRep, LinearMap.range_zero, finrank_bot, add_zero, finrank_C1] at h
  rw [h]
  simp only [finrank_simpleRep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem isExc_simpleRep (hskew : IsSkew B0) (i : Fin n) :
    IsExc (simpleRep (k := k) (B0 := B0) i) := by
  refine ⟨by simp [homDim_simple], ?_⟩
  rw [extDim1_simple]
  have : B0 i i = 0 := by have := hskew i i; omega
  simp [this]

/-! ### Powers `X^p` -/

/-- `X^p = X ⊕ ⋯ ⊕ X` (`p` copies). -/
def Rep.pow (X : Rep k B0) (p : ℕ) : Rep k B0 where
  V j := Fin p → X.V j
  arr i j a := LinearMap.piMap fun _ => X.arr i j a

lemma Rep.pow_arr_single (X : Rep k B0) (p : ℕ) (i j : Fin n) (a : Fin (B0 i j).toNat)
    (c : Fin p) (x : X.V i) :
    (X.pow p).arr i j a (Pi.single c x) = Pi.single c (X.arr i j a x) := by
  funext c'
  change X.arr i j a ((Pi.single c x : Fin p → X.V i) c') =
    (Pi.single c (X.arr i j a x) : Fin p → X.V j) c'
  rcases eq_or_ne c' c with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

theorem dimv_pow (X : Rep k B0) (p : ℕ) : (X.pow p).dimv = (p : ℤ) • X.dimv := by
  ext j
  simp only [Rep.dimv, Pi.smul_apply, smul_eq_mul]
  change ((finrank k (Fin p → X.V j) : ℕ) : ℤ) = _
  rw [finrank_fun, Fintype.card_fin]
  push_cast; rfl

section PowLeft

variable (X Y : Rep k B0) (p : ℕ)

/-- `C0(X^p, Y) ≃ C0(X, Y)^p`. -/
noncomputable def powLeftE0 : C0 (X.pow p) Y ≃ₗ[k] (Fin p → C0 X Y) where
  toFun f c i := (LinearMap.lsum k (fun _ : Fin p => X.V i) k).symm (f i) c
  invFun g i := LinearMap.lsum k (fun _ : Fin p => X.V i) k fun c => g c i
  map_add' f g := by ext c i x; rfl
  map_smul' r f := by ext c i x; rfl
  left_inv f := by
    funext i
    exact (LinearMap.lsum k (fun _ : Fin p => X.V i) k).apply_symm_apply (f i)
  right_inv g := by
    funext c i
    exact congrFun ((LinearMap.lsum k (fun _ : Fin p => X.V i) k).symm_apply_apply
      fun c => g c i) c

/-- `C1(X^p, Y) ≃ C1(X, Y)^p`. -/
noncomputable def powLeftE1 : C1 (X.pow p) Y ≃ₗ[k] (Fin p → C1 X Y) where
  toFun f c q := (LinearMap.lsum k (fun _ : Fin p => X.V q.1) k).symm (f q) c
  invFun g q := LinearMap.lsum k (fun _ : Fin p => X.V q.1) k fun c => g c q
  map_add' f g := by ext c i x; rfl
  map_smul' r f := by ext c i x; rfl
  left_inv f := by
    funext q
    exact (LinearMap.lsum k (fun _ : Fin p => X.V q.1) k).apply_symm_apply (f q)
  right_inv g := by
    funext c q
    exact congrFun ((LinearMap.lsum k (fun _ : Fin p => X.V q.1) k).symm_apply_apply
      fun c => g c q) c

lemma powLeft_comm (f : C0 (X.pow p) Y) :
    powLeftE1 X Y p (delta (X.pow p) Y f) =
      LinearMap.piMap (fun _ : Fin p => delta X Y) (powLeftE0 X Y p f) := by
  funext c q
  ext x
  change (delta (X.pow p) Y f q) (Pi.single c x) = Y.arr q.1 q.2.1 q.2.2 (f q.1 (Pi.single c x)) -
    f q.2.1 (Pi.single c (X.arr q.1 q.2.1 q.2.2 x))
  rw [delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Rep.pow_arr_single]

end PowLeft

section PowRight

variable (X Y : Rep k B0) (p : ℕ)

/-- `C0(X, Y^p) ≃ C0(X, Y)^p`. -/
def powRightE0 : C0 X (Y.pow p) ≃ₗ[k] (Fin p → C0 X Y) where
  toFun f c i := LinearMap.proj c ∘ₗ f i
  invFun g i := LinearMap.pi fun c => g c i
  map_add' f g := by ext c i x; simp
  map_smul' r f := by ext c i x; simp
  left_inv f := rfl
  right_inv g := rfl

/-- `C1(X, Y^p) ≃ C1(X, Y)^p`. -/
def powRightE1 : C1 X (Y.pow p) ≃ₗ[k] (Fin p → C1 X Y) where
  toFun f c q := LinearMap.proj c ∘ₗ f q
  invFun g q := LinearMap.pi fun c => g c q
  map_add' f g := by ext c i x; simp
  map_smul' r f := by ext c i x; simp
  left_inv f := rfl
  right_inv g := rfl

lemma powRight_comm (f : C0 X (Y.pow p)) :
    powRightE1 X Y p (delta X (Y.pow p) f) =
      LinearMap.piMap (fun _ : Fin p => delta X Y) (powRightE0 X Y p f) := by
  funext c q
  ext x
  rfl

end PowRight

theorem homDim_pow_left (X Y : Rep k B0) (p : ℕ) : homDim (X.pow p) Y = p * homDim X Y := by
  rw [homDim, finrank_ker_eq_of_comm _ _ (powLeftE0 X Y p) (powLeftE1 X Y p) (powLeft_comm X Y p),
    finrank_ker_piMap, Fintype.card_fin, homDim]

theorem homDim_pow_right (X Y : Rep k B0) (p : ℕ) : homDim X (Y.pow p) = p * homDim X Y := by
  rw [homDim,
    finrank_ker_eq_of_comm _ _ (powRightE0 X Y p) (powRightE1 X Y p) (powRight_comm X Y p),
    finrank_ker_piMap, Fintype.card_fin, homDim]

theorem extDim1_pow_left (X Y : Rep k B0) (p : ℕ) : extDim1 (X.pow p) Y = p * extDim1 X Y := by
  rw [extDim1,
    finrank_coker_eq_of_comm _ _ (powLeftE0 X Y p) (powLeftE1 X Y p) (powLeft_comm X Y p),
    finrank_coker_piMap, Fintype.card_fin, extDim1]

theorem extDim1_pow_right (X Y : Rep k B0) (p : ℕ) : extDim1 X (Y.pow p) = p * extDim1 X Y := by
  rw [extDim1,
    finrank_coker_eq_of_comm _ _ (powRightE0 X Y p) (powRightE1 X Y p) (powRight_comm X Y p),
    finrank_coker_piMap, Fintype.card_fin, extDim1]

/-! ### Shifted objects, triangles, exceptional sequences (BLUEPRINT §4.2) -/

variable (k B0) in
/-- Shifted representations: the object `X[s]` of `D^b(rep Q)`. -/
structure SRep where
  /-- The underlying representation. -/
  X : Rep k B0
  /-- The shift. -/
  s : ℤ

/-- `dim Ext^r(X[a], Y[b]) = dim Ext^{r-a+b}(X, Y)` (`Hom` in degree `0`, `Ext¹` in degree `1`,
`0` otherwise: the category is hereditary). -/
noncomputable def SRep.ext (A B : SRep k B0) (r : ℤ) : ℕ :=
  if r - A.s + B.s = 0 then homDim A.X B.X
  else if r - A.s + B.s = 1 then extDim1 A.X B.X else 0

/-- The class `[X[s]] = (-1)^s [X]` in `K₀ = ℤⁿ`. -/
noncomputable def SRep.cls (A : SRep k B0) : Vec n := ((-1 : ℤ) ^ A.s.natAbs) • A.X.dimv

/-- The shift `A[t]`. -/
def SRep.shift (A : SRep k B0) (t : ℤ) : SRep k B0 := ⟨A.X, A.s + t⟩

@[simp] lemma SRep.shift_X (A : SRep k B0) (t : ℤ) : (A.shift t).X = A.X := rfl
@[simp] lemma SRep.shift_s (A : SRep k B0) (t : ℤ) : (A.shift t).s = A.s + t := rfl

lemma SRep.ext_shift (A B : SRep k B0) (t r : ℤ) :
    (A.shift t).ext (B.shift t) r = A.ext B r := by
  simp only [SRep.ext, SRep.shift_s, SRep.shift_X]
  have e : r - (A.s + t) + (B.s + t) = r - A.s + B.s := by ring
  rw [e]

lemma SRep.ext_of_ne (A B : SRep k B0) (r : ℤ) (h0 : r - A.s + B.s ≠ 0)
    (h1 : r - A.s + B.s ≠ 1) : A.ext B r = 0 := by
  simp [SRep.ext, h0, h1]

/-- Distinguished triangles of shifted representations: rotations of short exact sequences
(`X → Y → Z → X[1]` rotates to `Y → Z → X[1] → Y[1]`). -/
inductive IsTri : SRep k B0 → SRep k B0 → SRep k B0 → Prop
  | ses {A B C : Rep k B0} (E : SES A B C) (s : ℤ) : IsTri ⟨A, s⟩ ⟨B, s⟩ ⟨C, s⟩
  | rot {X Y Z : SRep k B0} : IsTri X Y Z → IsTri Y Z ⟨X.X, X.s + 1⟩

/-- Exceptional sequence in `D^b` (positions `0 < … < m-1`). -/
def IsExcSeq {m : ℕ} (E : Fin m → SRep k B0) : Prop :=
  (∀ a, IsExc (E a).X) ∧ ∀ a b, a < b → homDim (E b).X (E a).X = 0 ∧ extDim1 (E b).X (E a).X = 0

/-- [ST, §1.1] noncrossing complete exceptional sequence, as an unordered family. -/
def IsNoncrossing (V : Fin n → SRep k B0) : Prop :=
  (∀ a, (V a).s = 0 ∨ (V a).s = -1) ∧
  (∃ τ : Equiv.Perm (Fin n), IsExcSeq (V ∘ τ)) ∧
  ∀ a b, a ≠ b → (V a).ext (V b) 0 = 0 ∧ (V a).ext (V b) (-1) = 0

end QuiverMutation.ST
