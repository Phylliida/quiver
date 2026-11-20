import QuiverMutation.ST.SubRep
import Mathlib.Algebra.Module.SnakeLemma

/-!
# Long exact sequences and triangles

Milestone M2. For a short exact sequence `E : 0 → A → B → C → 0` of representations:
* the **covariant 6-term exact sequence** (`X` fixed)
  `0 → Hom(X,A) → Hom(X,B) → Hom(X,C) → Ext¹(X,A) → Ext¹(X,B) → Ext¹(X,C) → 0`
  with maps `homPost X E.f`, `homPost X E.g`, `connPost E X`, `extPost X E.f`, `extPost X E.g`;
* the **contravariant 6-term exact sequence** (`Y` fixed)
  `0 → Hom(C,Y) → Hom(B,Y) → Hom(A,Y) → Ext¹(C,Y) → Ext¹(B,Y) → Ext¹(A,Y) → 0`
  with maps `homPre Y E.g`, `homPre Y E.f`, `connPre E Y`, `extPre Y E.g`, `extPre Y E.f`.

The connecting maps come from Mathlib's module snake lemma applied to the short exact rows of
Ringel complexes (M1). The extension class `E.extClass ∈ Ext¹(C, A)` is computed from any
vertexwise section (`SES.extClass_eq`), and the connecting maps are pullback / pushout of it:
`connPost E X ψ = extPre A ψ E.extClass` and `connPre E Y φ = - extPost C φ E.extClass`.

Also: functoriality of `Hom` and `Ext¹` in both variables, right exactness of `Ext¹`
(`extPost_surjective`, `extPre_surjective`: the category is hereditary), dimension inequalities,
and the triangle layer: `IsTri.ext_left`, `IsTri.ext_right`, `IsTri.cls` (BLUEPRINT §5 M2).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Linear algebra -/

section LinAlg

variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k U] [FiniteDimensional k V]
  [FiniteDimensional k W]

/-- Exactness at `V` bounds `dim V` by the dimensions of its neighbours. -/
lemma finrank_le_of_exact {f : U →ₗ[k] V} {g : V →ₗ[k] W} (h : Function.Exact f g) :
    finrank k V ≤ finrank k U + finrank k W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [h.linearMap_ker_eq] at h1
  have h2 := LinearMap.finrank_range_le f
  have h3 := Submodule.finrank_le (LinearMap.range g)
  omega

end LinAlg

/-! ### Generic diagram chases

A commutative diagram with exact rows
```
M₁ -f₁→ M₂ -f₂→ M₃
|i₁     |i₂     |i₃
N₁ -g₁→ N₂ -g₂→ N₃
```
induces maps on kernels (`LinearMap.restrict`) and cokernels (`Submodule.mapQ`). These are the
four exactness statements of the 6-term sequence that the module snake lemma does not cover. -/

section Chase

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂]
  [Module k M₂] [AddCommGroup M₃] [Module k M₃] [AddCommGroup N₁] [Module k N₁]
  [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]
  {i₁ : M₁ →ₗ[k] N₁} {i₂ : M₂ →ₗ[k] N₂} {i₃ : M₃ →ₗ[k] N₃}
  {f₁ : M₁ →ₗ[k] M₂} {f₂ : M₂ →ₗ[k] M₃} {g₁ : N₁ →ₗ[k] N₂} {g₂ : N₂ →ₗ[k] N₃}

lemma chase_ker_injective (hf₁ : Function.Injective f₁)
    (hp : ∀ x ∈ LinearMap.ker i₁, f₁ x ∈ LinearMap.ker i₂) :
    Function.Injective (f₁.restrict hp) :=
  fun _ _ h => Subtype.ext (hf₁ (congrArg Subtype.val h))

lemma chase_ker_exact (hf : Function.Exact f₁ f₂) (hg₁ : Function.Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁)
    (hp₁ : ∀ x ∈ LinearMap.ker i₁, f₁ x ∈ LinearMap.ker i₂)
    (hp₂ : ∀ x ∈ LinearMap.ker i₂, f₂ x ∈ LinearMap.ker i₃) :
    Function.Exact (f₁.restrict hp₁) (f₂.restrict hp₂) := by
  rintro ⟨y, hy⟩
  constructor
  · intro h
    have h' : f₂ y = 0 := congrArg Subtype.val h
    obtain ⟨x, rfl⟩ := (hf y).1 h'
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker] at hy ⊢
    apply hg₁
    rw [map_zero, ← LinearMap.comp_apply, h₁, LinearMap.comp_apply, hy]
  · rintro ⟨⟨x, hx⟩, hxy⟩
    apply Subtype.ext
    have : f₁ x = y := congrArg Subtype.val hxy
    change f₂ y = 0
    rw [← this]
    exact hf.apply_apply_eq_zero x

lemma chase_coker_exact (hg : Function.Exact g₁ g₂) (hf₂ : Function.Surjective f₂)
    (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂)
    (hq₁ : LinearMap.range i₁ ≤ (LinearMap.range i₂).comap g₁)
    (hq₂ : LinearMap.range i₂ ≤ (LinearMap.range i₃).comap g₂) :
    Function.Exact (Submodule.mapQ _ _ g₁ hq₁) (Submodule.mapQ _ _ g₂ hq₂) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro h
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨m₃, hm₃⟩ := h
    obtain ⟨m₂, rfl⟩ := hf₂ m₃
    have hmem : y - i₂ m₂ ∈ LinearMap.ker g₂ := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply g₂ i₂, h₂, LinearMap.comp_apply,
        hm₃, sub_self]
    obtain ⟨n₁, hn₁⟩ := (hg _).1 hmem
    refine ⟨Submodule.Quotient.mk n₁, ?_⟩
    rw [Submodule.mapQ_apply, hn₁, Submodule.Quotient.eq]
    exact ⟨-m₂, by rw [map_neg]; abel⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, hg.apply_apply_eq_zero,
      Submodule.Quotient.mk_zero]

lemma chase_coker_surjective (hg₂ : Function.Surjective g₂)
    (hq₂ : LinearMap.range i₂ ≤ (LinearMap.range i₃).comap g₂) :
    Function.Surjective (Submodule.mapQ _ _ g₂ hq₂) := by
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨y, rfl⟩ := hg₂ z
  exact ⟨Submodule.Quotient.mk y, rfl⟩

end Chase

/-! ### Right exactness of `Ext¹` (hereditary) and left exactness of `Hom` -/

section RightExact

variable {A B C : Rep k B0}

/-- `Ext¹(X, -)` takes vertexwise surjections to surjections. -/
theorem extPost_surjective (X : Rep k B0) (g : HomSp B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : Function.Surjective (extPost X g) :=
  chase_coker_surjective (i₂ := delta X B) (i₃ := delta X C)
    (Function.Surjective.piMap fun p => postcomp_surjective (hg p.2.1)) _

/-- `Ext¹(-, Y)` takes vertexwise injections to surjections. -/
theorem extPre_surjective (Y : Rep k B0) (f : HomSp A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : Function.Surjective (extPre Y f) :=
  chase_coker_surjective (i₂ := delta B Y) (i₃ := delta A Y)
    (Function.Surjective.piMap fun p => precomp_surjective (hf p.1)) _

/-- `Hom(X, -)` takes vertexwise injections to injections. -/
theorem homPost_injective (X : Rep k B0) (f : HomSp A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : Function.Injective (homPost X f) :=
  chase_ker_injective (i₁ := delta X A) (i₂ := delta X B)
    (Function.Injective.piMap fun i => postcomp_injective (hf i)) _

/-- `Hom(-, Y)` takes vertexwise surjections to injections. -/
theorem homPre_injective (Y : Rep k B0) (g : HomSp B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : Function.Injective (homPre Y g) :=
  chase_ker_injective (i₁ := delta C Y) (i₂ := delta B Y)
    (Function.Injective.piMap fun i => precomp_injective (hg i)) _

/-- `dim Ext¹(M, C) ≤ dim Ext¹(M, B)` for `B ↠ C` (right exactness; hereditary). -/
theorem extDim1_le_of_surjective (M : Rep k B0) (g : HomSp B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : extDim1 M C ≤ extDim1 M B :=
  LinearMap.finrank_le_finrank_of_surjective (extPost_surjective M g hg)

/-- `dim Ext¹(A, Y) ≤ dim Ext¹(B, Y)` for `A ↪ B` (right exactness; hereditary). -/
theorem extDim1_le_of_injective (Y : Rep k B0) (f : HomSp A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : extDim1 A Y ≤ extDim1 B Y :=
  LinearMap.finrank_le_finrank_of_surjective (extPre_surjective Y f hf)

/-- `dim Hom(M, A) ≤ dim Hom(M, B)` for `A ↪ B`. -/
theorem homDim_le_of_injective (M : Rep k B0) (f : HomSp A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : homDim M A ≤ homDim M B :=
  LinearMap.finrank_le_finrank_of_injective (homPost_injective M f hf)

/-- `dim Hom(C, Y) ≤ dim Hom(B, Y)` for `B ↠ C`. -/
theorem homDim_le_of_surjective (Y : Rep k B0) (g : HomSp B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : homDim C Y ≤ homDim B Y :=
  LinearMap.finrank_le_finrank_of_injective (homPre_injective Y g hg)

end RightExact

/-! ### The covariant 6-term exact sequence -/

section Covariant

variable {A B C : Rep k B0} (E : SES A B C) (X : Rep k B0)

/-- The connecting map `Hom(X, C) → Ext¹(X, A)` of `0 → A → B → C → 0` (snake lemma). -/
noncomputable def connPost : HomSp X C →ₗ[k] ExtSp X A :=
  SnakeLemma.δ' (delta X A) (delta X B) (delta X C) (postC0 X E.f.1) (postC0 X E.g.1)
    (E.postC0_exact X) (postC1 X E.f.1) (postC1 X E.g.1) (E.postC1_exact X)
    (delta_comp_postC0 X E.f.2).symm (delta_comp_postC0 X E.g.2).symm
    (HomSp X C).subtype (LinearMap.exact_subtype_ker_map _)
    (LinearMap.range (delta X A)).mkQ (LinearMap.exact_map_mkQ_range _)
    (E.postC0_surjective X) (E.postC1_injective X)

/-- Characterization of `connPost`: lift `ψ` to `β : C0 X B`, then `δβ = f ∘ α`; the value is
`[α]`. -/
lemma connPost_eq_mk (ψ : HomSp X C) (β : C0 X B) (hβ : postC0 X E.g.1 β = ψ.1) (α : C1 X A)
    (hα : postC1 X E.f.1 α = delta X B β) :
    connPost E X ψ = Submodule.Quotient.mk α :=
  SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ β hβ α hα

/-- (1) `0 → Hom(X, A) → Hom(X, B)`. -/
theorem SES.homPost_injective : Function.Injective (homPost X E.f) :=
  _root_.QuiverMutation.ST.homPost_injective X E.f E.inj

/-- (2) Exactness at `Hom(X, B)`. -/
theorem SES.exact_homPost : Function.Exact (homPost X E.f) (homPost X E.g) :=
  chase_ker_exact (E.postC0_exact X) (E.postC1_injective X) (delta_comp_postC0 X E.f.2).symm _ _

/-- (3) Exactness at `Hom(X, C)`. -/
theorem SES.exact_homPost_connPost : Function.Exact (homPost X E.g) (connPost E X) := by
  unfold connPost
  exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (HomSp X B).subtype
    (LinearMap.exact_subtype_ker_map _) _ _ _ _ _ _ (homPost X E.g) (by ext; rfl)
    (Submodule.injective_subtype _)

/-- (4) Exactness at `Ext¹(X, A)`. -/
theorem SES.exact_connPost_extPost : Function.Exact (connPost E X) (extPost X E.f) := by
  unfold connPost
  exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LinearMap.range (delta X B)).mkQ
    (LinearMap.exact_map_mkQ_range _) _ _ (extPost X E.f) (by ext; rfl)
    (Submodule.mkQ_surjective _)

/-- (5) Exactness at `Ext¹(X, B)`. -/
theorem SES.exact_extPost : Function.Exact (extPost X E.f) (extPost X E.g) :=
  chase_coker_exact (E.postC1_exact X) (E.postC0_surjective X) (delta_comp_postC0 X E.g.2).symm _ _

/-- (6) `Ext¹(X, B) → Ext¹(X, C) → 0`. -/
theorem SES.extPost_surjective : Function.Surjective (extPost X E.g) :=
  _root_.QuiverMutation.ST.extPost_surjective X E.g E.surj

end Covariant

/-! ### The contravariant 6-term exact sequence -/

section Contravariant

variable {A B C : Rep k B0} (E : SES A B C) (Y : Rep k B0)

/-- The connecting map `Hom(A, Y) → Ext¹(C, Y)` of `0 → A → B → C → 0` (snake lemma). -/
noncomputable def connPre : HomSp A Y →ₗ[k] ExtSp C Y :=
  SnakeLemma.δ' (delta C Y) (delta B Y) (delta A Y) (preC0 Y E.g.1) (preC0 Y E.f.1)
    (E.preC0_exact Y) (preC1 Y E.g.1) (preC1 Y E.f.1) (E.preC1_exact Y)
    (delta_comp_preC0 Y E.g.2).symm (delta_comp_preC0 Y E.f.2).symm
    (HomSp A Y).subtype (LinearMap.exact_subtype_ker_map _)
    (LinearMap.range (delta C Y)).mkQ (LinearMap.exact_map_mkQ_range _)
    (E.preC0_surjective Y) (E.preC1_injective Y)

/-- Characterization of `connPre`: extend `φ` to `χ : C0 B Y`, then `δχ = ξ ∘ g`; the value is
`[ξ]`. -/
lemma connPre_eq_mk (φ : HomSp A Y) (χ : C0 B Y) (hχ : preC0 Y E.f.1 χ = φ.1) (ξ : C1 C Y)
    (hξ : preC1 Y E.g.1 ξ = delta B Y χ) :
    connPre E Y φ = Submodule.Quotient.mk ξ :=
  SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ χ hχ ξ hξ

/-- (1) `0 → Hom(C, Y) → Hom(B, Y)`. -/
theorem SES.homPre_injective : Function.Injective (homPre Y E.g) :=
  _root_.QuiverMutation.ST.homPre_injective Y E.g E.surj

/-- (2) Exactness at `Hom(B, Y)`. -/
theorem SES.exact_homPre : Function.Exact (homPre Y E.g) (homPre Y E.f) :=
  chase_ker_exact (E.preC0_exact Y) (E.preC1_injective Y) (delta_comp_preC0 Y E.g.2).symm _ _

/-- (3) Exactness at `Hom(A, Y)`. -/
theorem SES.exact_homPre_connPre : Function.Exact (homPre Y E.f) (connPre E Y) := by
  unfold connPre
  exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (HomSp B Y).subtype
    (LinearMap.exact_subtype_ker_map _) _ _ _ _ _ _ (homPre Y E.f) (by ext; rfl)
    (Submodule.injective_subtype _)

/-- (4) Exactness at `Ext¹(C, Y)`. -/
theorem SES.exact_connPre_extPre : Function.Exact (connPre E Y) (extPre Y E.g) := by
  unfold connPre
  exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LinearMap.range (delta B Y)).mkQ
    (LinearMap.exact_map_mkQ_range _) _ _ (extPre Y E.g) (by ext; rfl)
    (Submodule.mkQ_surjective _)

/-- (5) Exactness at `Ext¹(B, Y)`. -/
theorem SES.exact_extPre : Function.Exact (extPre Y E.g) (extPre Y E.f) :=
  chase_coker_exact (E.preC1_exact Y) (E.preC0_surjective Y) (delta_comp_preC0 Y E.f.2).symm _ _

/-- (6) `Ext¹(B, Y) → Ext¹(A, Y) → 0`. -/
theorem SES.extPre_surjective : Function.Surjective (extPre Y E.f) :=
  _root_.QuiverMutation.ST.extPre_surjective Y E.f E.inj

end Contravariant

/-! ### Dimension inequalities for a short exact sequence

Each term of a 6-term exact sequence has dimension at most the sum of its two neighbours. -/

section SESDim

variable {A B C : Rep k B0} (E : SES A B C) (M : Rep k B0)
include E

/-- Covariant, at `Hom(M, A)`. -/
theorem SES.homDim_post_A : homDim M A ≤ homDim M B :=
  LinearMap.finrank_le_finrank_of_injective (E.homPost_injective M)

/-- Covariant, at `Hom(M, B)`. -/
theorem SES.homDim_post_B : homDim M B ≤ homDim M A + homDim M C :=
  finrank_le_of_exact (E.exact_homPost M)

/-- Covariant, at `Hom(M, C)`. -/
theorem SES.homDim_post_C : homDim M C ≤ homDim M B + extDim1 M A :=
  finrank_le_of_exact (E.exact_homPost_connPost M)

/-- Covariant, at `Ext¹(M, A)`. -/
theorem SES.extDim1_post_A : extDim1 M A ≤ homDim M C + extDim1 M B :=
  finrank_le_of_exact (E.exact_connPost_extPost M)

/-- Covariant, at `Ext¹(M, B)`. -/
theorem SES.extDim1_post_B : extDim1 M B ≤ extDim1 M A + extDim1 M C :=
  finrank_le_of_exact (E.exact_extPost M)

/-- Covariant, at `Ext¹(M, C)`. -/
theorem SES.extDim1_post_C : extDim1 M C ≤ extDim1 M B :=
  LinearMap.finrank_le_finrank_of_surjective (E.extPost_surjective M)

/-- Contravariant, at `Hom(C, M)`. -/
theorem SES.homDim_pre_C : homDim C M ≤ homDim B M :=
  LinearMap.finrank_le_finrank_of_injective (E.homPre_injective M)

/-- Contravariant, at `Hom(B, M)`. -/
theorem SES.homDim_pre_B : homDim B M ≤ homDim C M + homDim A M :=
  finrank_le_of_exact (E.exact_homPre M)

/-- Contravariant, at `Hom(A, M)`. -/
theorem SES.homDim_pre_A : homDim A M ≤ homDim B M + extDim1 C M :=
  finrank_le_of_exact (E.exact_homPre_connPre M)

/-- Contravariant, at `Ext¹(C, M)`. -/
theorem SES.extDim1_pre_C : extDim1 C M ≤ homDim A M + extDim1 B M :=
  finrank_le_of_exact (E.exact_connPre_extPre M)

/-- Contravariant, at `Ext¹(B, M)`. -/
theorem SES.extDim1_pre_B : extDim1 B M ≤ extDim1 C M + extDim1 A M :=
  finrank_le_of_exact (E.exact_extPre M)

/-- Contravariant, at `Ext¹(A, M)`. -/
theorem SES.extDim1_pre_A : extDim1 A M ≤ extDim1 B M :=
  LinearMap.finrank_le_finrank_of_surjective (E.extPre_surjective M)

end SESDim

/-! ### The extension class and the connecting maps -/

section ExtClass

variable {A B C : Rep k B0} (E : SES A B C)

/-- `E.g` has a vertexwise linear section. -/
lemma SES.exists_section : ∃ s : C0 C B, ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id := by
  choose s hs using fun i => LinearMap.exists_rightInverse_of_surjective (E.g.1 i)
    (LinearMap.range_eq_top.2 (E.surj i))
  exact ⟨s, hs⟩

/-- For a vertexwise section `s` of `E.g`, `δ s` factors through `E.f`: there is a cocycle `η`
with `f ∘ η = δ s`, i.e. `fⱼ ηₐ = Bₐ sᵢ - sⱼ Cₐ` for every arrow `a : i → j`. -/
lemma SES.exists_cocycle {s : C0 C B} (hs : ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id) :
    ∃ η : C1 C A, postC1 C E.f.1 η = delta C B s := by
  have h0 : postC0 C E.g.1 s = (HomSp.id C).1 := funext hs
  have h1 : postC1 C E.g.1 (delta C B s) = 0 := by
    rw [← LinearMap.comp_apply, ← delta_comp_postC0 C E.g.2, LinearMap.comp_apply, h0]
    exact (HomSp.id C).2
  exact (E.postC1_exact C _).1 h1

/-- The extension class `[E] ∈ Ext¹(C, A)` of `0 → A → B → C → 0`: the image of `id_C` under the
connecting map. It is computed by `SES.extClass_eq`. -/
noncomputable def SES.extClass : ExtSp C A := connPost E C (HomSp.id C)

/-- `[E] = [η]` for any section `s` of `E.g` and any `η` with `f ∘ η = δ s`. -/
theorem SES.extClass_eq {s : C0 C B} (hs : ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id) {η : C1 C A}
    (hη : postC1 C E.f.1 η = delta C B s) : E.extClass = Submodule.Quotient.mk η :=
  connPost_eq_mk E C (HomSp.id C) s (funext hs) η hη

/-- The covariant connecting map is **pullback of the extension class**:
`connPost E X ψ = ψ^* [E]`. -/
theorem SES.connPost_eq (X : Rep k B0) (ψ : HomSp X C) :
    connPost E X ψ = extPre A ψ E.extClass := by
  obtain ⟨s, hs⟩ := E.exists_section
  obtain ⟨η, hη⟩ := E.exists_cocycle hs
  rw [E.extClass_eq hs hη, extPre_mk]
  refine connPost_eq_mk E X ψ (preC0 B ψ.1 s) ?_ _ ?_
  · funext i
    refine LinearMap.ext fun x => ?_
    change E.g.1 i (s i (ψ.1 i x)) = ψ.1 i x
    rw [← LinearMap.comp_apply (E.g.1 i) (s i), hs i, LinearMap.id_apply]
  · change preC1 B ψ.1 (postC1 C E.f.1 η) = _
    rw [hη]
    exact (LinearMap.congr_fun (delta_comp_preC0 B ψ.2) s).symm

/-- The contravariant connecting map is **minus the pushout of the extension class**:
`connPre E Y φ = - φ_* [E]`. -/
theorem SES.connPre_eq (Y : Rep k B0) (φ : HomSp A Y) :
    connPre E Y φ = -extPost C φ E.extClass := by
  obtain ⟨s, hs⟩ := E.exists_section
  obtain ⟨η, hη⟩ := E.exists_cocycle hs
  obtain ⟨χ, hχ⟩ := E.preC0_surjective Y φ.1
  have hker : preC1 Y E.f.1 (delta B Y χ) = 0 := by
    rw [← LinearMap.comp_apply, ← delta_comp_preC0 Y E.f.2, LinearMap.comp_apply, hχ]
    exact φ.2
  obtain ⟨ξ, hξ⟩ := (E.preC1_exact Y _).1 hker
  rw [connPre_eq_mk E Y φ χ hχ ξ hξ, E.extClass_eq hs hη, extPost_mk,
    ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
  refine ⟨preC0 Y s χ, ?_⟩
  funext p
  refine LinearMap.ext fun c => ?_
  obtain ⟨i, j, a⟩ := p
  have h1 := LinearMap.congr_fun (congrFun hξ ⟨i, j, a⟩) (s i c)
  have h2 := LinearMap.congr_fun (congrFun hη ⟨i, j, a⟩) c
  have h3 : ∀ x, χ j (E.f.1 j x) = φ.1 j x := fun x => LinearMap.congr_fun (congrFun hχ j) x
  have h4 : E.g.1 i (s i c) = c := LinearMap.congr_fun (hs i) c
  simp only [preC1_apply, delta_apply, postC1_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    h4] at h1 h2
  simp only [delta_apply, preC0_apply, postC1_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, LinearMap.add_apply]
  rw [h1, ← h3, h2, map_sub]
  abel

/-- `[E] = 0` iff `E` splits (`E.g` has a section that is a morphism). -/
theorem SES.extClass_eq_zero_iff :
    E.extClass = 0 ↔ ∃ σ : HomSp C B, HomSp.comp E.g σ = HomSp.id C := by
  unfold SES.extClass
  rw [← LinearMap.mem_ker, (E.exact_homPost_connPost C).linearMap_ker_eq]
  rfl

end ExtClass

/-! ### Functoriality of `Hom` and `Ext¹` -/

section Functoriality

variable {W X Y Z : Rep k B0}

@[simp] lemma homPost_id (X Y : Rep k B0) : homPost X (HomSp.id Y) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

lemma homPost_comp (X : Rep k B0) (ψ : HomSp Y Z) (φ : HomSp W Y) :
    homPost X (HomSp.comp ψ φ) = homPost X ψ ∘ₗ homPost X φ :=
  LinearMap.ext fun _ => rfl

@[simp] lemma homPre_id (X Y : Rep k B0) : homPre Y (HomSp.id X) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

lemma homPre_comp (Y : Rep k B0) (ψ : HomSp X Z) (φ : HomSp W X) :
    homPre Y (HomSp.comp ψ φ) = homPre Y φ ∘ₗ homPre Y ψ :=
  LinearMap.ext fun _ => rfl

/-- `Hom` is a bifunctor: pre- and postcomposition commute. -/
lemma homPre_comp_homPost (ψ : HomSp W X) (φ : HomSp Y Z) :
    homPre Z ψ ∘ₗ homPost X φ = homPost W φ ∘ₗ homPre Y ψ :=
  LinearMap.ext fun _ => rfl

@[simp] lemma extPost_id (X Y : Rep k B0) : extPost X (HomSp.id Y) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPost_comp (X : Rep k B0) (ψ : HomSp Y Z) (φ : HomSp W Y) :
    extPost X (HomSp.comp ψ φ) = extPost X ψ ∘ₗ extPost X φ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

@[simp] lemma extPre_id (X Y : Rep k B0) : extPre Y (HomSp.id X) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPre_comp (Y : Rep k B0) (ψ : HomSp X Z) (φ : HomSp W X) :
    extPre Y (HomSp.comp ψ φ) = extPre Y φ ∘ₗ extPre Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- `Ext¹` is a bifunctor: pullback and pushout commute. -/
lemma extPre_comp_extPost (ψ : HomSp W X) (φ : HomSp Y Z) :
    extPre Z ψ ∘ₗ extPost X φ = extPost W φ ∘ₗ extPre Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPost_add (X : Rep k B0) (φ φ' : HomSp Y Z) :
    extPost X (φ + φ') = extPost X φ + extPost X φ' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPost_smul (X : Rep k B0) (c : k) (φ : HomSp Y Z) :
    extPost X (c • φ) = c • extPost X φ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPre_add (Y : Rep k B0) (ψ ψ' : HomSp W X) :
    extPre Y (ψ + ψ') = extPre Y ψ + extPre Y ψ' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.add_apply, extPre_mk, ← Submodule.Quotient.mk_add]
  congr 1
  funext p
  refine LinearMap.ext fun v => ?_
  simp [preC1_apply]

lemma extPre_smul (Y : Rep k B0) (c : k) (ψ : HomSp W X) :
    extPre Y (c • ψ) = c • extPre Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.smul_apply, extPre_mk, ← Submodule.Quotient.mk_smul]
  congr 1
  funext p
  refine LinearMap.ext fun v => ?_
  simp [preC1_apply]

end Functoriality

/-- Naturality of the covariant connecting map in `X`. -/
lemma SES.connPost_comp {A B C W X : Rep k B0} (E : SES A B C) (ψ : HomSp X C)
    (θ : HomSp W X) : connPost E W (HomSp.comp ψ θ) = extPre A θ (connPost E X ψ) := by
  rw [E.connPost_eq, E.connPost_eq, extPre_comp, LinearMap.comp_apply]

/-- Naturality of the contravariant connecting map in `Y`. -/
lemma SES.connPre_comp {A B C Y Z : Rep k B0} (E : SES A B C) (θ : HomSp Y Z)
    (φ : HomSp A Y) : connPre E Z (HomSp.comp θ φ) = extPost C θ (connPre E Y φ) := by
  rw [E.connPre_eq, E.connPre_eq, extPost_comp, LinearMap.comp_apply, map_neg]

/-! ### Triangles

`SRep.ext A B r = dim Ext^{r - A.s + B.s}`. A triangle `X → Y → Z → X[1]` gives the long exact
sequences
`… → Ext^r(W,X) → Ext^r(W,Y) → Ext^r(W,Z) → Ext^{r+1}(W,X) → …` and
`… → Ext^{r-1}(X,W) → Ext^r(Z,W) → Ext^r(Y,W) → Ext^r(X,W) → Ext^{r+1}(Z,W) → …`;
`IsTri.ext_left` / `IsTri.ext_right` say that every term is at most the sum of its neighbours.
Rotation `X → Y → Z ⇝ Y → Z → X[1]` only shifts the position in the same long sequence, so
both theorems reduce to the six exactness statements of an `SES`. -/

section Triangles

@[simp] lemma SRep.shift_zero (A : SRep k B0) : A.shift 0 = A := by
  cases A; simp [SRep.shift]

@[simp] lemma SRep.shift_shift (A : SRep k B0) (t u : ℤ) :
    (A.shift t).shift u = A.shift (t + u) := by
  cases A; simp [SRep.shift, add_assoc]

/-- Shifting the second argument. -/
lemma SRep.ext_shift_right (W X : SRep k B0) (t r : ℤ) : W.ext (X.shift t) r = W.ext X (r + t) := by
  simp only [SRep.ext, SRep.shift_s, SRep.shift_X]
  rw [show r - W.s + (X.s + t) = r + t - W.s + X.s by ring]

/-- Shifting the first argument. -/
lemma SRep.ext_shift_left (X W : SRep k B0) (t r : ℤ) : (X.shift t).ext W r = X.ext W (r - t) := by
  simp only [SRep.ext, SRep.shift_s, SRep.shift_X]
  rw [show r - (X.s + t) + W.s = r - t - X.s + W.s by ring]

lemma SRep.ext_eq_homDim {A B : SRep k B0} {r : ℤ} (h : r - A.s + B.s = 0) :
    A.ext B r = homDim A.X B.X := by
  simp [SRep.ext, h]

lemma SRep.ext_eq_extDim1 {A B : SRep k B0} {r : ℤ} (h : r - A.s + B.s = 1) :
    A.ext B r = extDim1 A.X B.X := by
  simp [SRep.ext, h]

/-- `Ext^r(X^p[s], W) = p · Ext^r(X[s], W)`. -/
lemma SRep.ext_pow_left (X : Rep k B0) (p : ℕ) (s : ℤ) (W : SRep k B0) (r : ℤ) :
    (⟨X.pow p, s⟩ : SRep k B0).ext W r = p * (⟨X, s⟩ : SRep k B0).ext W r := by
  simp only [SRep.ext]
  split_ifs <;> simp [homDim_pow_left, extDim1_pow_left]

/-- `Ext^r(W, X^p[s]) = p · Ext^r(W, X[s])`. -/
lemma SRep.ext_pow_right (W : SRep k B0) (X : Rep k B0) (p : ℕ) (s : ℤ) (r : ℤ) :
    W.ext (⟨X.pow p, s⟩ : SRep k B0) r = p * W.ext (⟨X, s⟩ : SRep k B0) r := by
  simp only [SRep.ext]
  split_ifs <;> simp [homDim_pow_right, extDim1_pow_right]

/-- `[X^p[s]] = p · [X[s]]`. -/
lemma SRep.cls_pow (X : Rep k B0) (p : ℕ) (s : ℤ) :
    (⟨X.pow p, s⟩ : SRep k B0).cls = (p : ℤ) • (⟨X, s⟩ : SRep k B0).cls := by
  simp only [SRep.cls, dimv_pow, smul_comm ((-1 : ℤ) ^ s.natAbs) (p : ℤ)]

lemma neg_one_pow_natAbs_add_one (s : ℤ) :
    (-1 : ℤ) ^ (s + 1).natAbs = -(-1 : ℤ) ^ s.natAbs := by
  rcases Int.even_or_odd s with h | h
  · rw [Even.neg_one_pow (Int.natAbs_even.2 h), Odd.neg_one_pow (Int.natAbs_odd.2 h.add_one)]
  · rw [Odd.neg_one_pow (Int.natAbs_odd.2 h), Even.neg_one_pow (Int.natAbs_even.2 h.add_one),
      neg_neg]

/-- `[X[1]] = -[X]`. -/
lemma SRep.cls_shift_one (X : SRep k B0) : (X.shift 1).cls = -X.cls := by
  simp only [SRep.cls, SRep.shift_s, SRep.shift_X, neg_one_pow_natAbs_add_one, neg_smul]

/-- The triangle `B[s] → C[s] → A[s+1]` of a short exact sequence `0 → A → B → C → 0`. -/
theorem IsTri.ses_rot1 {A B C : Rep k B0} (E : SES A B C) {s t : ℤ} (ht : t = s + 1) :
    IsTri ⟨B, s⟩ ⟨C, s⟩ ⟨A, t⟩ := by
  subst ht; exact (IsTri.ses E s).rot

/-- The triangle `C[s] → A[s+1] → B[s+1]` of a short exact sequence `0 → A → B → C → 0`. -/
theorem IsTri.ses_rot2 {A B C : Rep k B0} (E : SES A B C) {s t : ℤ} (ht : t = s + 1) :
    IsTri ⟨C, s⟩ ⟨A, t⟩ ⟨B, t⟩ := by
  subst ht; exact (IsTri.ses E s).rot.rot

/-- Triangles are stable under shifts. -/
theorem IsTri.shift {X Y Z : SRep k B0} (h : IsTri X Y Z) (t : ℤ) :
    IsTri (X.shift t) (Y.shift t) (Z.shift t) := by
  induction h with
  | ses E s => exact IsTri.ses E (s + t)
  | @rot X Y Z _ ih =>
    have e : (⟨X.X, X.s + 1⟩ : SRep k B0).shift t = ⟨(X.shift t).X, (X.shift t).s + 1⟩ := by
      simp only [SRep.shift, SRep.mk.injEq, true_and]; ring
    rw [e]
    exact ih.rot

/-- Inverse rotation: `X → Y → Z → X[1]` gives `Z[-1] → X → Y → Z`. -/
theorem IsTri.rot_inv {X Y Z : SRep k B0} (h : IsTri X Y Z) : IsTri (Z.shift (-1)) X Y := by
  have h3 := (h.rot.rot).shift (-1)
  change IsTri (Z.shift (-1)) ((X.shift 1).shift (-1)) ((Y.shift 1).shift (-1)) at h3
  simpa using h3

/-- `ext` with the rotated term in the second argument. -/
lemma SRep.ext_rot_right (W X : SRep k B0) (r : ℤ) :
    W.ext ⟨X.X, X.s + 1⟩ r = W.ext X (r + 1) :=
  SRep.ext_shift_right W X 1 r

/-- `ext` with the rotated term in the first argument. -/
lemma SRep.ext_rot_left (X W : SRep k B0) (r : ℤ) :
    (⟨X.X, X.s + 1⟩ : SRep k B0).ext W r = X.ext W (r - 1) :=
  SRep.ext_shift_left X W 1 r

/-- **Covariant long exact sequence of a triangle** `X → Y → Z → X[1]`, in dimension form: each
term of `… → Ext^r(W,X) → Ext^r(W,Y) → Ext^r(W,Z) → Ext^{r+1}(W,X) → …` is at most the sum of
its two neighbours. -/
theorem IsTri.ext_left {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
    W.ext Y r ≤ W.ext X r + W.ext Z r ∧ W.ext X r ≤ W.ext Z (r - 1) + W.ext Y r ∧
      W.ext Z r ≤ W.ext Y r + W.ext X (r + 1) := by
  induction h generalizing r with
  | ses E s =>
    have h1 := E.homDim_post_A W.X
    have h2 := E.homDim_post_B W.X
    have h3 := E.homDim_post_C W.X
    have h4 := E.extDim1_post_A W.X
    have h5 := E.extDim1_post_B W.X
    have h6 := E.extDim1_post_C W.X
    simp only [SRep.ext]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  | @rot X Y Z _ ih =>
    simp only [SRep.ext_rot_right]
    refine ⟨(ih r).2.2, ?_, ?_⟩
    · rw [show r - 1 + 1 = r by ring]
      have := (ih r).1
      omega
    · have := (ih (r + 1)).2.1
      rwa [show r + 1 - 1 = r by ring] at this

/-- **Contravariant long exact sequence of a triangle** `X → Y → Z → X[1]`, in dimension form:
each term of `… → Ext^{r-1}(X,W) → Ext^r(Z,W) → Ext^r(Y,W) → Ext^r(X,W) → Ext^{r+1}(Z,W) → …`
is at most the sum of its two neighbours. -/
theorem IsTri.ext_right {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
    Y.ext W r ≤ X.ext W r + Z.ext W r ∧ X.ext W r ≤ Y.ext W r + Z.ext W (r + 1) ∧
      Z.ext W r ≤ X.ext W (r - 1) + Y.ext W r := by
  induction h generalizing r with
  | ses E s =>
    have h1 := E.homDim_pre_A W.X
    have h2 := E.homDim_pre_B W.X
    have h3 := E.homDim_pre_C W.X
    have h4 := E.extDim1_pre_A W.X
    have h5 := E.extDim1_pre_B W.X
    have h6 := E.extDim1_pre_C W.X
    simp only [SRep.ext]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  | @rot X Y Z _ ih =>
    simp only [SRep.ext_rot_left]
    refine ⟨?_, ?_, ?_⟩
    · have := (ih r).2.2
      omega
    · rw [show r + 1 - 1 = r by ring]
      have := (ih r).1
      omega
    · have := (ih (r - 1)).2.1
      rwa [show r - 1 + 1 = r by ring] at this

/-- Classes are additive on triangles. -/
theorem IsTri.cls {X Y Z : SRep k B0} (h : IsTri X Y Z) : Y.cls = X.cls + Z.cls := by
  induction h with
  | ses E s => simp only [SRep.cls, E.dimv_eq, smul_add]
  | @rot X Y Z _ ih =>
    rw [show (⟨X.X, X.s + 1⟩ : SRep k B0) = X.shift 1 from rfl, SRep.cls_shift_one, ih]
    abel

end Triangles

end QuiverMutation.ST
