import QuiverMutation.Skew.ST.SubRepS
import Mathlib.Algebra.Module.SnakeLemma

/-!
# Long exact sequences and triangles

Milestone M2. For a short exact sequence `E : 0 → A → B → C → 0` of representations:
* the **covariant 6-term exact sequence** (`X` fixed)
  `0 → Hom(X,A) → Hom(X,B) → Hom(X,C) → Ext¹(X,A) → Ext¹(X,B) → Ext¹(X,C) → 0`
  with maps `homPostS X E.f`, `homPostS X E.g`, `connPostS E X`, `extPostS X E.f`, `extPostS X E.g`;
* the **contravariant 6-term exact sequence** (`Y` fixed)
  `0 → Hom(C,Y) → Hom(B,Y) → Hom(A,Y) → Ext¹(C,Y) → Ext¹(B,Y) → Ext¹(A,Y) → 0`
  with maps `homPreS Y E.g`, `homPreS Y E.f`, `connPreS E Y`, `extPreS Y E.g`, `extPreS Y E.f`.

The connecting maps come from Mathlib's module snake lemma applied to the short exact rows of
Ringel complexes (M1). The extension class `E.extClass ∈ Ext¹(C, A)` is computed from any
vertexwise section (`SESS.extClass_eq`), and the connecting maps are pullback / pushout of it:
`connPostS E X ψ = extPreS A ψ E.extClass` and `connPreS E Y φ = - extPostS C φ E.extClass`.

Also: functoriality of `Hom` and `Ext¹` in both variables, right exactness of `Ext¹`
(`extPostS_surjective`, `extPreS_surjective`: the category is hereditary), dimension inequalities,
and the triangle layer: `IsTriS.ext_left`, `IsTriS.ext_right`, `IsTriS.cls` (BLUEPRINT §5 M2).
-/

namespace QuiverMutation.Skew

open QuiverMutation.ST (postcomp_injective postcomp_surjective precomp_injective precomp_surjective
  postcomp_exact precomp_exact exact_piMap finrank_coker_eq finrank_ker_eq_of_comm finrank_coker_eq_of_comm)

open Module

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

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

variable {A B C : RepS S}

/-- `Ext¹(X, -)` takes vertexwise surjections to surjections. -/
theorem extPostS_surjective (X : RepS S) (g : HomSpS B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : Function.Surjective (extPostS X g) :=
  chase_coker_surjective (i₂ := deltaS X B) (i₃ := deltaS X C)
    (Function.Surjective.piMap fun p => postcomp_surjective (hg (S.tgt p))) _

/-- `Ext¹(-, Y)` takes vertexwise injections to surjections. -/
theorem extPreS_surjective (Y : RepS S) (f : HomSpS A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : Function.Surjective (extPreS Y f) :=
  chase_coker_surjective (i₂ := deltaS B Y) (i₃ := deltaS A Y)
    (Function.Surjective.piMap fun p => precomp_surjective (tens1_injective p (hf (S.src p)))) _

/-- `Hom(X, -)` takes vertexwise injections to injections. -/
theorem homPostS_injective (X : RepS S) (f : HomSpS A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : Function.Injective (homPostS X f) :=
  chase_ker_injective (i₁ := deltaS X A) (i₂ := deltaS X B)
    (Function.Injective.piMap fun i => postcomp_injective (hf i)) _

/-- `Hom(-, Y)` takes vertexwise surjections to injections. -/
theorem homPreS_injective (Y : RepS S) (g : HomSpS B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : Function.Injective (homPreS Y g) :=
  chase_ker_injective (i₁ := deltaS C Y) (i₂ := deltaS B Y)
    (Function.Injective.piMap fun i => precomp_injective (hg i)) _

/-- `dim Ext¹(M, C) ≤ dim Ext¹(M, B)` for `B ↠ C` (right exactness; hereditary). -/
theorem extDimS_le_of_surjective (M : RepS S) (g : HomSpS B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : extDimS M C ≤ extDimS M B :=
  LinearMap.finrank_le_finrank_of_surjective (extPostS_surjective M g hg)

/-- `dim Ext¹(A, Y) ≤ dim Ext¹(B, Y)` for `A ↪ B` (right exactness; hereditary). -/
theorem extDimS_le_of_injective (Y : RepS S) (f : HomSpS A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : extDimS A Y ≤ extDimS B Y :=
  LinearMap.finrank_le_finrank_of_surjective (extPreS_surjective Y f hf)

/-- `dim Hom(M, A) ≤ dim Hom(M, B)` for `A ↪ B`. -/
theorem homDimS_le_of_injective (M : RepS S) (f : HomSpS A B)
    (hf : ∀ i, Function.Injective (f.1 i)) : homDimS M A ≤ homDimS M B :=
  LinearMap.finrank_le_finrank_of_injective (homPostS_injective M f hf)

/-- `dim Hom(C, Y) ≤ dim Hom(B, Y)` for `B ↠ C`. -/
theorem homDimS_le_of_surjective (Y : RepS S) (g : HomSpS B C)
    (hg : ∀ i, Function.Surjective (g.1 i)) : homDimS C Y ≤ homDimS B Y :=
  LinearMap.finrank_le_finrank_of_injective (homPreS_injective Y g hg)

end RightExact

/-! ### The covariant 6-term exact sequence -/

section Covariant

variable {A B C : RepS S} (E : SESS A B C) (X : RepS S)

/-- The connecting map `Hom(X, C) → Ext¹(X, A)` of `0 → A → B → C → 0` (snake lemma). -/
noncomputable def connPostS : HomSpS X C →ₗ[k] ExtSpS X A :=
  SnakeLemma.δ' (deltaS X A) (deltaS X B) (deltaS X C) (postC0S X E.f.1) (postC0S X E.g.1)
    (E.postC0_exact X) (postC1S X E.f.1) (postC1S X E.g.1) (E.postC1_exact X)
    (delta_comp_postC0S X E.f.2).symm (delta_comp_postC0S X E.g.2).symm
    (HomSpS X C).subtype (LinearMap.exact_subtype_ker_map _)
    (LinearMap.range (deltaS X A)).mkQ (LinearMap.exact_map_mkQ_range _)
    (E.postC0_surjective X) (E.postC1_injective X)

/-- Characterization of `connPostS`: lift `ψ` to `β : C0S X B`, then `δβ = f ∘ α`; the value is
`[α]`. -/
lemma connPostS_eq_mk (ψ : HomSpS X C) (β : C0S X B) (hβ : postC0S X E.g.1 β = ψ.1) (α : C1S X A)
    (hα : postC1S X E.f.1 α = deltaS X B β) :
    connPostS E X ψ = Submodule.Quotient.mk α :=
  SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ β hβ α hα

/-- (1) `0 → Hom(X, A) → Hom(X, B)`. -/
theorem SESS.homPost_injective : Function.Injective (homPostS X E.f) :=
  _root_.QuiverMutation.Skew.homPostS_injective X E.f E.inj

/-- (2) Exactness at `Hom(X, B)`. -/
theorem SESS.exact_homPost : Function.Exact (homPostS X E.f) (homPostS X E.g) :=
  chase_ker_exact (E.postC0_exact X) (E.postC1_injective X) (delta_comp_postC0S X E.f.2).symm _ _

/-- (3) Exactness at `Hom(X, C)`. -/
theorem SESS.exact_homPost_connPost : Function.Exact (homPostS X E.g) (connPostS E X) := by
  unfold connPostS
  exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (HomSpS X B).subtype
    (LinearMap.exact_subtype_ker_map _) _ _ _ _ _ _ (homPostS X E.g) (by ext; rfl)
    (Submodule.injective_subtype _)

/-- (4) Exactness at `Ext¹(X, A)`. -/
theorem SESS.exact_connPost_extPost : Function.Exact (connPostS E X) (extPostS X E.f) := by
  unfold connPostS
  exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LinearMap.range (deltaS X B)).mkQ
    (LinearMap.exact_map_mkQ_range _) _ _ (extPostS X E.f) (by ext; rfl)
    (Submodule.mkQ_surjective _)

/-- (5) Exactness at `Ext¹(X, B)`. -/
theorem SESS.exact_extPost : Function.Exact (extPostS X E.f) (extPostS X E.g) :=
  chase_coker_exact (E.postC1_exact X) (E.postC0_surjective X) (delta_comp_postC0S X E.g.2).symm _ _

/-- (6) `Ext¹(X, B) → Ext¹(X, C) → 0`. -/
theorem SESS.extPost_surjective : Function.Surjective (extPostS X E.g) :=
  _root_.QuiverMutation.Skew.extPostS_surjective X E.g E.surj

end Covariant

/-! ### The contravariant 6-term exact sequence -/

section Contravariant

variable {A B C : RepS S} (E : SESS A B C) (Y : RepS S)

/-- The connecting map `Hom(A, Y) → Ext¹(C, Y)` of `0 → A → B → C → 0` (snake lemma). -/
noncomputable def connPreS : HomSpS A Y →ₗ[k] ExtSpS C Y :=
  SnakeLemma.δ' (deltaS C Y) (deltaS B Y) (deltaS A Y) (preC0S Y E.g.1) (preC0S Y E.f.1)
    (E.preC0_exact Y) (preC1S Y E.g.1) (preC1S Y E.f.1) (E.preC1_exact Y)
    (delta_comp_preC0S Y E.g.2).symm (delta_comp_preC0S Y E.f.2).symm
    (HomSpS A Y).subtype (LinearMap.exact_subtype_ker_map _)
    (LinearMap.range (deltaS C Y)).mkQ (LinearMap.exact_map_mkQ_range _)
    (E.preC0_surjective Y) (E.preC1_injective Y)

/-- Characterization of `connPreS`: extend `φ` to `χ : C0S B Y`, then `δχ = ξ ∘ g`; the value is
`[ξ]`. -/
lemma connPreS_eq_mk (φ : HomSpS A Y) (χ : C0S B Y) (hχ : preC0S Y E.f.1 χ = φ.1) (ξ : C1S C Y)
    (hξ : preC1S Y E.g.1 ξ = deltaS B Y χ) :
    connPreS E Y φ = Submodule.Quotient.mk ξ :=
  SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ χ hχ ξ hξ

/-- (1) `0 → Hom(C, Y) → Hom(B, Y)`. -/
theorem SESS.homPre_injective : Function.Injective (homPreS Y E.g) :=
  _root_.QuiverMutation.Skew.homPreS_injective Y E.g E.surj

/-- (2) Exactness at `Hom(B, Y)`. -/
theorem SESS.exact_homPre : Function.Exact (homPreS Y E.g) (homPreS Y E.f) :=
  chase_ker_exact (E.preC0_exact Y) (E.preC1_injective Y) (delta_comp_preC0S Y E.g.2).symm _ _

/-- (3) Exactness at `Hom(A, Y)`. -/
theorem SESS.exact_homPre_connPre : Function.Exact (homPreS Y E.f) (connPreS E Y) := by
  unfold connPreS
  exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (HomSpS B Y).subtype
    (LinearMap.exact_subtype_ker_map _) _ _ _ _ _ _ (homPreS Y E.f) (by ext; rfl)
    (Submodule.injective_subtype _)

/-- (4) Exactness at `Ext¹(C, Y)`. -/
theorem SESS.exact_connPre_extPre : Function.Exact (connPreS E Y) (extPreS Y E.g) := by
  unfold connPreS
  exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LinearMap.range (deltaS B Y)).mkQ
    (LinearMap.exact_map_mkQ_range _) _ _ (extPreS Y E.g) (by ext; rfl)
    (Submodule.mkQ_surjective _)

/-- (5) Exactness at `Ext¹(B, Y)`. -/
theorem SESS.exact_extPre : Function.Exact (extPreS Y E.g) (extPreS Y E.f) :=
  chase_coker_exact (E.preC1_exact Y) (E.preC0_surjective Y) (delta_comp_preC0S Y E.f.2).symm _ _

/-- (6) `Ext¹(B, Y) → Ext¹(A, Y) → 0`. -/
theorem SESS.extPre_surjective : Function.Surjective (extPreS Y E.f) :=
  _root_.QuiverMutation.Skew.extPreS_surjective Y E.f E.inj

end Contravariant

/-! ### Dimension inequalities for a short exact sequence

Each term of a 6-term exact sequence has dimension at most the sum of its two neighbours. -/

section SESDim

variable {A B C : RepS S} (E : SESS A B C) (M : RepS S)
include E

/-- Covariant, at `Hom(M, A)`. -/
theorem SESS.homDim_post_A : homDimS M A ≤ homDimS M B :=
  LinearMap.finrank_le_finrank_of_injective (E.homPost_injective M)

/-- Covariant, at `Hom(M, B)`. -/
theorem SESS.homDim_post_B : homDimS M B ≤ homDimS M A + homDimS M C :=
  finrank_le_of_exact (E.exact_homPost M)

/-- Covariant, at `Hom(M, C)`. -/
theorem SESS.homDim_post_C : homDimS M C ≤ homDimS M B + extDimS M A :=
  finrank_le_of_exact (E.exact_homPost_connPost M)

/-- Covariant, at `Ext¹(M, A)`. -/
theorem SESS.extDim1_post_A : extDimS M A ≤ homDimS M C + extDimS M B :=
  finrank_le_of_exact (E.exact_connPost_extPost M)

/-- Covariant, at `Ext¹(M, B)`. -/
theorem SESS.extDim1_post_B : extDimS M B ≤ extDimS M A + extDimS M C :=
  finrank_le_of_exact (E.exact_extPost M)

/-- Covariant, at `Ext¹(M, C)`. -/
theorem SESS.extDim1_post_C : extDimS M C ≤ extDimS M B :=
  LinearMap.finrank_le_finrank_of_surjective (E.extPost_surjective M)

/-- Contravariant, at `Hom(C, M)`. -/
theorem SESS.homDim_pre_C : homDimS C M ≤ homDimS B M :=
  LinearMap.finrank_le_finrank_of_injective (E.homPre_injective M)

/-- Contravariant, at `Hom(B, M)`. -/
theorem SESS.homDim_pre_B : homDimS B M ≤ homDimS C M + homDimS A M :=
  finrank_le_of_exact (E.exact_homPre M)

/-- Contravariant, at `Hom(A, M)`. -/
theorem SESS.homDim_pre_A : homDimS A M ≤ homDimS B M + extDimS C M :=
  finrank_le_of_exact (E.exact_homPre_connPre M)

/-- Contravariant, at `Ext¹(C, M)`. -/
theorem SESS.extDim1_pre_C : extDimS C M ≤ homDimS A M + extDimS B M :=
  finrank_le_of_exact (E.exact_connPre_extPre M)

/-- Contravariant, at `Ext¹(B, M)`. -/
theorem SESS.extDim1_pre_B : extDimS B M ≤ extDimS C M + extDimS A M :=
  finrank_le_of_exact (E.exact_extPre M)

/-- Contravariant, at `Ext¹(A, M)`. -/
theorem SESS.extDim1_pre_A : extDimS A M ≤ extDimS B M :=
  LinearMap.finrank_le_finrank_of_surjective (E.extPre_surjective M)

end SESDim

/-! ### The extension class and the connecting maps -/

section ExtClass

variable {A B C : RepS S} (E : SESS A B C)

/-- `E.g` has a vertexwise linear section. -/
lemma SESS.exists_section : ∃ s : C0S C B, ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id := by
  choose s hs using fun i => LinearMap.exists_rightInverse_of_surjective (E.g.1 i)
    (LinearMap.range_eq_top.2 (E.surj i))
  exact ⟨s, hs⟩

/-- For a vertexwise section `s` of `E.g`, `δ s` factors through `E.f`: there is a cocycle `η`
with `f ∘ η = δ s`, i.e. `fⱼ ηₐ = Bₐ sᵢ - sⱼ Cₐ` for every arrow `a : i → j`. -/
lemma SESS.exists_cocycle {s : C0S C B} (hs : ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id) :
    ∃ η : C1S C A, postC1S C E.f.1 η = deltaS C B s := by
  have h0 : postC0S C E.g.1 s = (HomSpS.id C).1 := funext hs
  have h1 : postC1S C E.g.1 (deltaS C B s) = 0 := by
    rw [← LinearMap.comp_apply, ← delta_comp_postC0S C E.g.2, LinearMap.comp_apply, h0]
    exact (HomSpS.id C).2
  exact (E.postC1_exact C _).1 h1

/-- The extension class `[E] ∈ Ext¹(C, A)` of `0 → A → B → C → 0`: the image of `id_C` under the
connecting map. It is computed by `SESS.extClass_eq`. -/
noncomputable def SESS.extClass : ExtSpS C A := connPostS E C (HomSpS.id C)

/-- `[E] = [η]` for any section `s` of `E.g` and any `η` with `f ∘ η = δ s`. -/
theorem SESS.extClass_eq {s : C0S C B} (hs : ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id) {η : C1S C A}
    (hη : postC1S C E.f.1 η = deltaS C B s) : E.extClass = Submodule.Quotient.mk η :=
  connPostS_eq_mk E C (HomSpS.id C) s (funext hs) η hη

/-- The covariant connecting map is **pullback of the extension class**:
`connPostS E X ψ = ψ^* [E]`. -/
theorem SESS.connPost_eq (X : RepS S) (ψ : HomSpS X C) :
    connPostS E X ψ = extPreS A ψ E.extClass := by
  obtain ⟨s, hs⟩ := E.exists_section
  obtain ⟨η, hη⟩ := E.exists_cocycle hs
  rw [E.extClass_eq hs hη, extPreS_mk]
  refine connPostS_eq_mk E X ψ (preC0S B ψ.1 s) ?_ _ ?_
  · funext i
    refine LinearMap.ext fun x => ?_
    change E.g.1 i (s i (ψ.1 i x)) = ψ.1 i x
    rw [← LinearMap.comp_apply (E.g.1 i) (s i), hs i, LinearMap.id_apply]
  · change preC1S B ψ.1 (postC1S C E.f.1 η) = _
    rw [hη]
    exact (LinearMap.congr_fun (delta_comp_preC0S B ψ.2) s).symm

/-- The contravariant connecting map is **minus the pushout of the extension class**:
`connPreS E Y φ = - φ_* [E]`. -/
theorem SESS.connPre_eq (Y : RepS S) (φ : HomSpS A Y) :
    connPreS E Y φ = -extPostS C φ E.extClass := by
  obtain ⟨s, hs⟩ := E.exists_section
  obtain ⟨η, hη⟩ := E.exists_cocycle hs
  obtain ⟨χ, hχ⟩ := E.preC0_surjective Y φ.1
  have hker : preC1S Y E.f.1 (deltaS B Y χ) = 0 := by
    rw [← LinearMap.comp_apply, ← delta_comp_preC0S Y E.f.2, LinearMap.comp_apply, hχ]
    exact φ.2
  obtain ⟨ξ, hξ⟩ := (E.preC1_exact Y _).1 hker
  rw [connPreS_eq_mk E Y φ χ hχ ξ hξ, E.extClass_eq hs hη, extPostS_mk,
    ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
  refine ⟨preC0S Y s χ, ?_⟩
  funext p
  refine LinearMap.ext fun c => ?_
  have h1 := LinearMap.congr_fun (congrFun hξ p) (tens1 p (s (S.src p)) c)
  have h2 := LinearMap.congr_fun (congrFun hη p) c
  have h3 : ∀ x, χ (S.tgt p) (E.f.1 (S.tgt p) x) = φ.1 (S.tgt p) x := fun x =>
    LinearMap.congr_fun (congrFun hχ (S.tgt p)) x
  have h4 : tens1 p (E.g.1 (S.src p)) (tens1 p (s (S.src p)) c) = c := by
    rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp, hs, tens1_id, LinearMap.id_apply]
  simp only [preC1S_apply, deltaS_apply, postC1S_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    h4] at h1 h2
  simp only [deltaS_apply, preC0S_apply, postC1S_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, LinearMap.add_apply, tens1_comp]
  rw [h1, ← h3, h2, map_sub]
  abel

/-- `[E] = 0` iff `E` splits (`E.g` has a section that is a morphism). -/
theorem SESS.extClass_eq_zero_iff :
    E.extClass = 0 ↔ ∃ σ : HomSpS C B, HomSpS.comp E.g σ = HomSpS.id C := by
  unfold SESS.extClass
  rw [← LinearMap.mem_ker, (E.exact_homPost_connPost C).linearMap_ker_eq]
  rfl

end ExtClass

/-! ### Functoriality of `Hom` and `Ext¹` -/

section Functoriality

variable {W X Y Z : RepS S}

@[simp] lemma homPostS_id (X Y : RepS S) : homPostS X (HomSpS.id Y) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

lemma homPostS_comp (X : RepS S) (ψ : HomSpS Y Z) (φ : HomSpS W Y) :
    homPostS X (HomSpS.comp ψ φ) = homPostS X ψ ∘ₗ homPostS X φ :=
  LinearMap.ext fun _ => rfl

@[simp] lemma homPreS_id (X Y : RepS S) : homPreS Y (HomSpS.id X) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

lemma homPreS_comp (Y : RepS S) (ψ : HomSpS X Z) (φ : HomSpS W X) :
    homPreS Y (HomSpS.comp ψ φ) = homPreS Y φ ∘ₗ homPreS Y ψ :=
  LinearMap.ext fun _ => rfl

/-- `Hom` is a bifunctor: pre- and postcomposition commute. -/
lemma homPreS_comp_homPost (ψ : HomSpS W X) (φ : HomSpS Y Z) :
    homPreS Z ψ ∘ₗ homPostS X φ = homPostS W φ ∘ₗ homPreS Y ψ :=
  LinearMap.ext fun _ => rfl

@[simp] lemma extPostS_id (X Y : RepS S) : extPostS X (HomSpS.id Y) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPostS_comp (X : RepS S) (ψ : HomSpS Y Z) (φ : HomSpS W Y) :
    extPostS X (HomSpS.comp ψ φ) = extPostS X ψ ∘ₗ extPostS X φ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

@[simp] lemma extPreS_id (X Y : RepS S) : extPreS Y (HomSpS.id X) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extPreS_mk, LinearMap.id_apply]
  congr 1
  funext p
  simp [preC1S_apply, HomSpS.id_apply, tens1_id]

lemma extPreS_comp (Y : RepS S) (ψ : HomSpS X Z) (φ : HomSpS W X) :
    extPreS Y (HomSpS.comp ψ φ) = extPreS Y φ ∘ₗ extPreS Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.comp_apply, extPreS_mk, extPreS_mk, extPreS_mk]
  congr 1
  funext p
  simp only [preC1S_apply, HomSpS.comp_apply, tens1_comp, LinearMap.comp_assoc]

/-- `Ext¹` is a bifunctor: pullback and pushout commute. -/
lemma extPreS_comp_extPost (ψ : HomSpS W X) (φ : HomSpS Y Z) :
    extPreS Z ψ ∘ₗ extPostS X φ = extPostS W φ ∘ₗ extPreS Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPostS_add (X : RepS S) (φ φ' : HomSpS Y Z) :
    extPostS X (φ + φ') = extPostS X φ + extPostS X φ' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPostS_smul (X : RepS S) (c : k) (φ : HomSpS Y Z) :
    extPostS X (c • φ) = c • extPostS X φ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma extPreS_add (Y : RepS S) (ψ ψ' : HomSpS W X) :
    extPreS Y (ψ + ψ') = extPreS Y ψ + extPreS Y ψ' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.add_apply, extPreS_mk, ← Submodule.Quotient.mk_add]
  congr 1
  funext p
  refine LinearMap.ext fun v => ?_
  simp only [preC1S_apply, LinearMap.comp_apply, Pi.add_apply, Submodule.coe_add, tens1_add,
    LinearMap.add_apply, map_add]

lemma extPreS_smul (Y : RepS S) (c : k) (ψ : HomSpS W X) :
    extPreS Y (c • ψ) = c • extPreS Y ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.smul_apply, extPreS_mk, ← Submodule.Quotient.mk_smul]
  congr 1
  funext p
  refine LinearMap.ext fun v => ?_
  simp only [preC1S_apply, LinearMap.comp_apply, Pi.smul_apply, Submodule.coe_smul, tens1_smul,
    LinearMap.smul_apply]
  exact (h p).map_smul_of_tower c _

end Functoriality

/-- Naturality of the covariant connecting map in `X`. -/
lemma SESS.connPost_comp {A B C W X : RepS S} (E : SESS A B C) (ψ : HomSpS X C)
    (θ : HomSpS W X) : connPostS E W (HomSpS.comp ψ θ) = extPreS A θ (connPostS E X ψ) := by
  rw [E.connPost_eq, E.connPost_eq, extPreS_comp, LinearMap.comp_apply]

/-- Naturality of the contravariant connecting map in `Y`. -/
lemma SESS.connPre_comp {A B C Y Z : RepS S} (E : SESS A B C) (θ : HomSpS Y Z)
    (φ : HomSpS A Y) : connPreS E Z (HomSpS.comp θ φ) = extPostS C θ (connPreS E Y φ) := by
  rw [E.connPre_eq, E.connPre_eq, extPostS_comp, LinearMap.comp_apply, map_neg]

/-! ### Triangles

`SRepS.ext A B r = dim Ext^{r - A.s + B.s}`. A triangle `X → Y → Z → X[1]` gives the long exact
sequences
`… → Ext^r(W,X) → Ext^r(W,Y) → Ext^r(W,Z) → Ext^{r+1}(W,X) → …` and
`… → Ext^{r-1}(X,W) → Ext^r(Z,W) → Ext^r(Y,W) → Ext^r(X,W) → Ext^{r+1}(Z,W) → …`;
`IsTriS.ext_left` / `IsTriS.ext_right` say that every term is at most the sum of its neighbours.
Rotation `X → Y → Z ⇝ Y → Z → X[1]` only shifts the position in the same long sequence, so
both theorems reduce to the six exactness statements of an `SESS`. -/

section Triangles

@[simp] lemma SRepS.shift_zero (A : SRepS S) : A.shift 0 = A := by
  cases A; simp [SRepS.shift]

@[simp] lemma SRepS.shift_shift (A : SRepS S) (t u : ℤ) :
    (A.shift t).shift u = A.shift (t + u) := by
  cases A; simp [SRepS.shift, add_assoc]

/-- Shifting the second argument. -/
lemma SRepS.ext_shift_right (W X : SRepS S) (t r : ℤ) : W.ext (X.shift t) r = W.ext X (r + t) := by
  simp only [SRepS.ext, SRepS.shift_s, SRepS.shift_X]
  rw [show r - W.s + (X.s + t) = r + t - W.s + X.s by ring]

/-- Shifting the first argument. -/
lemma SRepS.ext_shift_left (X W : SRepS S) (t r : ℤ) : (X.shift t).ext W r = X.ext W (r - t) := by
  simp only [SRepS.ext, SRepS.shift_s, SRepS.shift_X]
  rw [show r - (X.s + t) + W.s = r - t - X.s + W.s by ring]

lemma SRepS.ext_eq_homDim {A B : SRepS S} {r : ℤ} (h : r - A.s + B.s = 0) :
    A.ext B r = homDimS A.X B.X := by
  simp [SRepS.ext, h]

lemma SRepS.ext_eq_extDim1 {A B : SRepS S} {r : ℤ} (h : r - A.s + B.s = 1) :
    A.ext B r = extDimS A.X B.X := by
  simp [SRepS.ext, h]

/-- `Ext^r(X^p[s], W) = p · Ext^r(X[s], W)`. -/
lemma SRepS.ext_pow_left (X : RepS S) (p : ℕ) (s : ℤ) (W : SRepS S) (r : ℤ) :
    (⟨X.pow p, s⟩ : SRepS S).ext W r = p * (⟨X, s⟩ : SRepS S).ext W r := by
  simp only [SRepS.ext]
  split_ifs <;> simp [homDimS_pow_left, extDimS_pow_left]

/-- `Ext^r(W, X^p[s]) = p · Ext^r(W, X[s])`. -/
lemma SRepS.ext_pow_right (W : SRepS S) (X : RepS S) (p : ℕ) (s : ℤ) (r : ℤ) :
    W.ext (⟨X.pow p, s⟩ : SRepS S) r = p * W.ext (⟨X, s⟩ : SRepS S) r := by
  simp only [SRepS.ext]
  split_ifs <;> simp [homDimS_pow_right, extDimS_pow_right]

/-- `[X^p[s]] = p · [X[s]]`. -/
lemma SRepS.cls_pow (X : RepS S) (p : ℕ) (s : ℤ) :
    (⟨X.pow p, s⟩ : SRepS S).cls = (p : ℤ) • (⟨X, s⟩ : SRepS S).cls := by
  simp only [SRepS.cls, dimv_powS, smul_comm ((-1 : ℤ) ^ s.natAbs) (p : ℤ)]

lemma neg_one_pow_natAbs_add_one (s : ℤ) :
    (-1 : ℤ) ^ (s + 1).natAbs = -(-1 : ℤ) ^ s.natAbs := by
  rcases Int.even_or_odd s with h | h
  · rw [Even.neg_one_pow (Int.natAbs_even.2 h), Odd.neg_one_pow (Int.natAbs_odd.2 h.add_one)]
  · rw [Odd.neg_one_pow (Int.natAbs_odd.2 h), Even.neg_one_pow (Int.natAbs_even.2 h.add_one),
      neg_neg]

/-- `[X[1]] = -[X]`. -/
lemma SRepS.cls_shift_one (X : SRepS S) : (X.shift 1).cls = -X.cls := by
  simp only [SRepS.cls, SRepS.shift_s, SRepS.shift_X, neg_one_pow_natAbs_add_one, neg_smul]

/-- The triangle `B[s] → C[s] → A[s+1]` of a short exact sequence `0 → A → B → C → 0`. -/
theorem IsTriS.ses_rot1 {A B C : RepS S} (E : SESS A B C) {s t : ℤ} (ht : t = s + 1) :
    IsTriS ⟨B, s⟩ ⟨C, s⟩ ⟨A, t⟩ := by
  subst ht; exact (IsTriS.ses E s).rot

/-- The triangle `C[s] → A[s+1] → B[s+1]` of a short exact sequence `0 → A → B → C → 0`. -/
theorem IsTriS.ses_rot2 {A B C : RepS S} (E : SESS A B C) {s t : ℤ} (ht : t = s + 1) :
    IsTriS ⟨C, s⟩ ⟨A, t⟩ ⟨B, t⟩ := by
  subst ht; exact (IsTriS.ses E s).rot.rot

/-- Triangles are stable under shifts. -/
theorem IsTriS.shift {X Y Z : SRepS S} (h : IsTriS X Y Z) (t : ℤ) :
    IsTriS (X.shift t) (Y.shift t) (Z.shift t) := by
  induction h with
  | ses E s => exact IsTriS.ses E (s + t)
  | @rot X Y Z _ ih =>
    have e : (⟨X.X, X.s + 1⟩ : SRepS S).shift t = ⟨(X.shift t).X, (X.shift t).s + 1⟩ := by
      simp only [SRepS.shift, SRepS.mk.injEq, true_and]; ring
    rw [e]
    exact ih.rot

/-- Inverse rotation: `X → Y → Z → X[1]` gives `Z[-1] → X → Y → Z`. -/
theorem IsTriS.rot_inv {X Y Z : SRepS S} (h : IsTriS X Y Z) : IsTriS (Z.shift (-1)) X Y := by
  have h3 := (h.rot.rot).shift (-1)
  change IsTriS (Z.shift (-1)) ((X.shift 1).shift (-1)) ((Y.shift 1).shift (-1)) at h3
  simpa using h3

/-- `ext` with the rotated term in the second argument. -/
lemma SRepS.ext_rot_right (W X : SRepS S) (r : ℤ) :
    W.ext ⟨X.X, X.s + 1⟩ r = W.ext X (r + 1) :=
  SRepS.ext_shift_right W X 1 r

/-- `ext` with the rotated term in the first argument. -/
lemma SRepS.ext_rot_left (X W : SRepS S) (r : ℤ) :
    (⟨X.X, X.s + 1⟩ : SRepS S).ext W r = X.ext W (r - 1) :=
  SRepS.ext_shift_left X W 1 r

/-- **Covariant long exact sequence of a triangle** `X → Y → Z → X[1]`, in dimension form: each
term of `… → Ext^r(W,X) → Ext^r(W,Y) → Ext^r(W,Z) → Ext^{r+1}(W,X) → …` is at most the sum of
its two neighbours. -/
theorem IsTriS.ext_left {X Y Z : SRepS S} (h : IsTriS X Y Z) (W : SRepS S) (r : ℤ) :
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
    simp only [SRepS.ext]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  | @rot X Y Z _ ih =>
    simp only [SRepS.ext_rot_right]
    refine ⟨(ih r).2.2, ?_, ?_⟩
    · rw [show r - 1 + 1 = r by ring]
      have := (ih r).1
      omega
    · have := (ih (r + 1)).2.1
      rwa [show r + 1 - 1 = r by ring] at this

/-- **Contravariant long exact sequence of a triangle** `X → Y → Z → X[1]`, in dimension form:
each term of `… → Ext^{r-1}(X,W) → Ext^r(Z,W) → Ext^r(Y,W) → Ext^r(X,W) → Ext^{r+1}(Z,W) → …`
is at most the sum of its two neighbours. -/
theorem IsTriS.ext_right {X Y Z : SRepS S} (h : IsTriS X Y Z) (W : SRepS S) (r : ℤ) :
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
    simp only [SRepS.ext]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  | @rot X Y Z _ ih =>
    simp only [SRepS.ext_rot_left]
    refine ⟨?_, ?_, ?_⟩
    · have := (ih r).2.2
      omega
    · rw [show r + 1 - 1 = r by ring]
      have := (ih r).1
      omega
    · have := (ih (r - 1)).2.1
      rwa [show r - 1 + 1 = r by ring] at this

/-- Classes are additive on triangles. -/
theorem IsTriS.cls {X Y Z : SRepS S} (h : IsTriS X Y Z) : Y.cls = X.cls + Z.cls := by
  induction h with
  | ses E s => simp only [SRepS.cls, E.dimv_eq, smul_add]
  | @rot X Y Z _ ih =>
    rw [show (⟨X.X, X.s + 1⟩ : SRepS S) = X.shift 1 from rfl, SRepS.cls_shift_one, ih]
    abel

end Triangles

end QuiverMutation.Skew
