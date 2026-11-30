import QuiverMutation.Wide.Basic

/-!
# Simple objects of a wide subcategory (Route A, Step B)

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`, §2 Step B. Let `W` be a wide subcategory of `Rep k B0`.

* `IsWSimple W S`: `S ∈ W` is nonzero and every vertexwise injective `Y → S` with `Y ∈ W` is zero or
  vertexwise surjective (no proper nonzero `W`-subobject).
* `IsWSimple.injective_of_ne_zero`, `IsWSimple.surjective_of_ne_zero`: a nonzero morphism out of
  (into) a `W`-simple, with the other end in `W`, is vertexwise injective (surjective).
* **Schur's lemma**: `IsWSimple.bijective_of_ne_zero` (a nonzero map between `W`-simples is an
  isomorphism), `IsWSimple.homDim_eq_zero_of_not_iso` (non-isomorphic `W`-simples are
  Hom-orthogonal), `IsWSimple.isUnit_end` (every nonzero endomorphism is invertible).
* `Filt P`: the extension closure of `P` together with the zero objects (objects with a finite
  filtration with factors in `P`); `IsWide.filt_wSimple`: **every object of `W` has a finite
  filtration by `W`-simples** (strong induction on the total dimension `Rep.tdim`).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Total dimension -/

/-- The total dimension `Σᵢ dim Xᵢ`. -/
noncomputable def Rep.tdim (X : Rep k B0) : ℕ := ∑ i, finrank k (X.V i)

lemma SES.tdim_eq {A B C : Rep k B0} (E : SES A B C) : B.tdim = A.tdim + C.tdim := by
  have h := E.dimv_eq
  unfold Rep.tdim
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun h i
  simp only [Rep.dimv, Pi.add_apply] at this
  exact_mod_cast this

lemma isZeroRep_iff_tdim (X : Rep k B0) : IsZeroRep X ↔ X.tdim = 0 := by
  unfold IsZeroRep Rep.tdim Rep.dimv
  rw [Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i
    have := congrFun h i
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
    exact this
  · intro h
    funext i
    simp [h i]

lemma RepIso.tdim_eq {X Y : Rep k B0} (e : RepIso X Y) : X.tdim = Y.tdim := by
  unfold Rep.tdim
  exact Finset.sum_congr rfl fun i _ => (e.e i).finrank_eq

lemma IsZeroRep.of_iso {X Y : Rep k B0} (e : RepIso X Y) (hX : IsZeroRep X) : IsZeroRep Y := by
  rw [isZeroRep_iff_tdim] at hX ⊢
  rw [← e.tdim_eq, hX]

/-- A morphism vanishing on a zero representation (or into one) is zero. -/
lemma HomSp.eq_zero_of_isZeroRep_left {X Y : Rep k B0} (hX : IsZeroRep X) (f : HomSp X Y) :
    f = 0 :=
  HomSp.ext' fun i x => by
    have := (isZeroRep_iff X).1 hX i
    rw [Subsingleton.elim x 0, map_zero, HomSp.zero_apply]

lemma HomSp.eq_zero_of_isZeroRep_right {X Y : Rep k B0} (hY : IsZeroRep Y) (f : HomSp X Y) :
    f = 0 :=
  HomSp.ext' fun i _ => @Subsingleton.elim _ ((isZeroRep_iff Y).1 hY i) _ _

/-! ### Isomorphisms from bijective morphisms -/

/-- A vertexwise bijective morphism is an isomorphism. -/
noncomputable def RepIso.ofBij {X Y : Rep k B0} (f : HomSp X Y)
    (hf : ∀ i, Function.Bijective (f.1 i)) : RepIso X Y where
  e i := LinearEquiv.ofBijective (f.1 i) (hf i)
  comm i j a x := HomSp.comm f i j a x

@[simp] lemma RepIso.ofBij_apply {X Y : Rep k B0} (f : HomSp X Y)
    (hf : ∀ i, Function.Bijective (f.1 i)) (i : Fin n) (x : X.V i) :
    (RepIso.ofBij f hf).e i x = f.1 i x := rfl

/-- The morphism underlying an isomorphism. -/
def RepIso.hom {X Y : Rep k B0} (e : RepIso X Y) : HomSp X Y :=
  ⟨fun i => (e.e i : X.V i →ₗ[k] Y.V i), mem_HomSp.2 fun i j a => LinearMap.ext fun x => e.comm i j a x⟩

@[simp] lemma RepIso.hom_apply {X Y : Rep k B0} (e : RepIso X Y) (i : Fin n) (x : X.V i) :
    e.hom.1 i x = e.e i x := rfl

/-! ### Simple objects of a subcategory -/

/-- `S` is **simple in `W`**: `S ∈ W`, `S ≠ 0`, and every vertexwise injective morphism `Y → S` with
`Y ∈ W` has `Y = 0` or is vertexwise surjective. -/
def IsWSimple (W : Rep k B0 → Prop) (S : Rep k B0) : Prop :=
  W S ∧ ¬ IsZeroRep S ∧ ∀ (Y : Rep k B0) (f : HomSp Y S), W Y →
    (∀ i, Function.Injective (f.1 i)) → IsZeroRep Y ∨ ∀ i, Function.Surjective (f.1 i)

section Simple

variable {W : Rep k B0 → Prop} (hW : IsWide W)
include hW

/-- A nonzero morphism out of a `W`-simple into an object of `W` is vertexwise injective. -/
theorem IsWSimple.injective_of_ne_zero {S N : Rep k B0} (hS : IsWSimple W S) (hN : W N)
    (f : HomSp S N) (hf : f ≠ 0) : ∀ i, Function.Injective (f.1 i) := by
  rcases hS.2.2 (kerRep f) (kerIncl f) (hW.ker f hS.1 hN) (kerIncl_injective f) with h | h
  · intro i
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have := (isZeroRep_iff _).1 h i
    have e : (⟨x, hx⟩ : LinearMap.ker (f.1 i)) = 0 := Subsingleton.elim _ _
    exact (Submodule.mem_bot k).2 (congrArg Subtype.val e)
  · exfalso
    refine hf (HomSp.ext' fun i x => ?_)
    obtain ⟨y, hy⟩ := h i x
    rw [← hy, HomSp.zero_apply]
    exact y.2

/-- A nonzero morphism from an object of `W` into a `W`-simple is vertexwise surjective. -/
theorem IsWSimple.surjective_of_ne_zero {S N : Rep k B0} (hS : IsWSimple W S) (hN : W N)
    (f : HomSp N S) (hf : f ≠ 0) : ∀ i, Function.Surjective (f.1 i) := by
  rcases hS.2.2 (imRep f) (imIncl f) (hW.im f hN hS.1) (imIncl_injective f) with h | h
  · exfalso
    refine hf (HomSp.ext' fun i x => ?_)
    have := (isZeroRep_iff _).1 h i
    have e : (imProj f).1 i x = 0 := Subsingleton.elim _ _
    have := congrArg Subtype.val e
    rw [imProj_apply_coe] at this
    rw [this, HomSp.zero_apply]
    rfl
  · intro i y
    obtain ⟨⟨_, ⟨x, rfl⟩⟩, hx⟩ := h i y
    exact ⟨x, hx⟩

/-- **Schur's lemma**: a nonzero morphism between `W`-simples is vertexwise bijective. -/
theorem IsWSimple.bijective_of_ne_zero {S S' : Rep k B0} (hS : IsWSimple W S)
    (hS' : IsWSimple W S') (f : HomSp S S') (hf : f ≠ 0) : ∀ i, Function.Bijective (f.1 i) :=
  fun i => ⟨hS.injective_of_ne_zero hW hS'.1 f hf i, hS'.surjective_of_ne_zero hW hS.1 f hf i⟩

/-- **Schur's lemma**: `W`-simples are isomorphic or Hom-orthogonal. -/
theorem IsWSimple.homDim_eq_zero_of_not_iso {S S' : Rep k B0} (hS : IsWSimple W S)
    (hS' : IsWSimple W S') (h : IsEmpty (RepIso S S')) : homDim S S' = 0 := by
  rw [homDim_eq_zero_iff]
  intro f
  by_contra hf
  exact h.false (RepIso.ofBij f (hS.bijective_of_ne_zero hW hS' f hf))

/-- **Schur's lemma**: every nonzero endomorphism of a `W`-simple has a two-sided inverse. -/
theorem IsWSimple.isUnit_end {S : Rep k B0} (hS : IsWSimple W S) (φ : HomSp S S) (hφ : φ ≠ 0) :
    ∃ ψ : HomSp S S, HomSp.comp ψ φ = HomSp.id S ∧ HomSp.comp φ ψ = HomSp.id S := by
  let e := RepIso.ofBij φ (hS.bijective_of_ne_zero hW hS φ hφ)
  refine ⟨e.symm.hom, HomSp.ext' fun i x => ?_, HomSp.ext' fun i x => ?_⟩
  · change (e.e i).symm (e.e i x) = x
    exact (e.e i).symm_apply_apply x
  · change e.e i ((e.e i).symm x) = x
    exact (e.e i).apply_symm_apply x

end Simple

/-! ### Filtrations -/

/-- The extension closure of `P` together with the zero objects: objects with a finite filtration
whose factors satisfy `P`. -/
inductive Filt (P : Rep k B0 → Prop) : Rep k B0 → Prop
  | zero {X : Rep k B0} : IsZeroRep X → Filt P X
  | base {X : Rep k B0} : P X → Filt P X
  | ext {A B C : Rep k B0} : SES A B C → Filt P A → Filt P C → Filt P B

theorem Filt.mono {P P' : Rep k B0 → Prop} (h : ∀ X, P X → P' X) {X : Rep k B0} (hX : Filt P X) :
    Filt P' X := by
  induction hX with
  | zero hX => exact Filt.zero hX
  | base hX => exact Filt.base (h _ hX)
  | ext E _ _ ihA ihC => exact Filt.ext E ihA ihC

/-- A wide subcategory contains the filtered objects of any of its subclasses. -/
theorem IsWide.of_filt {W P : Rep k B0 → Prop} (hW : IsWide W) {Y : Rep k B0} (hY : W Y)
    (hP : ∀ X, P X → W X) {X : Rep k B0} (hX : Filt P X) : W X := by
  induction hX with
  | zero hX => exact hW.zero hY hX
  | base hX => exact hP _ hX
  | ext E _ _ ihA ihC => exact hW.ext E ihA ihC

/-- **Step B**: every object of a wide subcategory `W` has a finite filtration by `W`-simples. -/
theorem IsWide.filt_wSimple {W : Rep k B0 → Prop} (hW : IsWide W) {M : Rep k B0} (hM : W M) :
    Filt (IsWSimple W) M := by
  induction h : M.tdim using Nat.strong_induction_on generalizing M with
  | _ d ih =>
  by_cases hz : IsZeroRep M
  · exact Filt.zero hz
  by_cases hs : IsWSimple W M
  · exact Filt.base hs
  -- a proper nonzero `W`-subobject `Y ↪ M`
  have : ∃ (Y : Rep k B0) (f : HomSp Y M), W Y ∧ (∀ i, Function.Injective (f.1 i)) ∧
      ¬ IsZeroRep Y ∧ ¬ ∀ i, Function.Surjective (f.1 i) := by
    by_contra hcon
    push Not at hcon
    refine hs ⟨hM, hz, fun Y f hY hf => ?_⟩
    by_cases hY0 : IsZeroRep Y
    · exact Or.inl hY0
    · exact Or.inr (hcon Y f hY hf hY0)
  obtain ⟨Y, f, hY, hf, hY0, hfs⟩ := this
  have hE := (cokerSES f hf).tdim_eq
  have hC0 : ¬ IsZeroRep (cokerRep f) := by
    intro hC
    refine hfs fun i y => ?_
    have := (isZeroRep_iff _).1 hC i
    have e : (Submodule.Quotient.mk y : (cokerRep f).V i) = 0 := Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact ⟨x, hx⟩
  rw [isZeroRep_iff_tdim] at hY0 hC0
  refine Filt.ext (cokerSES f hf) (ih Y.tdim (by omega) hY rfl)
    (ih (cokerRep f).tdim (by omega) (hW.coker f hY hM) rfl)

end QuiverMutation.ST
