/-
New file of the Ren backport (not in https://github.com/32805433/Small-Groups): local copies of lemmas that the
backported files use but that are missing from Lean v4.30.0-rc2 core or the Mathlib of this repository.
Each lemma states the same fact as its upstream namesake (Lean core > v4.30, or Mathlib; Mathlib proofs are copied
from Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Nov 2026, Apache 2.0, with minimal edits).
All lemmas are placed under their upstream (root-namespace) names, none of which exists in this Mathlib or in the
KLR backport. (They are deliberately not put in `namespace Ren`: a namespace `Ren.Subgroup` would make
`open Subgroup` inside the `Ren`-wrapped files resolve to `Ren.Subgroup` only.)
-/
module

public import QuiverMutation.Ren.Compat.Imports
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-- Copied from Lean core (> v4.30), stated via `List.getElem?_inj`. -/
theorem List.Nodup.eq_of_getElem?_eq {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (he : l[i]? = l[j]?) : i = j :=
  (List.getElem?_inj hi h).1 he

universe u

/-- Copied from Lean core (> v4.30): the `ite` with a true condition. -/
theorem ite_eq_left {α : Sort u} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

/-- Copied from Lean core (> v4.30): the `ite` with a false condition. -/
theorem ite_eq_right {α : Sort u} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

/-- Copied from Lean core (> v4.30): the `dite` with a true condition. -/
theorem dite_eq_left {α : Sort u} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h

/-- Copied from Lean core (> v4.30): the `dite` with a false condition. -/
theorem dite_eq_right {α : Sort u} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h

/-- Copied from Mathlib `Mathlib/GroupTheory/Subgroup/Center.lean`. -/
theorem Subgroup.normal_of_le_center {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ≤ Subgroup.center G) : H.Normal :=
  ⟨fun a ha b ↦ by simpa [Subgroup.mem_center_iff.mp (hH ha) b]⟩

/-- Copied from Mathlib `Mathlib/GroupTheory/QuotientGroup/Defs.lean`. -/
theorem QuotientGroup.injective_lift_iff {G M : Type*} [Group G] [Group M] (N : Subgroup G)
    [nN : N.Normal] (φ : G →* M) (HN : N ≤ φ.ker) :
    Function.Injective (QuotientGroup.lift N φ HN) ↔ N = φ.ker := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, Subgroup.map_eq_bot_iff]
  grind [QuotientGroup.ker_mk']

/-- Copied from Mathlib `Mathlib/Data/ZMod/Basic.lean`. -/
theorem ZMod.isUnit_natCast_iff_not_dvd_pow {p d a : ℕ} (hp : p.Prime) (hd : 0 < d) :
    IsUnit (a : ZMod (p ^ d)) ↔ ¬ p ∣ a := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hd, Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

/-- Copied from Mathlib `Mathlib/Algebra/Group/Hom/Defs.lean` (additive `Monoid.End.ext`). -/
theorem AddMonoid.End.ext {A : Type*} [AddZeroClass A] {f g : AddMonoid.End A}
    (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Copied from Mathlib `Mathlib/GroupTheory/Commutator/Basic.lean`. -/
theorem map_commutator_of_surjective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) : (commutator G).map f = commutator G' := by
  rw [map_commutator_eq, f.range_eq_top_of_surjective hf, commutator_def]

/-- Copied from Mathlib `Mathlib/Algebra/Group/Subgroup/Basic.lean` (proof adapted). -/
theorem Subgroup.normalClosure_union {G : Type*} [Group G] (s t : Set G) :
    Subgroup.normalClosure (s ∪ t) =
      Subgroup.normalClosure s ⊔ Subgroup.normalClosure t := by
  simp_rw [Subgroup.normalClosure, Group.conjugatesOfSet, Set.biUnion_union,
    Subgroup.closure_union]

/-- Mathlib's current name for `Subgroup.IsNormalClosureFG` (same definition; renamed upstream 2026-06-25):
`N` is the normal closure of a finite set. -/
abbrev Subgroup.IsFinitelyNormallyGenerated {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.IsNormalClosureFG

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
protected theorem Subgroup.IsFinitelyNormallyGenerated.map {G H : Type*} [Group G] [Group H]
    {N : Subgroup G} (hN : N.IsFinitelyNormallyGenerated) {f : G →* H} (hf : Function.Surjective f) :
    (N.map f).IsFinitelyNormallyGenerated :=
  Subgroup.IsNormalClosureFG.map hN hf

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
theorem Subgroup.IsFinitelyNormallyGenerated.of_FG {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [h : Group.FG N] : N.IsFinitelyNormallyGenerated := by
  obtain ⟨S, rfl, hS⟩ := N.fg_iff.mp ((Group.fg_iff_subgroup_fg N).mp h)
  exact ⟨S, hS, le_antisymm (Subgroup.normalClosure_le_normal Subgroup.subset_closure)
    Subgroup.closure_le_normalClosure⟩

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
protected theorem Subgroup.IsFinitelyNormallyGenerated.bot {G : Type*} [Group G] :
    (⊥ : Subgroup G).IsFinitelyNormallyGenerated :=
  Subgroup.IsNormalClosureFG.bot

open Function Set in
/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
protected theorem Subgroup.IsFinitelyNormallyGenerated.comap {G H : Type*} [Group G] [Group H]
    {N : Subgroup H} (hN : N.IsFinitelyNormallyGenerated) {f : G →* H} (hf : Surjective f)
    (hf' : f.ker.IsFinitelyNormallyGenerated) : (N.comap f).IsFinitelyNormallyGenerated := by
  obtain ⟨S, hS_fin, hS⟩ := hN
  obtain ⟨T, hT_fin, hT⟩ := hf'
  have : ∃ S', S'.Finite ∧ f '' S' = S :=
    ⟨surjInv hf '' S, hS_fin.image _, by rw [← image_comp, comp_surjInv, image_id]⟩
  clear hS_fin
  obtain ⟨S, hS_fin, rfl⟩ := this
  refine ⟨S ∪ T, hS_fin.union hT_fin, ?_⟩
  rw [← hS, ← Subgroup.map_normalClosure S f hf, Subgroup.comap_map_eq, ← hT,
    Subgroup.normalClosure_union]

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
theorem Group.IsFinitelyPresented.of_surjective {G H : Type*} [Group G] [Group H]
    [hG : Group.IsFinitelyPresented G] (f : G →* H)
    (hf_surj : Function.Surjective f) (hf_ker : f.ker.IsFinitelyNormallyGenerated) :
    Group.IsFinitelyPresented H := by
  obtain ⟨n, φ, hφ_surj, hφ_ker⟩ := hG.out
  refine ⟨n, f.comp φ, hf_surj.comp hφ_surj, ?_⟩
  rw [← MonoidHom.comap_ker]
  exact Subgroup.IsFinitelyNormallyGenerated.comap hf_ker hφ_surj hφ_ker

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/
theorem Group.IsFinitelyPresented.quotient {G : Type*} [Group G]
    [hG : Group.IsFinitelyPresented G] (N : Subgroup G) [N.Normal]
    (hN : N.IsFinitelyNormallyGenerated) : Group.IsFinitelyPresented (G ⧸ N) :=
  Group.IsFinitelyPresented.of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).symm ▸ hN)


/-! Copied from Mathlib `Mathlib/GroupTheory/PresentedGroup.lean` (proof of `coprodPresentations` adapted:
`PresentedGroup.map` is missing here, `toGroup` is used instead) and
`Mathlib/GroupTheory/FinitelyPresentedGroup.lean`. -/

namespace PresentedGroup
variable {α β : Type*} (rels₁ : Set (FreeGroup α)) (rels₂ : Set (FreeGroup β))

def toCoprod : α ⊕ β → Monoid.Coprod (PresentedGroup rels₁) (PresentedGroup rels₂) :=
  Sum.elim (Monoid.Coprod.inl ∘ .of) (Monoid.Coprod.inr ∘ .of)

lemma lift_toCoprod_eq_one (r : FreeGroup (α ⊕ β))
    (hr : r ∈ FreeGroup.map Sum.inl '' rels₁ ∪ FreeGroup.map Sum.inr '' rels₂) :
    FreeGroup.lift (toCoprod rels₁ rels₂) r = 1 := by
  have h1 : (FreeGroup.lift (toCoprod rels₁ rels₂)).comp (FreeGroup.map Sum.inl) =
      Monoid.Coprod.inl.comp (mk rels₁) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have h2 : (FreeGroup.lift (toCoprod rels₁ rels₂)).comp (FreeGroup.map Sum.inr) =
      Monoid.Coprod.inr.comp (mk rels₂) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := hr
  · rw [← MonoidHom.comp_apply, h1, MonoidHom.comp_apply, one_of_mem hr, map_one]
  · rw [← MonoidHom.comp_apply, h2, MonoidHom.comp_apply, one_of_mem hr, map_one]

def coprodPresentations :
    PresentedGroup (FreeGroup.map Sum.inl '' rels₁ ∪ FreeGroup.map Sum.inr '' rels₂) ≃*
    Monoid.Coprod (PresentedGroup rels₁) (PresentedGroup rels₂) :=
  let U := FreeGroup.map Sum.inl '' rels₁ ∪ FreeGroup.map Sum.inr '' rels₂
  have e1 : FreeGroup.lift (fun a ↦ (of (Sum.inl a) : PresentedGroup U)) =
      (mk U).comp (FreeGroup.map Sum.inl) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have e2 : FreeGroup.lift (fun b ↦ (of (Sum.inr b) : PresentedGroup U)) =
      (mk U).comp (FreeGroup.map Sum.inr) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  MonoidHom.toMulEquiv
    (toGroup (lift_toCoprod_eq_one rels₁ rels₂))
    (Monoid.Coprod.lift
      (toGroup (f := fun a ↦ (of (Sum.inl a) : PresentedGroup U)) fun r hr ↦ by
        rw [e1, MonoidHom.comp_apply]; exact one_of_mem (.inl ⟨r, hr, rfl⟩))
      (toGroup (f := fun b ↦ (of (Sum.inr b) : PresentedGroup U)) fun r hr ↦ by
        rw [e2, MonoidHom.comp_apply]; exact one_of_mem (.inr ⟨r, hr, rfl⟩)))
    (ext <| Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
    (Monoid.Coprod.hom_ext (ext fun _ ↦ rfl) (ext fun _ ↦ rfl))

end PresentedGroup

namespace Group.IsFinitelyPresented

instance instPresentedGroup {α : Type*} [Finite α] (s : Set (FreeGroup α)) [Finite s] :
    IsFinitelyPresented (PresentedGroup s) :=
  of_surjective (PresentedGroup.mk s) (PresentedGroup.mk_surjective s)
    ⟨s, ‹_›, (QuotientGroup.ker_mk' (Subgroup.normalClosure s)).symm⟩

open QuotientGroup in
theorem exists_mulEquiv_presentedGroup {G : Type*} [Group G] [hg : IsFinitelyPresented G] :
    ∃ n : ℕ, ∃ s : Set (FreeGroup (Fin n)), Set.Finite s ∧ Nonempty (G ≃* PresentedGroup s) := by
  obtain ⟨n, φ, hφ, s, hs, hsφ⟩ := hg
  exact ⟨n, s, hs, ⟨(quotientKerEquivOfSurjective φ hφ).symm.trans (quotientMulEquivOfEq hsφ.symm)⟩⟩

instance instCoprod {G H : Type*} [Group G] [Group H] [IsFinitelyPresented G] [IsFinitelyPresented H] :
    IsFinitelyPresented (Monoid.Coprod G H) := by
  obtain ⟨_, sG, ⟨_ : Finite sG, ⟨φG⟩⟩⟩ := exists_mulEquiv_presentedGroup (G := G)
  obtain ⟨_, sH, ⟨_ : Finite sH, ⟨φH⟩⟩⟩ := exists_mulEquiv_presentedGroup (G := H)
  exact equiv ((PresentedGroup.coprodPresentations sG sH).trans (MulEquiv.coprodCongr φG φH).symm)
    inferInstance

/-- Copied from Mathlib `Mathlib/GroupTheory/FinitelyPresentedGroup.lean` (any finite group is finitely
presented; proof adapted: `FreeGroup.prod` is missing here, a finite generating set is used instead). -/
instance instOfFinite (G : Type*) [Group G] [Finite G] : IsFinitelyPresented G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let φ : FreeGroup (Fin n) →* G := FreeGroup.lift (fun i => e.symm i)
  have hφ : Function.Surjective φ := fun g => ⟨FreeGroup.of (e g), by simp [φ]⟩
  refine ⟨n, φ, hφ, ?_⟩
  haveI : φ.ker.FiniteIndex := inferInstance
  haveI : Group.FG φ.ker := Subgroup.fg_of_index_ne_zero _
  exact Subgroup.IsFinitelyNormallyGenerated.of_FG φ.ker

end Group.IsFinitelyPresented

/-! Copied from Mathlib `Mathlib/GroupTheory/Commutator/Basic.lean` and
`Mathlib/Algebra/Group/Subgroup/Ker.lean`. `commutator_sup_right` is re-proved here with the same statement
(the upstream proof uses several lemmas missing from this Mathlib). -/

namespace Subgroup

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutator_top_right_eq_bot_iff_le_center {H : Subgroup G} :
    ⁅H, (⊤ : Subgroup G)⁆ = ⊥ ↔ H ≤ center G := by
  rw [commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ]

theorem commutator_center_left (H : Subgroup G) : ⁅center G, H⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr <| center_le_centralizer _

theorem map_top {N : Type*} [Group N] (f : G →* N) : (⊤ : Subgroup G).map f = f.range :=
  (MonoidHom.range_eq_map f).symm

theorem commutator_sup_right (H K N : Subgroup G) [N.Normal] : ⁅H ⊔ K, N⁆ = ⁅H, N⁆ ⊔ ⁅K, N⁆ := by
  refine le_antisymm ?_ (sup_le (commutator_mono le_sup_left le_rfl) (commutator_mono le_sup_right le_rfl))
  set L := ⁅H, N⁆ ⊔ ⁅K, N⁆ with hL
  have hLN : L ≤ N := sup_le (commutator_le_right H N) (commutator_le_right K N)
  have hconj : ∀ A : Subgroup G, ⁅A, N⁆ ≤ L → ∀ g ∈ A, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
    intro A hA g hg x hx
    have hc : ⁅g, x⁆ ∈ L := hA (commutator_mem_commutator hg (hLN hx))
    have : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
    rw [this]; exact L.mul_mem hc hx
  have hnorm : ∀ A : Subgroup G, ⁅A, N⁆ ≤ L → A ≤ normalizer (L : Set G) := by
    intro A hA g hg x
    refine ⟨hconj A hA g hg x, fun h ↦ ?_⟩
    have := hconj A hA g⁻¹ (A.inv_mem hg) _ h
    simpa [mul_assoc] using this
  let S : Subgroup G :=
    { carrier := {a | a ∈ normalizer (L : Set G) ∧ ∀ b ∈ N, ⁅a, b⁆ ∈ L}
      one_mem' := ⟨one_mem _, fun b _ ↦ by simp [L.one_mem]⟩
      mul_mem' := by
        rintro a₁ a₂ ⟨h₁, k₁⟩ ⟨h₂, k₂⟩
        refine ⟨mul_mem h₁ h₂, fun b hb ↦ ?_⟩
        have e : ⁅a₁ * a₂, b⁆ = (a₁ * ⁅a₂, b⁆ * a₁⁻¹) * ⁅a₁, b⁆ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact L.mul_mem ((h₁ _).1 (k₂ b hb)) (k₁ b hb)
      inv_mem' := by
        rintro a ⟨h, k⟩
        refine ⟨inv_mem h, fun b hb ↦ ?_⟩
        have e : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅a, b⁆⁻¹ * a⁻¹⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact ((inv_mem h) _).1 (L.inv_mem (k b hb)) }
  have hHS : H ≤ S := fun g hg ↦ ⟨hnorm H le_sup_left hg, fun b hb ↦
    (le_sup_left : ⁅H, N⁆ ≤ L) (commutator_mem_commutator hg hb)⟩
  have hKS : K ≤ S := fun g hg ↦ ⟨hnorm K le_sup_right hg, fun b hb ↦
    (le_sup_right : ⁅K, N⁆ ≤ L) (commutator_mem_commutator hg hb)⟩
  rw [commutator_le]
  intro a ha b hb
  exact (sup_le hHS hKS ha).2 b hb

theorem commutator_sup_left (N H K : Subgroup G) [N.Normal] : ⁅N, H ⊔ K⁆ = ⁅N, H⁆ ⊔ ⁅N, K⁆ := by
  simp_rw [commutator_comm N, commutator_sup_right]

end Subgroup

/-- Copied from Mathlib `Mathlib/Algebra/Group/Pi/Hom.lean` (there renamed from `Pi.monoidHom`, 2026-05-29). -/
abbrev MonoidHom.pi {I : Type*} {f : I → Type*} [∀ i, MulOneClass (f i)] {γ : Type*} [MulOneClass γ]
    (g : ∀ i, γ →* f i) : γ →* ∀ i, f i :=
  Pi.monoidHom g

/-- Copied from Mathlib (`MonoidHom.pi_apply`, generated by `simps` there). -/
@[simp] theorem MonoidHom.pi_apply {I : Type*} {f : I → Type*} [∀ i, MulOneClass (f i)] {γ : Type*}
    [MulOneClass γ] (g : ∀ i, γ →* f i) (x : γ) (i : I) : MonoidHom.pi g x i = g i x := rfl

/-- Copied from Mathlib (there renamed from `Pi.monoidHom_injective`). -/
theorem MonoidHom.pi_injective {I : Type*} {f : I → Type*} [Nonempty I] [∀ i, MulOneClass (f i)]
    {γ : Type*} [MulOneClass γ] (g : ∀ i, γ →* f i) (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (MonoidHom.pi g) :=
  Pi.monoidHom_injective g hg

/-! Elementary commutator identities, copied from Mathlib `Mathlib/GroupTheory/Commutator/Basic.lean`
(multiplicative versions only; the last three subgroup lemmas have adapted proofs). -/

section CommutatorElement

open scoped commutatorElement

variable {G : Type*} [Group G] {g₁ g₂ g₃ g : G}



theorem conj_eq_commutatorElement_mul : MulAut.conj g₁ g₂ = ⁅g₁, g₂⁆ * g₂ := by
  simp [commutatorElement_def]

theorem commutatorElement_mul_left_eq_conj_mul (a b c : G) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_right_eq_mul_conj (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * b * ⁅a, c⁆ * b⁻¹ := by
  simp [mul_assoc, commutatorElement_def]


theorem Commute.commutatorElement_pow_left {a b : G} (h : Commute a ⁅a, b⁆) (n : ℕ) :
    ⁅a, b⁆ ^ n = ⁅a ^ n, b⁆ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', commutatorElement_mul_left_eq_conj_mul, ← ih,
      (h.pow_right n).eq, mul_inv_cancel_right]


theorem Commute.commutatorElement_pow_right {a b : G} (h : Commute b ⁅a, b⁆) (n : ℕ) :
    ⁅a, b⁆ ^ n = ⁅a, b ^ n⁆ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', commutatorElement_mul_right_eq_mul_conj, ← ih,
        (h.pow_right n).right_comm, mul_inv_cancel_right]


theorem commutatorElement_inv_left (a b : G) : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅b, a⁆ * a := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_inv_right (a b : G) : ⁅a, b⁻¹⁆ = b⁻¹ * ⁅b, a⁆ * b := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem conj_commutatorElement_left_commutatorElement_mul (a b c : G) :
    a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹ * c * ⁅⁅c⁻¹, a⁆, b⁆ * c⁻¹ * b * ⁅⁅b⁻¹, c⁆, a⁆ * b⁻¹ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem conj_commutatorElement_right_commutatorElement_mul (a b c : G) :
    b * ⁅a, ⁅b⁻¹, c⁆⁆ * b⁻¹ * c * ⁅b, ⁅c⁻¹, a⁆⁆ * c⁻¹ * a * ⁅c, ⁅a⁻¹, b⁆⁆ * a⁻¹ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem commutatorElement_commutatorElement_conj_mul (a b c : G) :
    ⁅⁅a, b⁆, b * c * b⁻¹⁆ * ⁅⁅b, c⁆, c * a * c⁻¹⁆ * ⁅⁅c, a⁆, a * b * a⁻¹⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]

/-- **The Hall-Witt identity** -/

theorem commutatorElement_conj_commutatorElement_mul (a b c : G) :
    ⁅a * b * a⁻¹, ⁅c, a⁆⁆ * ⁅c * a * c⁻¹, ⁅b, c⁆⁆ * ⁅b * c * b⁻¹, ⁅a, b⁆⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_left_mul (a b c : G) : ⁅a * b, c⁆ * ⁅c * a, b⁆ * ⁅b * c, a⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]


theorem commutatorElement_mul_right_mul (a b c : G) : ⁅a, b * c⁆ * ⁅b, c * a⁆ * ⁅c, a * b⁆ = 1 := by
  simp [mul_assoc, commutatorElement_def]

namespace Subgroup
variable {H K H₁ H₂ K₁ K₂ : Subgroup G}
theorem commutator_mono_left (h : H₁ ≤ H₂) : ⁅H₁, K⁆ ≤ ⁅H₂, K⁆ := commutator_mono h le_rfl
theorem commutator_mono_right (h : K₁ ≤ K₂) : ⁅H, K₁⁆ ≤ ⁅H, K₂⁆ := commutator_mono le_rfl h
theorem commutator_top_left_eq_bot_iff_le_center : ⁅(⊤ : Subgroup G), H⁆ = ⊥ ↔ H ≤ center G := by
  rw [commutator_comm, commutator_top_right_eq_bot_iff_le_center]
theorem commutator_center_right (H : Subgroup G) : ⁅H, center G⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr fun h _ ↦
    Subgroup.mem_centralizer_iff.mpr fun z hz ↦ (Subgroup.mem_center_iff.mp hz h).symm
theorem commutator_le_of_le {K : Subgroup G} (h₁ : K₁ ≤ K) (h₂ : K₂ ≤ K) : ⁅K₁, K₂⁆ ≤ K :=
  commutator_le.mpr fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem (h₁ ha) (h₂ hb)) (K.inv_mem (h₁ ha))) (K.inv_mem (h₂ hb))
end Subgroup

end CommutatorElement
