import QuiverMutation.Surfaces.PunctureE1

/-!
# The class of genus-0 surfaces with at most two boundary components is preserved by the reductions
(SURF, milestone M5)
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- Boundary components correspond under maps preserving the component relation in both directions. -/
lemma bcomp_eq_of_maps {G1 : Gluing D1} {G2 : Gluing D2} (f : G1.Bdry → G2.Bdry) (g : G2.Bdry → G1.Bdry)
    (hf : ∀ b, EqvGen (fun a c => c = G2.bsuccB a) (f b) (f (G1.bsuccB b)))
    (hg : ∀ b, EqvGen (fun a c => c = G1.bsuccB a) (g b) (g (G2.bsuccB b)))
    (hgf : ∀ b, EqvGen (fun a c => c = G1.bsuccB a) (g (f b)) b)
    (hfg : ∀ b, EqvGen (fun a c => c = G2.bsuccB a) (f (g b)) b) : G1.bcomp = G2.bcomp := by
  classical
  have mapf : ∀ a b, EqvGen (fun a c => c = G1.bsuccB a) a b → EqvGen (fun a c => c = G2.bsuccB a) (f a) (f b) := by
    intro a b hab
    induction hab with
    | rel x y hxy => subst hxy; exact hf x
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  have mapg : ∀ a b, EqvGen (fun a c => c = G2.bsuccB a) a b → EqvGen (fun a c => c = G1.bsuccB a) (g a) (g b) := by
    intro a b hab
    induction hab with
    | rel x y hxy => subst hxy; exact hg x
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  unfold bcomp
  let F : Quotient G1.bcompSetoid → Quotient G2.bcompSetoid :=
    Quotient.map f (fun a b hab => mapf a b hab)
  let Gm : Quotient G2.bcompSetoid → Quotient G1.bcompSetoid :=
    Quotient.map g (fun a b hab => mapg a b hab)
  refine Fintype.card_congr ⟨F, Gm, fun x => ?_, fun y => ?_⟩
  · induction x using Quotient.inductionOn with
    | h b => exact Quotient.sound (hgf b)
  · induction y using Quotient.inductionOn with
    | h b => exact Quotient.sound (hfg b)

/-- A bijection of boundary segments commuting with the successor preserves the number of components. -/
lemma bcomp_eq_of_equiv {G1 : Gluing D1} {G2 : Gluing D2} (φ : G1.Bdry ≃ G2.Bdry)
    (hφ : ∀ b, φ (G1.bsuccB b) = G2.bsuccB (φ b)) : G1.bcomp = G2.bcomp := by
  refine bcomp_eq_of_maps φ φ.symm (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · rw [hφ]; exact EqvGen.rel _ _ rfl
  · have : φ.symm (G2.bsuccB b) = G1.bsuccB (φ.symm b) := by
      apply φ.injective; rw [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [this]; exact EqvGen.rel _ _ rfl
  · rw [Equiv.symm_apply_apply]; exact EqvGen.refl _
  · rw [Equiv.apply_symm_apply]; exact EqvGen.refl _

end Gluing

namespace Gluing.IsEar

variable {D : Type*} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} {T : Finset D} (hE : IsEar H s T)
include hE

lemma bdry_not_mem {x : D} (hx : H.α x = x) (h1 : x ≠ s) (h2 : x ≠ H.σ (H.σ s)) : x ∉ T := by
  intro h
  rcases (hE.hT x).mp h with h' | h' | h'
  · exact h1 h'
  · exact hE.hu (by rw [← h']; exact hx)
  · exact h2 h'

/-- From boundary segments of the ear removal to those of `H`. -/
noncomputable def fB (b : (earRemove hE).Bdry) : H.Bdry :=
  if h : b.1.1 = H.α (H.σ s) then ⟨s, hE.hs⟩ else ⟨b.1.1, hE.bdry_of_remove b.2 h⟩

/-- From boundary segments of `H` to those of the ear removal. -/
noncomputable def gB (b : H.Bdry) : (earRemove hE).Bdry :=
  if h : b.1 = s ∨ b.1 = H.σ (H.σ s) then ⟨⟨_, hE.au_not_mem⟩, hE.au_bdry⟩
  else ⟨⟨b.1, hE.bdry_not_mem b.2 (fun e => h (Or.inl e)) (fun e => h (Or.inr e))⟩,
    hE.earRemove_α_bdry _ b.2⟩

lemma bsucc_s_ne : H.bsucc s ≠ s := fun h =>
  H.σσ_ne s (H.bsucc_injective hE.ha hE.hs (hE.bsucc_σσ.trans h.symm))

lemma fB_au {b : (earRemove hE).Bdry} (h : b.1.1 = H.α (H.σ s)) : (hE.fB b).1 = s := by
  unfold fB; rw [dif_pos h]

lemma fB_other {b : (earRemove hE).Bdry} (h : b.1.1 ≠ H.α (H.σ s)) : (hE.fB b).1 = b.1.1 := by
  unfold fB; rw [dif_neg h]

lemma gB_sa {b : H.Bdry} (h : b.1 = s ∨ b.1 = H.σ (H.σ s)) : (hE.gB b).1.1 = H.α (H.σ s) := by
  unfold gB; rw [dif_pos h]

lemma gB_other {b : H.Bdry} (h : ¬ (b.1 = s ∨ b.1 = H.σ (H.σ s))) : (hE.gB b).1.1 = b.1 := by
  unfold gB; rw [dif_neg h]

lemma bdry_ne_au {x : D} (hx : H.α x = x) : x ≠ H.α (H.σ s) := hE.ne_au_of_bdry hx

lemma gB_fB (b : (earRemove hE).Bdry) : hE.gB (hE.fB b) = b := by
  apply Subtype.ext; apply Subtype.ext
  by_cases h1 : b.1.1 = H.α (H.σ s)
  · rw [hE.gB_sa (Or.inl (hE.fB_au h1)), h1]
  · have hx := hE.bdry_of_remove b.2 h1
    have hns : ¬ ((hE.fB b).1 = s ∨ (hE.fB b).1 = H.σ (H.σ s)) := by
      rw [hE.fB_other h1]
      rintro (h | h)
      · exact b.1.2 (by rw [h]; exact hE.s_mem)
      · exact b.1.2 (by rw [h]; exact hE.a_mem)
    rw [hE.gB_other hns, hE.fB_other h1]

lemma fB_gB {b : H.Bdry} (hb : b.1 ≠ H.σ (H.σ s)) : hE.fB (hE.gB b) = b := by
  apply Subtype.ext
  by_cases h1 : b.1 = s
  · rw [hE.fB_au (hE.gB_sa (Or.inl h1)), h1]
  · have hns : ¬ (b.1 = s ∨ b.1 = H.σ (H.σ s)) := fun h => h.elim h1 hb
    rw [hE.fB_other (by rw [hE.gB_other hns]; exact hE.bdry_ne_au b.2), hE.gB_other hns]

/-- The ear removal has one boundary segment less. -/
lemma bdryCount_remove : (earRemove hE).bdryCount + 1 = H.bdryCount := by
  classical
  unfold bdryCount
  let a0 : H.Bdry := ⟨_, hE.ha⟩
  have hfa : ∀ b, hE.fB b ≠ a0 := by
    intro b h
    by_cases h1 : b.1.1 = H.α (H.σ s)
    · have := congrArg Subtype.val h
      rw [hE.fB_au h1] at this
      exact H.σσ_ne s this.symm
    · have := congrArg Subtype.val h
      rw [hE.fB_other h1] at this
      exact b.1.2 (by rw [this]; exact hE.a_mem)
  let e : (earRemove hE).Bdry ≃ {x : H.Bdry // x ≠ a0} :=
    { toFun := fun b => ⟨hE.fB b, hfa b⟩
      invFun := fun x => hE.gB x.1
      left_inv := fun b => hE.gB_fB b
      right_inv := fun x => Subtype.ext (hE.fB_gB (fun h => x.2 (Subtype.ext h))) }
  rw [Fintype.card_congr e, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe a0)

/-- The ear removal has the same number of boundary components. -/
lemma bcomp_remove : (earRemove hE).bcomp = H.bcomp := by
  have stepH : ∀ x : H.Bdry, EqvGen (fun a c => c = H.bsuccB a) x (H.bsuccB x) :=
    fun x => EqvGen.rel _ _ rfl
  have stepK : ∀ x : (earRemove hE).Bdry,
      EqvGen (fun a c => c = (earRemove hE).bsuccB a) x ((earRemove hE).bsuccB x) :=
    fun x => EqvGen.rel _ _ rfl
  have hsa : H.bsuccB ⟨_, hE.ha⟩ = ⟨s, hE.hs⟩ := Subtype.ext hE.bsucc_σσ
  refine (bcomp_eq_of_maps hE.fB hE.gB (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_))
  · have hv := hE.bsucc_remove_val b.1 b.2
    have hval : ((earRemove hE).bsuccB b).1.1 = ((earRemove hE).bsucc b.1).1 := rfl
    by_cases h1 : b.1.1 = H.α (H.σ s)
    · have e1 : hE.fB b = ⟨s, hE.hs⟩ := Subtype.ext (hE.fB_au h1)
      rw [if_pos h1] at hv
      rw [e1]
      by_cases h2 : H.bsucc s = H.σ (H.σ s)
      · rw [if_pos h2] at hv
        have : hE.fB ((earRemove hE).bsuccB b) = ⟨s, hE.hs⟩ := Subtype.ext (hE.fB_au (hval.trans hv))
        rw [this]; exact EqvGen.refl _
      · rw [if_neg h2] at hv
        have : hE.fB ((earRemove hE).bsuccB b) = H.bsuccB ⟨s, hE.hs⟩ := by
          apply Subtype.ext
          rw [hE.fB_other (by rw [hval, hv]; exact hE.bdry_ne_au (H.bsucc_spec hE.hs).1), hval, hv]
          rfl
        rw [this]; exact stepH _
    · have hx := hE.bdry_of_remove b.2 h1
      have e1 : hE.fB b = ⟨b.1.1, hx⟩ := Subtype.ext (hE.fB_other h1)
      rw [if_neg h1] at hv
      rw [e1]
      by_cases h2 : H.bsucc b.1.1 = H.σ (H.σ s)
      · rw [if_pos h2] at hv
        have : hE.fB ((earRemove hE).bsuccB b) = ⟨s, hE.hs⟩ := Subtype.ext (hE.fB_au (hval.trans hv))
        rw [this]
        have h3 : H.bsuccB ⟨b.1.1, hx⟩ = ⟨_, hE.ha⟩ := Subtype.ext h2
        refine EqvGen.trans _ _ _ (stepH _) ?_
        rw [h3]
        refine EqvGen.trans _ _ _ (stepH _) ?_
        rw [hsa]; exact EqvGen.refl _
      · rw [if_neg h2] at hv
        have : hE.fB ((earRemove hE).bsuccB b) = H.bsuccB ⟨b.1.1, hx⟩ := by
          apply Subtype.ext
          rw [hE.fB_other (by rw [hval, hv]; exact hE.bdry_ne_au (H.bsucc_spec hx).1), hval, hv]
          rfl
        rw [this]; exact stepH _
  · by_cases hbs : b.1 = s
    · have e1 : hE.gB b = hE.gB ⟨s, hE.hs⟩ := by rw [show b = ⟨s, hE.hs⟩ from Subtype.ext hbs]
      by_cases h2 : H.bsucc s = H.σ (H.σ s)
      · have : hE.gB (H.bsuccB b) = hE.gB b := by
          apply Subtype.ext; apply Subtype.ext
          rw [hE.gB_sa (Or.inr (by show H.bsucc b.1 = _; rw [hbs]; exact h2)), hE.gB_sa (Or.inl hbs)]
        rw [this]; exact EqvGen.refl _
      · -- one step of the removal from `α u`
        have hT' : ¬ ((H.bsuccB b).1 = s ∨ (H.bsuccB b).1 = H.σ (H.σ s)) := by
          show ¬ (H.bsucc b.1 = s ∨ H.bsucc b.1 = H.σ (H.σ s))
          rw [hbs]; exact fun h => h.elim hE.bsucc_s_ne h2
        have hg1 : hE.gB b = ⟨⟨_, hE.au_not_mem⟩, hE.au_bdry⟩ := by
          apply Subtype.ext; apply Subtype.ext; exact hE.gB_sa (Or.inl hbs)
        have hstep : (earRemove hE).bsuccB (hE.gB b) = hE.gB (H.bsuccB b) := by
          apply Subtype.ext; apply Subtype.ext
          rw [hE.gB_other hT', hg1]
          show ((earRemove hE).bsucc ⟨_, hE.au_not_mem⟩).1 = H.bsucc b.1
          rw [hE.bsucc_remove_val _ hE.au_bdry, if_pos rfl, if_neg h2, hbs]
        rw [← hstep]; exact stepK _
    by_cases hba : b.1 = H.σ (H.σ s)
    · have : hE.gB (H.bsuccB b) = hE.gB b := by
        apply Subtype.ext; apply Subtype.ext
        rw [hE.gB_sa (Or.inl (by show H.bsucc b.1 = _; rw [hba]; exact hE.bsucc_σσ)),
          hE.gB_sa (Or.inr hba)]
      rw [this]; exact EqvGen.refl _
    · have hns : ¬ (b.1 = s ∨ b.1 = H.σ (H.σ s)) := fun h => h.elim hbs hba
      have hbsn : H.bsucc b.1 ≠ s := hE.bsucc_ne_s_of_not b.2 (hE.bdry_not_mem b.2 hbs hba)
      have hstep : (earRemove hE).bsuccB (hE.gB b) = hE.gB (H.bsuccB b) := by
        apply Subtype.ext; apply Subtype.ext
        show ((earRemove hE).bsucc (hE.gB b).1).1 = (hE.gB (H.bsuccB b)).1.1
        rw [hE.bsucc_remove_val _ (hE.gB b).2, hE.gB_other hns, if_neg (hE.bdry_ne_au b.2)]
        by_cases h2 : H.bsucc b.1 = H.σ (H.σ s)
        · rw [if_pos h2, hE.gB_sa (Or.inr h2)]
        · rw [if_neg h2, hE.gB_other (fun h => h.elim hbsn h2)]
          rfl
      rw [← hstep]; exact stepK _
  · rw [hE.gB_fB]; exact EqvGen.refl _
  · by_cases hba : b.1 = H.σ (H.σ s)
    · have hb : b = ⟨_, hE.ha⟩ := Subtype.ext hba
      have : hE.fB (hE.gB b) = ⟨s, hE.hs⟩ := Subtype.ext (hE.fB_au (hE.gB_sa (Or.inr hba)))
      rw [this, hb]
      exact EqvGen.symm _ _ (by rw [← hsa]; exact stepH _)
    · rw [hE.fB_gB hba]; exact EqvGen.refl _

lemma card_T : T.card = 3 := by
  have : T = earT H s := by ext d; rw [hE.hT d, mem_earT]
  rw [this, card_earT]

lemma genus12_remove : (earRemove hE).genus12 = H.genus12 := by
  unfold genus12 euler2
  have h1 := hE.numV_remove
  have h2 := hE.bdryCount_remove
  have h3 : Fintype.card {d : D // d ∉ T} = Fintype.card D - 3 := by rw [card_compl_finset, hE.card_T]
  have h4 : 3 ≤ Fintype.card D := by
    have := Finset.card_le_univ T; rw [hE.card_T] at this; exact this
  rw [hE.bcomp_remove, h3]
  push_cast [h4]
  omega

end Gluing.IsEar

namespace Gluing.PData

variable {D : Type*} [Fintype D] [DecidableEq D] {H : Gluing D} {q : D} (hP : PData H q)
include hP

lemma bcomp_removeP : (removeP hP).bcomp = H.bcomp := bcomp_eq_of_equiv hP.bdryE hP.bdryE_bsucc

lemma bdryCount_removeP : (removeP hP).bdryCount = H.bdryCount := Fintype.card_congr hP.bdryE

lemma genus12_removeP : (removeP hP).genus12 = H.genus12 := by
  unfold genus12 euler2
  have h1 := hP.numV_remove
  have h3 := hP.card_remove
  have h4 : 6 ≤ Fintype.card D := by
    have := Finset.card_le_univ (H.pSet q)
    unfold pSet at this
    rw [Finset.card_image_of_injective _ hP.pSix_injective] at this
    simpa using this
  rw [hP.bcomp_removeP, hP.bdryCount_removeP, h3]
  push_cast [h4]
  omega

end Gluing.PData

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A gluing and its flips have the same surface type. -/
def SameType.selfFlipSeq (G : Gluing D) (es : List D) : SameType G (G.flipSeq es) where
  card_eq := rfl
  numV_eq := (numV_flipSeq G es).symm
  bdry := Equiv.refl _
  bsucc_comm := fun b => (bsuccB_flipSeq G es b).symm

/-- The class of connected gluings of genus `0` with at most two boundary components. -/
def Genus0B (G : Gluing D) : Prop := G.genus12 = 0 ∧ G.bcomp ≤ 2

lemma Genus0B.flipSeq {G : Gluing D} (h : G.Genus0B) (es : List D) : (G.flipSeq es).Genus0B := by
  have T := SameType.selfFlipSeq G es
  exact ⟨T.genus12_eq ▸ h.1, T.bcomp_eq ▸ h.2⟩

lemma Genus0B.ear {H : Gluing D} {s : D} {T : Finset D} (hE : IsEar H s T) (h : H.Genus0B) :
    (earRemove hE).Genus0B :=
  ⟨hE.genus12_remove.trans h.1, hE.bcomp_remove ▸ h.2⟩

lemma Genus0B.remove {H : Gluing D} {q : D} (hP : PData H q) (h : H.Genus0B) : (removeP hP).Genus0B :=
  ⟨hP.genus12_removeP.trans h.1, hP.bcomp_removeP ▸ h.2⟩

end Gluing

end QuiverMutation.Surfaces
