import QuiverMutation.Surfaces.PunctureStep

/-!
# The puncture step of the flip-connectivity induction (SURF, milestone M5, engine E1)

`e1_step`: if all boundary components have one marked point, there is a puncture and another marked point, and the
gluing has at least three triangles, `FlipIso G1 G2 φ` follows from `ConnUpTo` of the measure minus 12.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma bdryCount_lt_of_puncture (G : Gluing D) {p : D} (hp : ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → G.α d ≠ d) :
    G.bdryCount < G.numV := by
  classical
  let f : G.Bdry → G.Vtx := fun b => ⟦b.1⟧
  have hf : Function.Injective f := fun a b h => Subtype.ext (G.eq_of_bdry_of_vtx a.2 b.2 h)
  have hnot : (⟦p⟧ : G.Vtx) ∉ Set.range f := by
    rintro ⟨b, hb⟩; exact hp b.1 hb b.2
  exact Fintype.card_lt_of_injective_of_notMem f hf hnot

lemma exists_puncture_of_lt (G : Gluing D) (h : G.bdryCount < G.numV) :
    ∃ p : D, ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → G.α d ≠ d := by
  classical
  by_contra hcon
  push_neg at hcon
  let f : G.Bdry → G.Vtx := fun b => ⟦b.1⟧
  have hs : Function.Surjective f := by
    intro v
    induction v using Quotient.inductionOn with
    | h p =>
      obtain ⟨d, hd, hdd⟩ := hcon p
      exact ⟨⟨d, hdd⟩, hd⟩
  have := Fintype.card_le_of_surjective f hs
  unfold bdryCount numV at h
  omega

lemma gluedCount_insP (K : Gluing D) (w : D) (hw : K.α w ≠ w) :
    (K.insP w hw).gluedCount = K.gluedCount + 6 := by
  classical
  unfold gluedCount
  have hl : ∀ d, (K.insP w hw).α (Sum.inl d) ≠ Sum.inl d ↔ K.α d ≠ d := by
    intro d
    rw [not_iff_not, insP_bdry_iff]
    constructor
    · rintro ⟨b, hb, hbb⟩; cases hb; exact hbb
    · intro h; exact ⟨d, rfl, h⟩
  have hr : ∀ i, (K.insP w hw).α (Sum.inr i) ≠ Sum.inr i := by
    intro i h
    obtain ⟨b, hb, -⟩ := (insP_bdry_iff K w hw _).mp h
    cases hb
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  congr 1
  · exact Fintype.card_congr (Equiv.subtypeEquivRight hl)
  all_goals
    have : ∀ i : Fin 6, (K.insP w hw).α (Sum.inr i) ≠ Sum.inr i ↔ True := fun i => ⟨fun _ => trivial, fun _ => hr i⟩
    rw [Fintype.card_congr (Equiv.subtypeEquivRight this)]
    simp

lemma Iso.gluedCount_eq {D2 : Type*} [Fintype D2] [DecidableEq D2] {G1 : Gluing D} {G2 : Gluing D2}
    (ψ : Iso G1 G2) : G1.gluedCount = G2.gluedCount := by
  unfold gluedCount
  refine Fintype.card_congr (ψ.toEquiv.subtypeEquiv (fun d => ?_))
  rw [← ψ.map_α, ψ.toEquiv.injective.ne_iff]

lemma Iso.connected {D2 : Type*} [Fintype D2] [DecidableEq D2] {G1 : Gluing D} {G2 : Gluing D2}
    (ψ : Iso G1 G2) (h : G1.Connected) : G2.Connected := by
  intro x y
  have := h (ψ.toEquiv.symm x) (ψ.toEquiv.symm y)
  have key : ∀ a b, ReflTransGen G1.CStep a b → ReflTransGen G2.CStep (ψ.toEquiv a) (ψ.toEquiv b) := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.trans (ReflTransGen.single ?_)
      rcases hbc with rfl | rfl
      · exact Or.inl (ψ.map_σ _)
      · exact Or.inr (ψ.map_α _)
  simpa using key _ _ this

lemma PData.card_remove {G : Gluing D} {q : D} (hP : PData G q) :
    Fintype.card {d : D // d ∉ G.pSet q} = Fintype.card D - 6 := by
  rw [card_compl_finset]
  congr 1
  unfold pSet
  rw [Finset.card_image_of_injective _ hP.pSix_injective]
  simp

end Gluing

namespace Gluing.PData

variable {D : Type*} [Fintype D] [DecidableEq D] {G : Gluing D} {q : D} (hP : PData G q)
include hP

/-- Boundary segments of the removal and of `G`. -/
noncomputable def bdryE : (removeP hP).Bdry ≃ G.Bdry :=
  (bdryInsPEquiv (removeP hP) hP.wR hP.wR_glued).trans hP.removeIso.bdryEquiv

lemma bdryE_val (b : (removeP hP).Bdry) : (hP.bdryE b).1 = b.1.1 := rfl

lemma bdryE_symm_val (x : G.Bdry) : ((hP.bdryE.symm x).1).1 = x.1 := by
  have := congrArg Subtype.val (hP.bdryE.apply_symm_apply x)
  rw [bdryE_val] at this
  exact this

lemma bsucc_val (b : (removeP hP).Bdry) : ((removeP hP).bsucc b.1).1 = G.bsucc b.1.1 := by
  have hb : ((removeP hP).insP hP.wR hP.wR_glued).α (Sum.inl b.1) = Sum.inl b.1 :=
    (insP_bdry_iff _ _ _ _).mpr ⟨b.1, rfl, b.2⟩
  have := hP.removeIso.bsucc hb
  rw [bsucc_insP _ _ _ b.2] at this
  exact this

lemma bdryE_bsucc (b : (removeP hP).Bdry) : hP.bdryE ((removeP hP).bsuccB b) = G.bsuccB (hP.bdryE b) :=
  Subtype.ext (hP.bsucc_val b)

lemma connected_remove (hG : G.Connected) : (removeP hP).Connected :=
  connected_of_insP _ _ _ (hP.removeIso.symm.connected hG)

lemma comps_remove (hcomp : ∀ b, G.α b = b → G.bsucc b = b) :
    ∀ b, (removeP hP).α b = b → (removeP hP).bsucc b = b := by
  intro b hb
  have := hP.bsucc_val ⟨b, hb⟩
  have hbG : G.α b.1 = b.1 := (hP.bdryE ⟨b, hb⟩).2
  rw [hcomp _ hbG] at this
  exact Subtype.ext this

lemma numV_remove : (removeP hP).numV + 1 = G.numV := by
  rw [← numV_insP _ hP.wR hP.wR_glued, hP.removeIso.numV_eq]

lemma gluedCount_remove : (removeP hP).gluedCount + 6 = G.gluedCount := by
  rw [← gluedCount_insP _ hP.wR hP.wR_glued, hP.removeIso.gluedCount_eq]

end Gluing.PData

open Gluing

/-- **The puncture step.** -/
theorem e1_step {P : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop}
    (hPflip : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (es : List D), P G → P (G.flipSeq es))
    (hPrem : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {q : D} (hP : Gluing.PData H q),
      P H → P (removeP hP))
    {n : ℕ} (IH : ConnUpTo P n) {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2]
    [DecidableEq D2] {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected)
    (T : SameType G1 G2) (hPG : P G1) {p : D1} (hp : ∀ d, (⟦d⟧ : G1.Vtx) = ⟦p⟧ → G1.α d ≠ d) (hV : 2 ≤ G1.numV)
    (hcomp : ∀ b, G1.α b = b → G1.bsucc b = b) (hcard : 9 ≤ Fintype.card D1)
    (hn : Fintype.card D1 + G1.gluedCount ≤ n + 12) : FlipIso G1 G2 T.bdry := by
  classical
  have hcomp2 : ∀ b, G2.α b = b → G2.bsucc b = b := by
    intro b hb
    have h1 := T.bsucc_comm (T.bdry.symm ⟨b, hb⟩)
    have h2 : G1.bsuccB (T.bdry.symm ⟨b, hb⟩) = T.bdry.symm ⟨b, hb⟩ :=
      Subtype.ext (hcomp _ (T.bdry.symm ⟨b, hb⟩).2)
    rw [h2, Equiv.apply_symm_apply] at h1
    exact (congrArg Subtype.val h1).symm
  obtain ⟨p2, hp2⟩ := G2.exists_puncture_of_lt (by
    have := G1.bdryCount_lt_of_puncture hp; rw [T.bdryCount_eq, T.numV_eq] at this; exact this)
  have hV2 : 2 ≤ G2.numV := T.numV_eq ▸ hV
  have hcard2 : 9 ≤ Fintype.card D2 := T.card_eq ▸ hcard
  obtain ⟨es1, q1, hP1⟩ := G1.exists_PData hc1 hp hV hcomp hcard
  obtain ⟨es2, q2, hP2⟩ := G2.exists_PData hc2 hp2 hV2 hcomp2 hcard2
  refine FlipIso.of_flipSeq es1 es2 ?_
  have hcH1 := hc1.flipSeq es1
  have hcH2 := hc2.flipSeq es2
  have hcompH1 : ∀ b, (G1.flipSeq es1).α b = b → (G1.flipSeq es1).bsucc b = b := fun b hb => by
    rw [bsucc_flipSeq G1 es1 hb]; exact hcomp b hb
  have hcompH2 : ∀ b, (G2.flipSeq es2).α b = b → (G2.flipSeq es2).bsucc b = b := fun b hb => by
    rw [bsucc_flipSeq G2 es2 hb]; exact hcomp2 b hb
  have hTH : ∀ b, T.bdry ((G1.flipSeq es1).bsuccB b) = (G2.flipSeq es2).bsuccB (T.bdry b) :=
    (T.flipSeq es1 es2).bsucc_comm
  -- the boundary correspondence of the removals
  let φ'' : (removeP hP1).Bdry ≃ (removeP hP2).Bdry := hP1.bdryE.trans (T.bdry.trans hP2.bdryE.symm)
  have hφ''comm : ∀ b, φ'' ((removeP hP1).bsuccB b) = (removeP hP2).bsuccB (φ'' b) := by
    intro b
    show hP2.bdryE.symm (T.bdry (hP1.bdryE ((removeP hP1).bsuccB b))) = _
    rw [hP1.bdryE_bsucc, hTH]
    apply hP2.bdryE.injective
    rw [Equiv.apply_symm_apply, hP2.bdryE_bsucc]
    show _ = (G2.flipSeq es2).bsuccB (hP2.bdryE (hP2.bdryE.symm (T.bdry (hP1.bdryE b))))
    rw [Equiv.apply_symm_apply]
  let ST : SameType (removeP hP1) (removeP hP2) :=
    { card_eq := by rw [hP1.card_remove, hP2.card_remove, T.card_eq]
      numV_eq := by
        have e1 := hP1.numV_remove; have e2 := hP2.numV_remove
        rw [numV_flipSeq] at e1 e2
        have := T.numV_eq; omega
      bdry := φ''
      bsucc_comm := hφ''comm }
  have hg1 := hP1.gluedCount_remove
  have hg1' : (G1.flipSeq es1).gluedCount = G1.gluedCount := rfl
  have hk := IH _ _ (removeP hP1) (removeP hP2) (hP1.connected_remove hcH1) (hP2.connected_remove hcH2) ST
    (hPrem hP1 (hPflip G1 es1 hPG)) (by rw [hP1.card_remove]; omega)
  have hL := insP_lift (hP1.connected_remove hcH1) (hP2.connected_remove hcH2) (hP1.comps_remove hcompH1)
    (hP2.comps_remove hcompH2) hk hP1.wR hP1.wR_glued hP2.wR hP2.wR_glued
  refine ((FlipIso.ofIso hP1.removeIso).symm.trans (hL.trans (FlipIso.ofIso hP2.removeIso))).congr
    (fun x => ?_)
  -- evaluate the composite boundary map
  have hx1 : hP1.removeIso.bdryEquiv.symm x =
      bdryInsPEquiv (removeP hP1) hP1.wR hP1.wR_glued (hP1.bdryE.symm x) := by
    apply hP1.removeIso.bdryEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (hP1.bdryE.apply_symm_apply x).symm
  simp only [Equiv.trans_apply, hx1, Equiv.symm_apply_apply]
  show (T.bdry x).1 = hP2.removeIso.toEquiv (Sum.inl (φ'' (hP1.bdryE.symm x)).1)
  rw [PData.removeIso_inl]
  show (T.bdry x).1 = ((hP2.bdryE.symm (T.bdry (hP1.bdryE (hP1.bdryE.symm x)))).1).1
  rw [Equiv.apply_symm_apply, PData.bdryE_symm_val]

end QuiverMutation.Surfaces
