import QuiverMutation.Surfaces2.HoleLI

/-!
# The hole step (SURF2, engine E3')

A one-segment boundary component of a triangulated surface without punctures is closed up (`removeH`), the
closed surfaces (each with exactly one puncture) are compared by the induction hypothesis, and the comparison is
lifted back through the openings (`insC_lift`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A one-segment boundary component in a connected gluing with more than three darts can be closed. -/
lemma hdata_of (G : Gluing D) (hG : G.Connected) {s : D} (hs : G.α s = s) (hss : G.bsucc s = s)
    (hcard : 4 ≤ Fintype.card D) : HData G s := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro h
    have hb : G.bsucc s = G.σ s := (G.bsucc_eq_iff hs h).mpr rfl
    exact G.σne s (hb.symm.trans hss)
  · intro h
    have hb : G.bsucc (G.σ (G.σ s)) = s := (G.bsucc_eq_iff h hs).mpr (by rw [G.σ3])
    exact G.σσ_ne s (G.bsucc_injective h hs (hb.trans hss.symm))
  · intro h
    have h' : G.α (G.σ (G.σ s)) = G.σ s := by rw [← h, G.α2]
    have := G.card_le_of_closed hG {s, G.σ s, G.σ (G.σ s)} s (by simp) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [hs]
      · simp [h]
      · simp [h', G.σ3])
    have h3 : ({s, G.σ s, G.σ (G.σ s)} : Finset D).card ≤ 3 := Finset.card_le_three
    omega

end Gluing

namespace Gluing.HData

variable {D : Type*} [Fintype D] [DecidableEq D] {G : Gluing D} {s : D} (hH : HData G s)
include hH

lemma rem_vtx (hss : (⟦s⟧ : G.Vtx) = ⟦G.σ s⟧) {a b : {d : D // d ∉ G.hSet s}}
    (h : EqvGen (removeH hH).RotStep a b) : (⟦a.1⟧ : G.Vtx) = ⟦b.1⟧ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, rfl⟩ := hxy
    show (⟦x.1⟧ : G.Vtx) = ⟦G.σ ((removeH hH).α x).1⟧
    by_cases h1 : x.1 = G.α (G.σ s)
    · have e : ((removeH hH).α x).1 = G.α (G.σ (G.σ s)) := congrArg Subtype.val (hrα_a1 hH h1)
      rw [e, h1, ← G.vtx_step hH.h2]
      have := G.vtx_step (d := G.α (G.σ s)) (by rw [G.α2]; exact Ne.symm hH.h1)
      rw [G.α2] at this; exact this
    by_cases h2 : x.1 = G.α (G.σ (G.σ s))
    · have e : ((removeH hH).α x).1 = G.α (G.σ s) := congrArg Subtype.val (hrα_a2 hH h2)
      rw [e, h2, ← G.vtx_step hH.h1]
      have := G.vtx_step (d := G.α (G.σ (G.σ s))) (by rw [G.α2]; exact Ne.symm hH.h2)
      rw [G.α2, G.σ3] at this
      rw [this]; exact hss
    · rw [hH.removeH_α_of h1 h2]
      refine G.vtx_step (fun h => hx (Subtype.ext ?_))
      rw [hH.removeH_α_of h1 h2]; exact h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The end of the insertion dart of the removal is a puncture. -/
lemma endPunct (hss : (⟦s⟧ : G.Vtx) = ⟦G.σ s⟧) : (removeH hH).EndPunct hH.wH := by
  intro x hx hxb
  have h1 := hH.rem_vtx hss (Quotient.exact hx)
  rw [hH.removeH_α_wH] at h1
  have h2 : (⟦G.α (G.σ (G.σ s))⟧ : G.Vtx) = ⟦s⟧ := by
    have := G.vtx_step (d := G.α (G.σ (G.σ s))) (by rw [G.α2]; exact Ne.symm hH.h2)
    rw [G.α2, G.σ3] at this; exact this
  have hxb' : G.α x.1 = x.1 := (hH.removeH_bdry_iff x).mp hxb
  have := G.eq_of_bdry_of_vtx hxb' hH.hs (h1.trans h2)
  exact x.2 ((G.mem_hSet' s).mpr (Or.inl this))

lemma numV_remove (hss : (⟦s⟧ : G.Vtx) = ⟦G.σ s⟧) : (removeH hH).numV = G.numV := by
  rw [← numV_insC _ _ hH.wH_glued (hH.endPunct hss), hH.removeIso.numV_eq]

lemma bsucc_val (hss : (⟦s⟧ : G.Vtx) = ⟦G.σ s⟧) (b : (removeH hH).Bdry) :
    ((removeH hH).bsucc b.1).1 = G.bsucc b.1.1 := by
  have hb : ((removeH hH).insC hH.wH hH.wH_glued).α (Sum.inl b.1) = Sum.inl b.1 :=
    (insC_inl_bdry_iff _ _ _ _).mpr b.2
  have := hH.removeIso.bsucc hb
  rw [bsucc_insC _ _ _ (hH.endPunct hss) b.2] at this
  exact this

lemma connected_remove (hG : G.Connected) : (removeH hH).Connected :=
  connected_of_insC _ _ _ (hH.removeIso.symm.connected hG)

lemma gluedCount_remove : (removeH hH).gluedCount + 2 = G.gluedCount := by
  rw [← gluedCount_insC _ hH.wH hH.wH_glued, hH.removeIso.gluedCount_eq]

lemma card_remove : Fintype.card {d : D // d ∉ G.hSet s} = Fintype.card D - 3 := by
  rw [card_compl_finset, card_hSet]

lemma bdryCount_remove : (removeH hH).bdryCount + 1 = G.bdryCount := by
  unfold bdryCount
  rw [← Fintype.card_congr hH.removeIso.bdryEquiv, Fintype.card_congr (insCBdry _ _ hH.wH_glued),
    Fintype.card_option]

end Gluing.HData

namespace Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
  {G1 : Gluing D1} {G2 : Gluing D2} {s1 : D1} {s2 : D2} (hH1 : HData G1 s1) (hH2 : HData G2 s2)
  (φ : G1.Bdry ≃ G2.Bdry) (hφs : (φ ⟨s1, hH1.hs⟩).1 = s2)
include hH1 hH2 hφs

lemma remB_ne (b : (removeH hH1).Bdry) : (φ ⟨b.1.1, (hH1.removeH_bdry_iff b.1).mp b.2⟩).1 ≠ s2 := by
  intro h
  have : φ ⟨b.1.1, (hH1.removeH_bdry_iff b.1).mp b.2⟩ = φ ⟨s1, hH1.hs⟩ := Subtype.ext (h.trans hφs.symm)
  have := congrArg Subtype.val (φ.injective this)
  exact b.1.2 ((G1.mem_hSet' s1).mpr (Or.inl this))

lemma remB_ne' (b : (removeH hH2).Bdry) : (φ.symm ⟨b.1.1, (hH2.removeH_bdry_iff b.1).mp b.2⟩).1 ≠ s1 := by
  intro h
  have h' : φ.symm ⟨s2, hH2.hs⟩ = ⟨s1, hH1.hs⟩ := by
    apply φ.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hφs.symm
  have : φ.symm ⟨b.1.1, (hH2.removeH_bdry_iff b.1).mp b.2⟩ = φ.symm ⟨s2, hH2.hs⟩ :=
    Subtype.ext (h.trans (congrArg Subtype.val h').symm)
  have := congrArg Subtype.val (φ.symm.injective this)
  exact b.1.2 ((G2.mem_hSet' s2).mpr (Or.inl this))

/-- The boundary correspondence of the removals. -/
def remBdry : (removeH hH1).Bdry ≃ (removeH hH2).Bdry where
  toFun := fun b => ⟨⟨_, hH2.bdry_not_mem (φ _).2 (remB_ne hH1 hH2 φ hφs b)⟩, (hH2.removeH_bdry_iff _).mpr (φ _).2⟩
  invFun := fun b => ⟨⟨_, hH1.bdry_not_mem (φ.symm _).2 (remB_ne' hH1 hH2 φ hφs b)⟩,
    (hH1.removeH_bdry_iff _).mpr (φ.symm _).2⟩
  left_inv := fun b => Subtype.ext (Subtype.ext (by simp))
  right_inv := fun b => Subtype.ext (Subtype.ext (by simp))

lemma remBdry_val (b : (removeH hH1).Bdry) :
    ((remBdry hH1 hH2 φ hφs b).1).1 = (φ ⟨b.1.1, (hH1.removeH_bdry_iff b.1).mp b.2⟩).1 := rfl

lemma remBdry_bsucc (hss1 : (⟦s1⟧ : G1.Vtx) = ⟦G1.σ s1⟧) (hss2 : (⟦s2⟧ : G2.Vtx) = ⟦G2.σ s2⟧)
    (hφ : ∀ b, φ (G1.bsuccB b) = G2.bsuccB (φ b)) (b : (removeH hH1).Bdry) :
    remBdry hH1 hH2 φ hφs ((removeH hH1).bsuccB b) = (removeH hH2).bsuccB (remBdry hH1 hH2 φ hφs b) := by
  apply Subtype.ext; apply Subtype.ext
  show (φ ⟨((removeH hH1).bsucc b.1).1, _⟩).1 = ((removeH hH2).bsucc (remBdry hH1 hH2 φ hφs b).1).1
  rw [hH2.bsucc_val hss2, remBdry_val]
  have e : (⟨((removeH hH1).bsucc b.1).1, (hH1.removeH_bdry_iff _).mp ((removeH hH1).bsuccB b).2⟩ : G1.Bdry) =
      G1.bsuccB ⟨b.1.1, (hH1.removeH_bdry_iff b.1).mp b.2⟩ := Subtype.ext (hH1.bsucc_val hss1 b)
  rw [e, hφ]
  rfl

end Gluing

/-- The class of all gluings. -/
def allClass : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop := fun _ => True

/-- **The hole step**: closing a one-segment boundary component of a surface without punctures. -/
theorem e3_step {P : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop}
    (hPrem : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} (hH : HData H s),
      P H → P (removeH hH))
    {n : ℕ} (IH : ConnUpTo P n) {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2]
    [DecidableEq D2] {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected)
    (T : SameType G1 G2) (hPG : P G1) {s1 : D1} (hs1 : G1.α s1 = s1) (hss1 : G1.bsucc s1 = s1)
    (hnp : G1.numV = G1.bdryCount) (hcard : 4 ≤ Fintype.card D1)
    (hn : Fintype.card D1 + G1.gluedCount ≤ n + 5) : FlipIso G1 G2 T.bdry := by
  classical
  set s2 := (T.bdry ⟨s1, hs1⟩).1 with hs2def
  have hs2 : G2.α s2 = s2 := (T.bdry ⟨s1, hs1⟩).2
  have hss2 : G2.bsucc s2 = s2 := by
    have h1 := T.bsucc_comm ⟨s1, hs1⟩
    have h2 : G1.bsuccB ⟨s1, hs1⟩ = ⟨s1, hs1⟩ := Subtype.ext hss1
    rw [h2] at h1
    exact (congrArg Subtype.val h1).symm
  have hcard2 : 4 ≤ Fintype.card D2 := T.card_eq ▸ hcard
  have hH1 := G1.hdata_of hc1 hs1 hss1 hcard
  have hH2 := G2.hdata_of hc2 hs2 hss2 hcard2
  have hQ1 : (⟦s1⟧ : G1.Vtx) = ⟦G1.σ s1⟧ := by have := (G1.bsucc_spec hs1).2; rwa [hss1] at this
  have hQ2 : (⟦s2⟧ : G2.Vtx) = ⟦G2.σ s2⟧ := by have := (G2.bsucc_spec hs2).2; rwa [hss2] at this
  let ST : SameType (removeH hH1) (removeH hH2) :=
    { card_eq := by rw [hH1.card_remove, hH2.card_remove, T.card_eq]
      numV_eq := by rw [hH1.numV_remove hQ1, hH2.numV_remove hQ2, T.numV_eq]
      bdry := remBdry hH1 hH2 T.bdry rfl
      bsucc_comm := remBdry_bsucc hH1 hH2 T.bdry rfl hQ1 hQ2 T.bsucc_comm }
  have hg1 := hH1.gluedCount_remove
  have hk := IH _ _ (removeH hH1) (removeH hH2) (hH1.connected_remove hc1) (hH2.connected_remove hc2) ST
    (hPrem hH1 hPG) (by rw [hH1.card_remove]; omega)
  have hu2 : (removeH hH2).numV = (removeH hH2).bdryCount + 1 := by
    rw [hH2.numV_remove hQ2, ← T.numV_eq, hnp, T.bdryCount_eq, ← hH2.bdryCount_remove]
  have hL := insC_lift hu2 hk hH1.wH hH1.wH_glued (hH1.endPunct hQ1) hH2.wH hH2.wH_glued (hH2.endPunct hQ2)
  refine ((FlipIso.ofIso hH1.removeIso).symm.trans (hL.trans (FlipIso.ofIso hH2.removeIso))).congr
    (fun x => ?_)
  simp only [Equiv.trans_apply]
  set y := hH1.removeIso.bdryEquiv.symm x with hy
  have hyx : hH1.removeIso.toEquiv y.1 = x.1 := by
    have := congrArg Subtype.val (hH1.removeIso.bdryEquiv.apply_symm_apply x)
    exact this
  show (T.bdry x).1 = hH2.removeIso.toEquiv (liftBdry hH1.wH hH1.wH_glued hH2.wH hH2.wH_glued ST.bdry y).1
  rcases insCBdry_cases _ _ hH1.wH_glued y with ⟨h0, h0'⟩ | ⟨b, hb, hb'⟩
  · rw [h0] at hyx
    have hx : x = ⟨s1, hs1⟩ := Subtype.ext hyx.symm
    unfold liftBdry
    rw [Equiv.trans_apply, Equiv.trans_apply, h0', hx]
    rfl
  · rw [hb] at hyx
    have hx : x = ⟨b.1.1, (hH1.removeH_bdry_iff b.1).mp b.2⟩ := Subtype.ext hyx.symm
    unfold liftBdry
    rw [Equiv.trans_apply, Equiv.trans_apply, hb', hx]
    rfl

end QuiverMutation.Surfaces
