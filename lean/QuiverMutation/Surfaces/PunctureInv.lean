import QuiverMutation.Surfaces.PunctureLI

/-!
# Invariants of the puncture insertion (SURF, milestone M5, engine E1)

Inserting a once-punctured digon adds one marked point (a puncture) and keeps the boundary and its successor map;
connectedness is preserved in both directions.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (K : Gluing D) (w : D) (hw : K.α w ≠ w)

lemma insP_rotStep_inl {d : D} (h1 : d ≠ w) (h2 : d ≠ K.α w) (hd : K.α d ≠ d) :
    (K.insP w hw).RotStep (Sum.inl d) (Sum.inl (K.σ (K.α d))) := by
  refine ⟨?_, ?_⟩
  · rw [insP_α_inl_of K w hw h1 h2]; exact fun h => hd (Sum.inl_injective h)
  · rw [insP_α_inl_of K w hw h1 h2]; rfl

lemma insP_rs (x y : D ⊕ Fin 6) (hx : (K.insP w hw).α x ≠ x) (hy : y = (K.insP w hw).σ ((K.insP w hw).α x)) :
    EqvGen (K.insP w hw).RotStep x y := EqvGen.rel _ _ ⟨hx, hy⟩

/-- Marked points of the insertion restricted to old darts are those of `K`. -/
lemma insP_vtx_inl_iff (d d' : D) :
    (⟦Sum.inl d⟧ : (K.insP w hw).Vtx) = ⟦Sum.inl d'⟧ ↔ (⟦d⟧ : K.Vtx) = ⟦d'⟧ := by
  rw [Quotient.eq, Quotient.eq]
  have hww : K.α w ≠ w := hw
  constructor
  · -- retraction
    let r : D ⊕ Fin 6 → D := Sum.elim id (fun i => if i = 3 then K.α w else w)
    have key : ∀ x y, (K.insP w hw).RotStep x y → EqvGen K.RotStep (r x) (r y) := by
      rintro x y ⟨hx, rfl⟩
      rcases x with d | i
      · by_cases h1 : d = w
        · subst h1
          rw [insP_α_inl]; unfold oα; rw [if_pos rfl]
          exact EqvGen.refl _
        by_cases h2 : d = K.α w
        · subst h2
          rw [insP_α_inl]; unfold oα; rw [if_neg (fun h => hww h), if_pos rfl]
          exact EqvGen.refl _
        · rw [insP_α_inl_of K w hw h1 h2] at hx ⊢
          exact EqvGen.rel _ _ ⟨fun h => hx (congrArg Sum.inl h), rfl⟩
      · fin_cases i
        · exact EqvGen.refl _
        · exact EqvGen.refl _
        · exact EqvGen.refl _
        · show EqvGen K.RotStep (K.α w) (K.σ w)
          refine EqvGen.rel _ _ ⟨by rw [K.α2]; exact fun h => hww h.symm, by rw [K.α2]⟩
        · exact EqvGen.refl _
        · show EqvGen K.RotStep w (K.σ (K.α w))
          exact EqvGen.rel _ _ ⟨hww, rfl⟩
    intro h
    change EqvGen _ (Sum.inl d) (Sum.inl d') at h
    have : ∀ a b, EqvGen (K.insP w hw).RotStep a b → EqvGen K.RotStep (r a) (r b) := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact key x y hxy
      | refl x => exact EqvGen.refl _
      | symm x y _ ih => exact EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    exact this _ _ h
  · intro h
    change EqvGen _ d d' at h
    have key : ∀ a b, K.RotStep a b → EqvGen (K.insP w hw).RotStep (Sum.inl a) (Sum.inl b) := by
      rintro a b ⟨ha, rfl⟩
      by_cases h1 : a = w
      · rw [h1]
        -- inl w → 4 → 1 → 0 → 5 → inl (σ (α w))
        refine EqvGen.trans _ (Sum.inr 4) _ (K.insP_rs w hw _ _ (by simp [insP_α_inl, oα]) (by
          simp [insP_α_inl, oα]; rfl)) ?_
        refine EqvGen.trans _ (Sum.inr 1) _ (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα])
          (by simp [insP_α_inr, pα]; rfl)) ?_
        refine EqvGen.trans _ (Sum.inr 0) _ (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα])
          (by simp [insP_α_inr, pα]; rfl)) ?_
        refine EqvGen.trans _ (Sum.inr 5) _ (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα])
          (by simp [insP_α_inr, pα]; rfl)) ?_
        exact K.insP_rs w hw _ _ (by simp [insP_α_inr, pα]) (by simp [insP_α_inr, pα])
      by_cases h2 : a = K.α w
      · rw [h2, K.α2]
        refine EqvGen.trans _ (Sum.inr 3) _ (K.insP_rs w hw _ _ (by simp [insP_α_inl, oα, hww])
          (by simp [insP_α_inl, oα, hww]; rfl)) ?_
        exact K.insP_rs w hw _ _ (by simp [insP_α_inr, pα]) (by simp [insP_α_inr, pα])
      · exact EqvGen.rel _ _ (K.insP_rotStep_inl w hw h1 h2 ha)
    have : ∀ a b, EqvGen K.RotStep a b → EqvGen (K.insP w hw).RotStep (Sum.inl a) (Sum.inl b) := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact key x y hxy
      | refl x => exact EqvGen.refl _
      | symm x y _ ih => exact EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    exact this _ _ h

lemma insP_vtx_inr2 {x : D ⊕ Fin 6} (hx : (⟦x⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 2⟧) : x = Sum.inr 2 := by
  have key : ∀ a b, EqvGen (K.insP w hw).RotStep a b → (a = Sum.inr 2 ↔ b = Sum.inr 2) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      obtain ⟨hx, rfl⟩ := hxy
      constructor
      · rintro rfl; rfl
      · intro h
        rcases x with d | i
        · rw [insP_α_inl] at h; unfold oα at h; split_ifs at h <;> simp [pσ] at h
        · fin_cases i <;> simp [insP_α_inr, pα, pσ] at h ⊢
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (Quotient.exact hx)).mpr rfl

lemma insP_vtx_inr (i : Fin 6) (hi : i ≠ 2) :
    (⟦Sum.inr i⟧ : (K.insP w hw).Vtx) = ⟦Sum.inl w⟧ ∨ (⟦Sum.inr i⟧ : (K.insP w hw).Vtx) = ⟦Sum.inl (K.α w)⟧ := by
  have hww : K.α w ≠ w := hw
  have s4 : (⟦Sum.inl w⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 4⟧ :=
    Quotient.sound (K.insP_rs w hw _ _ (by simp [insP_α_inl, oα]) (by simp [insP_α_inl, oα]; rfl))
  have s1 : (⟦Sum.inr 4⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 1⟧ :=
    Quotient.sound (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα]) (by simp [insP_α_inr, pα]; rfl))
  have s0 : (⟦Sum.inr 1⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 0⟧ :=
    Quotient.sound (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα]) (by simp [insP_α_inr, pα]; rfl))
  have s5 : (⟦Sum.inr 0⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 5⟧ :=
    Quotient.sound (K.insP_rs w hw _ _ (by simp [insP_α_inr, pα]) (by simp [insP_α_inr, pα]; rfl))
  have s3 : (⟦Sum.inl (K.α w)⟧ : (K.insP w hw).Vtx) = ⟦Sum.inr 3⟧ :=
    Quotient.sound (K.insP_rs w hw _ _ (by simp [insP_α_inl, oα, hww]) (by simp [insP_α_inl, oα, hww]; rfl))
  fin_cases i
  · left; rw [s4, s1, s0]; rfl
  · left; rw [s4, s1]; rfl
  · exact absurd rfl hi
  · right; rw [s3]; rfl
  · left; rw [s4]; rfl
  · left; rw [s4, s1, s0, s5]; rfl

/-- The insertion adds one marked point. -/
lemma numV_insP : (K.insP w hw).numV = K.numV + 1 := by
  classical
  let f : K.Vtx → (K.insP w hw).Vtx :=
    Quotient.lift (fun d => (⟦Sum.inl d⟧ : (K.insP w hw).Vtx))
      (fun a b hab => (K.insP_vtx_inl_iff w hw a b).mpr (Quotient.sound hab))
  have hinj : Function.Injective f := by
    intro p q hpq
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact (K.insP_vtx_inl_iff w hw _ _).mp hpq
  have hne : ∀ p, f p ≠ ⟦Sum.inr 2⟧ := by
    intro p
    induction p using Quotient.inductionOn with
    | h d => intro h; exact absurd (K.insP_vtx_inr2 w hw h) (by simp)
  have hsurj : ∀ v : (K.insP w hw).Vtx, v ≠ ⟦Sum.inr 2⟧ → ∃ p, f p = v := by
    intro v hv
    induction v using Quotient.inductionOn with
    | h x =>
      rcases x with d | i
      · exact ⟨⟦d⟧, rfl⟩
      · have hi : i ≠ 2 := fun h => hv (by rw [h])
        rcases K.insP_vtx_inr w hw i hi with h | h
        · exact ⟨⟦w⟧, h.symm⟩
        · exact ⟨⟦K.α w⟧, h.symm⟩
  let g : K.Vtx → {v : (K.insP w hw).Vtx // v ≠ ⟦Sum.inr 2⟧} := fun p => ⟨f p, hne p⟩
  have hg : Function.Bijective g := by
    refine ⟨fun p q h => hinj (congrArg Subtype.val h), fun v => ?_⟩
    obtain ⟨p, hp⟩ := hsurj v.1 v.2
    exact ⟨p, Subtype.ext hp⟩
  unfold numV
  rw [Fintype.card_of_bijective hg, ← Fintype.card_option]
  exact (Fintype.card_congr (Equiv.optionSubtypeNe _)).symm

/-- The insertion keeps the boundary successor. -/
lemma bsucc_insP {b : D} (hb : K.α b = b) :
    (K.insP w hw).bsucc (Sum.inl b) = Sum.inl (K.bsucc b) := by
  have hb' : (K.insP w hw).α (Sum.inl b) = Sum.inl b := (insP_bdry_iff K w hw _).mpr ⟨b, rfl, hb⟩
  have h1 := K.bsucc_spec hb
  rw [(K.insP w hw).bsucc_eq_iff hb' ((insP_bdry_iff K w hw _).mpr ⟨_, rfl, h1.1⟩)]
  show (⟦Sum.inl (K.bsucc b)⟧ : (K.insP w hw).Vtx) = ⟦Sum.inl (K.σ b)⟧
  rw [K.insP_vtx_inl_iff]; exact h1.2

/-- The insertion of a connected gluing is connected. -/
lemma connected_insP (hK : K.Connected) : (K.insP w hw).Connected := by
  have hww : K.α w ≠ w := hw
  have st : ∀ x y, (K.insP w hw).CStep x y → ReflTransGen (K.insP w hw).CStep x y :=
    fun x y h => ReflTransGen.single h
  have hσ : ∀ x, ReflTransGen (K.insP w hw).CStep x ((K.insP w hw).σ x) := fun x => st _ _ (Or.inl rfl)
  have hα : ∀ x, ReflTransGen (K.insP w hw).CStep x ((K.insP w hw).α x) := fun x => st _ _ (Or.inr rfl)
  -- every new dart is reachable from `inl w`, and back
  have reach : ∀ i : Fin 6, ReflTransGen (K.insP w hw).CStep (Sum.inl w) (Sum.inr i) ∧
      ReflTransGen (K.insP w hw).CStep (Sum.inr i) (Sum.inl w) := by
    have a3 : ReflTransGen (K.insP w hw).CStep (Sum.inl w) (Sum.inr 3) := by
      have := hα (Sum.inl w); simpa [insP_α_inl, oα] using this
    have b3 : ReflTransGen (K.insP w hw).CStep (Sum.inr 3) (Sum.inl w) := by
      have := hα (Sum.inr 3); simpa [insP_α_inr, pα] using this
    have c34 := hσ (Sum.inr 3); have c45 := hσ (Sum.inr 4); have c53 := hσ (Sum.inr 5)
    have c40 := hα (Sum.inr 4); have c04 := hα (Sum.inr 0)
    have c01 := hσ (Sum.inr 0); have c12 := hσ (Sum.inr 1); have c20 := hσ (Sum.inr 2)
    simp only [insP_σ_inr, insP_α_inr, pα, pσ] at c34 c45 c53 c40 c04 c01 c12 c20
    simp only [Matrix.cons_val] at c34 c45 c53 c40 c04 c01 c12 c20
    have t3 : ReflTransGen (K.insP w hw).CStep (Sum.inr 3) (Sum.inr 3) := ReflTransGen.refl
    have to3 : ∀ i : Fin 6, ReflTransGen (K.insP w hw).CStep (Sum.inr i) (Sum.inr 3) := by
      intro i; fin_cases i
      · exact c04.trans (c45.trans c53)
      · exact c12.trans (c20.trans (c04.trans (c45.trans c53)))
      · exact c20.trans (c04.trans (c45.trans c53))
      · exact t3
      · exact c45.trans c53
      · exact c53
    have from3 : ∀ i : Fin 6, ReflTransGen (K.insP w hw).CStep (Sum.inr 3) (Sum.inr i) := by
      intro i; fin_cases i
      · exact c34.trans c40
      · exact c34.trans (c40.trans c01)
      · exact c34.trans (c40.trans (c01.trans c12))
      · exact t3
      · exact c34
      · exact c34.trans c45
    exact fun i => ⟨a3.trans (from3 i), (to3 i).trans b3⟩
  have liftK : ∀ a b, ReflTransGen K.CStep a b →
      ReflTransGen (K.insP w hw).CStep (Sum.inl a) (Sum.inl b) := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.trans ?_
      rename_i b' c _
      rcases hbc with rfl | rfl
      · exact hσ (Sum.inl b')
      · by_cases h1 : b' = w
        · rw [h1]
          have h5 : ReflTransGen (K.insP w hw).CStep (Sum.inr 5) (Sum.inl (K.α w)) := by
            have := hα (Sum.inr 5); simpa [insP_α_inr, pα] using this
          exact (reach 5).1.trans h5
        by_cases h2 : b' = K.α w
        · rw [h2, K.α2]
          have h5 : ReflTransGen (K.insP w hw).CStep (Sum.inl (K.α w)) (Sum.inr 5) := by
            have := hα (Sum.inl (K.α w)); simpa [insP_α_inl, oα, hww] using this
          exact h5.trans (reach 5).2
        · have := hα (Sum.inl b')
          rwa [insP_α_inl_of K w hw h1 h2] at this
  intro x y
  have hx : ReflTransGen (K.insP w hw).CStep x (Sum.inl w) := by
    rcases x with d | i
    · exact liftK _ _ (hK d w)
    · exact (reach i).2
  have hy : ReflTransGen (K.insP w hw).CStep (Sum.inl w) y := by
    rcases y with d | i
    · exact liftK _ _ (hK w d)
    · exact (reach i).1
  exact hx.trans hy

/-- Conversely, if the insertion is connected, so is `K`. -/
lemma connected_of_insP (h : (K.insP w hw).Connected) : K.Connected := by
  let r : D ⊕ Fin 6 → D := Sum.elim id (fun _ => w)
  have key : ∀ x y, (K.insP w hw).CStep x y → ReflTransGen K.CStep (r x) (r y) := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · rcases x with d | i
      · exact ReflTransGen.single (Or.inl rfl)
      · exact ReflTransGen.refl
    · rcases x with d | i
      · rw [insP_α_inl]; unfold oα
        split_ifs with h1 h2
        · show ReflTransGen K.CStep d w
          rw [h1]
        · show ReflTransGen K.CStep d w
          rw [h2]; exact ReflTransGen.single (Or.inr (K.α2 w).symm)
        · exact ReflTransGen.single (Or.inr rfl)
      · fin_cases i
        · exact ReflTransGen.refl
        · exact ReflTransGen.refl
        · exact ReflTransGen.refl
        · exact ReflTransGen.refl
        · exact ReflTransGen.refl
        · exact ReflTransGen.single (Or.inr rfl)
  intro a b
  have := h (Sum.inl a) (Sum.inl b)
  have hgen : ∀ x y, ReflTransGen (K.insP w hw).CStep x y → ReflTransGen K.CStep (r x) (r y) := by
    intro x y hxy
    induction hxy with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (key _ _ hbc)
  exact hgen _ _ this

end Gluing

end QuiverMutation.Surfaces
