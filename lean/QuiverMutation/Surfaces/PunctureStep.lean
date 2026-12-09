import QuiverMutation.Surfaces.PunctureData

/-!
# Lifting flip-connectivity through the puncture insertion (SURF, milestone M5, engine E1)

* `FlipIso.congr`, `FlipIso.ofIso`: bookkeeping.
* `liftA`: a flip sequence of `K` lifts to `insP K a` (moving the inserted digon out of the way when needed).
* `insP_lift`: `FlipIso K1 K2 φ` implies `FlipIso (insP K1 w1) (insP K2 w2)` with the induced boundary map.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

lemma FlipIso.congr {G1 : Gluing D1} {G2 : Gluing D2} {φ φ' : G1.Bdry ≃ G2.Bdry} (h : FlipIso G1 G2 φ)
    (hφ : ∀ b, (φ' b).1 = (φ b).1) : FlipIso G1 G2 φ' := by
  obtain ⟨es1, es2, ψ, hψ⟩ := h
  exact ⟨es1, es2, ψ, fun b => (hψ b).trans (hφ b).symm⟩

/-- The boundary correspondence induced by an isomorphism. -/
def Gluing.Iso.bdryEquiv {G1 : Gluing D1} {G2 : Gluing D2} (ψ : Iso G1 G2) : G1.Bdry ≃ G2.Bdry where
  toFun := fun b => ⟨ψ.toEquiv b.1, by rw [← ψ.map_α, b.2]⟩
  invFun := fun b => ⟨ψ.toEquiv.symm b.1, by
    apply ψ.toEquiv.injective; rw [ψ.map_α]; simp [b.2]⟩
  left_inv := fun b => Subtype.ext (by simp)
  right_inv := fun b => Subtype.ext (by simp)

lemma FlipIso.ofIso {G1 : Gluing D1} {G2 : Gluing D2} (ψ : Iso G1 G2) : FlipIso G1 G2 ψ.bdryEquiv :=
  ⟨[], [], Iso.ofEq (flipSeq_nil G1) (flipSeq_nil G2).symm ψ, fun _ => rfl⟩

lemma FlipIso.ofEq {G G' : Gluing D1} (h : G = G') (φ : G.Bdry ≃ G'.Bdry) (hφ : ∀ b, (φ b).1 = b.1) :
    FlipIso G G' φ := by
  subst h
  exact ⟨[], [], Iso.ofEq (flipSeq_nil G) (flipSeq_nil G).symm (Iso.refl G), fun b => (hφ b).symm⟩

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- If every boundary component has one marked point, a flippable arc is not the only arc. -/
lemma exists_other_arc (K : Gluing D) (hcomp : ∀ b, K.α b = b → K.bsucc b = b) {e : D} (he : K.Flippable e) :
    ∃ a, K.α a ≠ a ∧ a ≠ e ∧ a ≠ K.α e := by
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := he.six_ne
  by_cases h1 : K.α (K.σ e) = K.σ e
  · by_cases h2 : K.α (K.σ (K.σ e)) = K.σ (K.σ e)
    · have hb : K.bsucc (K.σ e) = K.σ (K.σ e) := (K.bsucc_eq_iff h1 h2).mpr rfl
      rw [hcomp _ h1] at hb
      exact absurd hb h12
    · exact ⟨_, h2, Ne.symm h02, h23⟩
  · exact ⟨_, h1, Ne.symm h01, h13⟩

/-- The boundary segments of two insertions into gluings with the same gluing map are the same. -/
def bdryIdInsP (K K' : Gluing D) (hα : K'.α = K.α) (a a' : D) (ha : K.α a ≠ a) (ha' : K'.α a' ≠ a') :
    (K.insP a ha).Bdry ≃ (K'.insP a' ha').Bdry :=
  Equiv.subtypeEquivRight (fun x => by rw [insP_bdry_iff, insP_bdry_iff, hα])

/-- **One-sided lift**: a flip sequence of `K` lifts to the insertion. -/
theorem liftA : ∀ (es : List D) (K : Gluing D) (a : D) (ha : K.α a ≠ a), K.Connected →
    (∀ b, K.α b = b → K.bsucc b = b) →
    ∃ (a' : D) (ha' : K.α a' ≠ a'), FlipIso (K.insP a ha) ((K.flipSeq es).insP a' ha')
      (bdryIdInsP K (K.flipSeq es) rfl a a' ha ha')
  | [], K, a, ha, _, _ => by
    refine ⟨a, ha, FlipIso.ofEq (Gluing.ext' ?_ rfl) _ (fun _ => rfl)⟩
    funext x
    rcases x with d | i
    · show Sum.inl (K.σ d) = Sum.inl ((K.flipSeq []).σ d)
      rw [flipSeq_nil]
    · rfl
  | e :: es, K, a, ha, hK, hcomp => by
    -- first move to `insP (K.flip e) a''`
    have step : ∃ (a'' : D) (ha'' : K.α a'' ≠ a''), FlipIso (K.insP a ha) ((K.flip e).insP a'' ha'')
        (bdryIdInsP K (K.flip e) rfl a a'' ha ha'') := by
      by_cases hea : e = a ∨ e = K.α a
      · by_cases hf : K.Flippable e
        · obtain ⟨a', ha', h1, h2⟩ := K.exists_other_arc hcomp hf
          have he1 : e ≠ a' := fun h => h1 h.symm
          have he2 : e ≠ K.α a' := fun h => h2 (by rw [h, K.α2])
          have hmove := K.insP_locIndep hK a ha a' ha'
          have hflip : FlipIso (K.insP a' ha') ((K.flip e).insP a' ha')
              (bdryIdInsP K (K.flip e) rfl a' a' ha' ha') := by
            refine ⟨[Sum.inl e], [], Iso.ofEq (by rw [flipSeq_single, insP_flip_inl K a' ha' he1 he2])
              (flipSeq_nil _).symm (Iso.refl _), fun _ => rfl⟩
          exact ⟨a', ha', (hmove.trans hflip).congr (fun _ => rfl)⟩
        · refine ⟨a, ha, FlipIso.ofEq ?_ _ (fun _ => rfl)⟩
          refine Gluing.ext' ?_ rfl
          funext x
          rcases x with d | i
          · show Sum.inl (K.σ d) = Sum.inl ((K.flip e).σ d)
            rw [flip_of_not hf]
          · rfl
      · push_neg at hea
        refine ⟨a, ha, ⟨[Sum.inl e], [], Iso.ofEq (by rw [flipSeq_single, insP_flip_inl K a ha hea.1 hea.2])
          (flipSeq_nil _).symm (Iso.refl _), fun _ => rfl⟩⟩
    obtain ⟨a'', ha'', h1⟩ := step
    obtain ⟨a', ha', h2⟩ := liftA es (K.flip e) a'' ha'' (hK.flip e) (fun b hb => by
      rw [bsucc_flip K e hb]; exact hcomp b hb)
    exact ⟨a', ha', (h1.trans h2).congr (fun _ => rfl)⟩

/-- Boundary segments of `K` and of an insertion into `K`. -/
noncomputable def bdryInsPEquiv (K : Gluing D) (w : D) (hw : K.α w ≠ w) : K.Bdry ≃ (K.insP w hw).Bdry where
  toFun := fun b => ⟨Sum.inl b.1, (insP_bdry_iff K w hw _).mpr ⟨b.1, rfl, b.2⟩⟩
  invFun := fun x => ⟨((insP_bdry_iff K w hw x.1).mp x.2).choose, ((insP_bdry_iff K w hw x.1).mp x.2).choose_spec.2⟩
  left_inv := fun b => by
    apply Subtype.ext
    have := ((insP_bdry_iff K w hw (Sum.inl b.1)).mp ((insP_bdry_iff K w hw _).mpr ⟨b.1, rfl, b.2⟩)).choose_spec.1
    exact (Sum.inl_injective this).symm
  right_inv := fun x => by
    apply Subtype.ext
    exact (((insP_bdry_iff K w hw x.1).mp x.2).choose_spec.1).symm

lemma bdryInsPEquiv_apply (K : Gluing D) (w : D) (hw : K.α w ≠ w) (b : K.Bdry) :
    (bdryInsPEquiv K w hw b).1 = Sum.inl b.1 := rfl

lemma bdryInsPEquiv_symm_apply (K : Gluing D) (w : D) (hw : K.α w ≠ w) (x : (K.insP w hw).Bdry) :
    Sum.inl ((bdryInsPEquiv K w hw).symm x).1 = x.1 :=
  (((insP_bdry_iff K w hw x.1).mp x.2).choose_spec.1).symm

end Gluing

open Gluing

/-- **Lifting flip-connectivity through the insertion of a once-punctured digon.** -/
theorem insP_lift {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {K1 : Gluing D1} {K2 : Gluing D2} (hc1 : K1.Connected) (hc2 : K2.Connected)
    (hcomp1 : ∀ b, K1.α b = b → K1.bsucc b = b) (hcomp2 : ∀ b, K2.α b = b → K2.bsucc b = b)
    {φ : K1.Bdry ≃ K2.Bdry} (h : FlipIso K1 K2 φ) (w1 : D1) (hw1 : K1.α w1 ≠ w1) (w2 : D2)
    (hw2 : K2.α w2 ≠ w2) :
    FlipIso (K1.insP w1 hw1) (K2.insP w2 hw2)
      ((bdryInsPEquiv K1 w1 hw1).symm.trans (φ.trans (bdryInsPEquiv K2 w2 hw2))) := by
  obtain ⟨es1, es2, ψ, hψ⟩ := h
  obtain ⟨a1, ha1, A1⟩ := liftA es1 K1 w1 hw1 hc1 hcomp1
  obtain ⟨a2, ha2, A2⟩ := liftA es2 K2 w2 hw2 hc2 hcomp2
  have B := FlipIso.ofIso (ψ.insPIso a1 ha1)
  have C := (K2.flipSeq es2).insP_locIndep (hc2.flipSeq es2) (ψ.toEquiv a1)
    (by rw [← ψ.map_α]; exact fun h => ha1 (ψ.toEquiv.injective h)) a2 ha2
  refine (A1.trans (B.trans (C.trans A2.symm))).congr (fun x => ?_)
  obtain ⟨b, hb, hbb⟩ := (insP_bdry_iff K1 w1 hw1 x.1).mp x.2
  have hx : (bdryInsPEquiv K1 w1 hw1).symm x = ⟨b, hbb⟩ := by
    apply Subtype.ext
    have := bdryInsPEquiv_symm_apply K1 w1 hw1 x
    rw [hb] at this
    exact Sum.inl_injective this
  simp only [Equiv.trans_apply, hx]
  show Sum.inl (φ ⟨b, hbb⟩).1 = (ψ.insPIso a1 ha1).toEquiv x.1
  rw [hb, Iso.insPIso_inl]
  exact congrArg Sum.inl (hψ ⟨b, hbb⟩).symm

end QuiverMutation.Surfaces
