import QuiverMutation.Surfaces.PunctureLift

/-!
# Location independence of the puncture insertion (SURF, milestone M5, engine E1)

`insP_locIndep`: in a connected gluing, the insertions of a once-punctured digon at any two arcs are related by flips
and an isomorphism which is the identity on boundary segments.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (K : Gluing D)

lemma flipSeq_pair (H : Gluing D) (a b : D) : H.flipSeq [a, b] = (H.flip a).flip b := by
  rw [flipSeq_cons, flipSeq_cons, flipSeq_nil]

lemma flipSeq_single (H : Gluing D) (a : D) : H.flipSeq [a] = H.flip a := by
  rw [flipSeq_cons, flipSeq_nil]

/-- Moving the loop to the other end of the digon, as a `FlipIso`. -/
lemma insP_move_alpha (d : D) (hd : K.α d ≠ d) (hd' : K.α (K.α d) ≠ K.α d) :
    FlipIso (K.insP d hd) (K.insP (K.α d) hd') (K.bdryEquivInsP d (K.α d) hd hd') :=
  ⟨[Sum.inr 4, Sum.inr 1], [],
    Iso.ofEq (flipSeq_pair _ _ _) (flipSeq_nil _).symm (K.flip_insP_alpha d hd hd'),
    fun b => by
      obtain ⟨x, hx⟩ := b
      obtain ⟨b, rfl, -⟩ := (insP_bdry_iff K d hd x).mp hx
      rfl⟩

/-- Rotating the digon around its base vertex, as a `FlipIso`. -/
lemma insP_move_rot (d : D) (hd : K.α d ≠ d) (hy : K.α (K.σ (K.σ d)) ≠ K.σ (K.σ d))
    (hwy : K.α d ≠ K.σ (K.σ d)) (hd' : K.α (K.α (K.σ (K.σ d))) ≠ K.α (K.σ (K.σ d))) :
    FlipIso (K.insP d hd) (K.insP (K.α (K.σ (K.σ d))) hd')
      (K.bdryEquivInsP d _ hd hd') := by
  refine ⟨[Sum.inl d], [], Iso.ofEq (flipSeq_single _ _) (flipSeq_nil _).symm
    (K.flip_insP_rot d hd hy hwy), fun b => ?_⟩
  obtain ⟨x, hx⟩ := b
  obtain ⟨b, rfl, hbb⟩ := (insP_bdry_iff K d hd x).mp hx
  show K.rotEquiv d (Sum.inl b) = Sum.inl b
  exact K.rot_inl_other d (fun h => hd (by rw [← h]; exact hbb))
    (fun h => hy (by rw [← h]; exact hbb))

lemma bdryEquivInsP_trans (a b c : D) (ha : K.α a ≠ a) (hb : K.α b ≠ b) (hc : K.α c ≠ c) :
    (K.bdryEquivInsP a b ha hb).trans (K.bdryEquivInsP b c hb hc) = K.bdryEquivInsP a c ha hc := by
  ext x; rfl

lemma bdryEquivInsP_symm (a b : D) (ha : K.α a ≠ a) (hb : K.α b ≠ b) :
    (K.bdryEquivInsP a b ha hb).symm = K.bdryEquivInsP b a hb ha := by
  ext x; rfl

lemma insP_congr_target {a b c : D} {ha : K.α a ≠ a} (hbc : b = c) (hb : K.α b ≠ b) (hc : K.α c ≠ c)
    (h : FlipIso (K.insP a ha) (K.insP b hb) (K.bdryEquivInsP a b ha hb)) :
    FlipIso (K.insP a ha) (K.insP c hc) (K.bdryEquivInsP a c ha hc) := by
  subst hbc; exact h

/-- Insertion positions related by flips. -/
def InsRel (w : D) (hw : K.α w ≠ w) (d : D) : Prop :=
  ∃ hd : K.α d ≠ d, FlipIso (K.insP w hw) (K.insP d hd) (K.bdryEquivInsP w d hw hd)

lemma InsRel.refl (w : D) (hw : K.α w ≠ w) : K.InsRel w hw w :=
  ⟨hw, [], [], Iso.ofEq (flipSeq_nil _) (flipSeq_nil _).symm (Iso.refl _), fun _ => rfl⟩

lemma InsRel.step {w d d' : D} {hw : K.α w ≠ w} (h : K.InsRel w hw d) (hd' : K.α d' ≠ d')
    (hm : ∀ hd, FlipIso (K.insP d hd) (K.insP d' hd') (K.bdryEquivInsP d d' hd hd')) : K.InsRel w hw d' := by
  obtain ⟨hd, h⟩ := h
  refine ⟨hd', ?_⟩
  have := h.trans (hm hd)
  rwa [bdryEquivInsP_trans] at this

lemma InsRel.step_back {w d d' : D} {hw : K.α w ≠ w} (h : K.InsRel w hw d) (hd' : K.α d' ≠ d')
    (hm : ∀ hd, FlipIso (K.insP d' hd') (K.insP d hd) (K.bdryEquivInsP d' d hd' hd)) : K.InsRel w hw d' :=
  h.step K hd' (fun hd => by have := (hm hd).symm; rwa [bdryEquivInsP_symm] at this)

lemma InsRel.alpha {w d : D} {hw : K.α w ≠ w} (h : K.InsRel w hw d) : K.InsRel w hw (K.α d) := by
  have hd := h.1
  have hd' : K.α (K.α d) ≠ K.α d := by rw [K.α2]; exact fun e => hd e.symm
  exact h.step K hd' (fun hd => K.insP_move_alpha d hd hd')

/-- All arcs of the triangle of an insertion position are insertion positions. -/
lemma InsRel.triangle {w d : D} {hw : K.α w ≠ w} (h : K.InsRel w hw d) :
    (K.α (K.σ (K.σ d)) ≠ K.σ (K.σ d) → K.InsRel w hw (K.σ (K.σ d))) ∧
    (K.α (K.σ d) ≠ K.σ d → K.InsRel w hw (K.σ d)) := by
  have hd := h.1
  constructor
  · intro hy
    by_cases hwy : K.α d = K.σ (K.σ d)
    · rw [← hwy]; exact h.alpha K
    · have hd' : K.α (K.α (K.σ (K.σ d))) ≠ K.α (K.σ (K.σ d)) := by rw [K.α2]; exact fun e => hy e.symm
      have h1 := h.step K hd' (fun hd0 => K.insP_move_rot d hd0 hy hwy hd')
      have := h1.alpha K
      rwa [K.α2] at this
  · intro hx
    by_cases hxd : K.α (K.σ d) = d
    · have := h.alpha K
      have e : K.α d = K.σ d := by
        calc K.α d = K.α (K.α (K.σ d)) := by rw [hxd]
          _ = K.σ d := K.α2 _
      rwa [e] at this
    · -- rotate from `σ d` to `α d`
      have hσσ : K.σ (K.σ (K.σ d)) = d := K.σ3 d
      have hy : K.α (K.σ (K.σ (K.σ d))) ≠ K.σ (K.σ (K.σ d)) := by rw [hσσ]; exact hd
      have hwy : K.α (K.σ d) ≠ K.σ (K.σ (K.σ d)) := by rw [hσσ]; exact hxd
      have had : K.α (K.α d) ≠ K.α d := by rw [K.α2]; exact fun e => hd e.symm
      have hrot := K.insP_move_rot (K.σ d) hx hy hwy (by rw [hσσ]; exact had)
      have hA := h.alpha K
      refine hA.step_back K hx (fun hd0 => ?_)
      exact K.insP_congr_target (show K.α (K.σ (K.σ (K.σ d))) = K.α d by rw [hσσ]) _ hd0 hrot

/-- **Location independence**: in a connected gluing, insertions at any two arcs are related by flips and an
isomorphism fixing all boundary segments. -/
theorem insP_locIndep (hK : K.Connected) (w : D) (hw : K.α w ≠ w) (d : D) (hd : K.α d ≠ d) :
    FlipIso (K.insP w hw) (K.insP d hd) (K.bdryEquivInsP w d hw hd) := by
  -- every arc of every triangle reachable from `w` is an insertion position
  let P : D → Prop := fun x => ∀ a, (a = x ∨ a = K.σ x ∨ a = K.σ (K.σ x)) → K.α a ≠ a → K.InsRel w hw a
  have tri : ∀ x, K.α x ≠ x → K.InsRel w hw x → P x := by
    intro x hx hR a ha hag
    rcases ha with rfl | rfl | rfl
    · exact hR
    · exact (hR.triangle K).2 hag
    · exact (hR.triangle K).1 hag
  have hPσ : ∀ x, P x → P (K.σ x) := by
    intro x hP a ha hag
    apply hP a _ hag
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (K.σ3 x)
  have hPα : ∀ x, P x → P (K.α x) := by
    intro x hP
    by_cases hx : K.α x = x
    · rw [hx]; exact hP
    · have hR := hP x (Or.inl rfl) hx
      exact tri _ (by rw [K.α2]; exact fun e => hx e.symm) (hR.alpha K)
  have hall : ∀ x, P x := by
    intro x
    have := hK w x
    induction this with
    | refl => exact tri w hw (InsRel.refl K w hw)
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact hPσ _ ih
      · exact hPα _ ih
  obtain ⟨hd0, h⟩ := hall d d (Or.inl rfl) hd
  exact h

end Gluing

end QuiverMutation.Surfaces
