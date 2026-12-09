import QuiverMutation.Surfaces.Puncture

/-!
# Moving an inserted puncture around its base vertex (SURF, milestone M5, engine E1)

`flip_insP_rot`: flipping the arc `w ~ 3` of `insP G w` gives `insP G (α (σ² w))`, up to the isomorphism exchanging
`w ↔ 5` and `σ² w ↔ 3`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) (w : D) (hw : G.α w ≠ w)

lemma insP_flippable_inl : (G.insP w hw).Flippable (Sum.inl w) := by
  refine ⟨by simp [insP_α_inl, oα], ?_⟩
  simp [Fold, insP_α_inl, oα]

lemma insP_sixPos_inl (u : Fin 6) : (G.insP w hw).sixPos (Sum.inl w) u =
    ![Sum.inl w, Sum.inl (G.σ w), Sum.inl (G.σ (G.σ w)), Sum.inr 3, Sum.inr 4, Sum.inr 5] u := by
  fin_cases u <;> simp [sixPos, insP_α_inl, oα, pσ]

variable (hy : G.α (G.σ (G.σ w)) ≠ G.σ (G.σ w)) (hwy : G.α w ≠ G.σ (G.σ w))

/-- The swap isomorphism of location independence (b). -/
def rotEquiv : D ⊕ Fin 6 ≃ D ⊕ Fin 6 :=
  (Equiv.swap (Sum.inl w) (Sum.inr 5)).trans (Equiv.swap (Sum.inl (G.σ (G.σ w))) (Sum.inr 3))

lemma rotEquiv_apply_six (u : Fin 6) : G.rotEquiv w ((G.insP w hw).sixPos (Sum.inl w) u) =
    ![Sum.inr 5, Sum.inl (G.σ w), Sum.inr 3, Sum.inl (G.σ (G.σ w)), Sum.inr 4, Sum.inl w] u := by
  have n1 := G.σσ_ne w
  have n2 := G.σne w
  have n3 := G.σ_ne_σσ w
  rw [insP_sixPos_inl]
  fin_cases u <;> simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne, n1, n2, n3, n1.symm, n2.symm, n3.symm]

lemma rotEquiv_apply_out {x : D ⊕ Fin 6} (hx : ∀ u, (G.insP w hw).sixPos (Sum.inl w) u ≠ x) :
    G.rotEquiv w x = x := by
  have h0 := hx 0; have h2 := hx 2; have h3 := hx 3; have h5 := hx 5
  rw [insP_sixPos_inl] at h0 h2 h3 h5
  simp only [Matrix.cons_val] at h0 h2 h3 h5
  unfold rotEquiv
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h0) (Ne.symm h5),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) (Ne.symm h3)]

lemma rot_inl_w : G.rotEquiv w (Sum.inl w) = Sum.inr 5 := by
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne]

lemma rot_inl_y : G.rotEquiv w (Sum.inl (G.σ (G.σ w))) = Sum.inr 3 := by
  have := G.σσ_ne w
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne, this]

lemma rot_inr3 : G.rotEquiv w (Sum.inr 3) = Sum.inl (G.σ (G.σ w)) := by
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne]

lemma rot_inr5 : G.rotEquiv w (Sum.inr 5) = Sum.inl w := by
  have := G.σσ_ne w
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne, Ne.symm this]

lemma rot_inl_other {d : D} (h1 : d ≠ w) (h2 : d ≠ G.σ (G.σ w)) : G.rotEquiv w (Sum.inl d) = Sum.inl d := by
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne, h1, h2]

lemma rot_inr_other {i : Fin 6} (h3 : i ≠ 3) (h5 : i ≠ 5) : G.rotEquiv w (Sum.inr i) = Sum.inr i := by
  simp [rotEquiv, Equiv.swap_apply_of_ne_of_ne, h3, h5]

include hy hwy in
/-- **Location independence (b)**: flipping the arc `w ~ 3` moves the inserted digon to the arc `α (σ² w)`. -/
def flip_insP_rot :
    Iso ((G.insP w hw).flip (Sum.inl w))
      (G.insP (G.α (G.σ (G.σ w))) (by rw [G.α2]; exact fun h => hy h.symm)) where
  toEquiv := G.rotEquiv w
  map_σ := by
    have hf := G.insP_flippable_inl w hw
    intro x
    rw [flipCore_σ hf]
    by_cases hx : ∃ u, (G.insP w hw).sixPos (Sum.inl w) u = x
    · obtain ⟨u, rfl⟩ := hx
      rw [flipσ_sixPos hf, G.rotEquiv_apply_six w hw, G.rotEquiv_apply_six w hw]
      fin_cases u <;> simp [pσ, newSucc, G.σ3]
    · simp only [not_exists] at hx
      rw [flipσ_out hx, G.rotEquiv_apply_out w hw hx, G.rotEquiv_apply_out w hw (σ_out hx)]
      rcases x with d | i <;> rfl
  map_α := by
    have n1 : G.σ (G.σ w) ≠ w := G.σσ_ne w
    have hvw : G.α (G.σ (G.σ w)) ≠ w := fun h => hwy (by
      calc G.α w = G.α (G.α (G.σ (G.σ w))) := by rw [h]
        _ = G.σ (G.σ w) := G.α2 _)
    have hvaw : G.α (G.σ (G.σ w)) ≠ G.α w := fun h => n1 (G.α_injective h)
    intro x
    show G.rotEquiv w ((G.insP w hw).α x) =
      (G.insP (G.α (G.σ (G.σ w))) _).α (G.rotEquiv w x)
    rcases x with d | i
    · rw [insP_α_inl]
      by_cases h1 : d = w
      · subst h1
        rw [show G.oα d d = Sum.inr 3 from if_pos rfl, rot_inr3, rot_inl_w]
        show Sum.inl (G.σ (G.σ d)) = Sum.inl (G.α (G.α (G.σ (G.σ d))))
        rw [G.α2]
      by_cases h2 : d = G.α w
      · subst h2
        rw [show G.oα w (G.α w) = Sum.inr 5 from by unfold oα; rw [if_neg hw, if_pos rfl],
          rot_inr5, rot_inl_other G w (fun h => hw h) hwy]
        show Sum.inl w = G.oα (G.α (G.σ (G.σ w))) (G.α w)
        unfold oα
        rw [if_neg (Ne.symm hvaw), if_neg (by rw [G.α2]; exact hwy), G.α2]
      by_cases h3 : d = G.σ (G.σ w)
      · subst h3
        rw [show G.oα w (G.σ (G.σ w)) = Sum.inl (G.α (G.σ (G.σ w))) from by
          unfold oα; rw [if_neg h1, if_neg h2], rot_inl_other G w hvw hy, rot_inl_y]
        rfl
      by_cases h4 : d = G.α (G.σ (G.σ w))
      · subst h4
        rw [show G.oα w (G.α (G.σ (G.σ w))) = Sum.inl (G.σ (G.σ w)) from by
          unfold oα; rw [if_neg h1, if_neg h2, G.α2], rot_inl_y, rot_inl_other G w h1 h3]
        show Sum.inr 3 = G.oα (G.α (G.σ (G.σ w))) (G.α (G.σ (G.σ w)))
        unfold oα; rw [if_pos rfl]
      · rw [show G.oα w d = Sum.inl (G.α d) from by unfold oα; rw [if_neg h1, if_neg h2],
          rot_inl_other G w (fun h => h2 (by rw [← h, G.α2])) (fun h => h4 (by rw [← h, G.α2])),
          rot_inl_other G w h1 h3]
        show Sum.inl (G.α d) = G.oα (G.α (G.σ (G.σ w))) d
        unfold oα
        rw [if_neg h4, if_neg (by rw [G.α2]; exact h3)]
    · rw [insP_α_inr]
      fin_cases i
      · show G.rotEquiv w (Sum.inr 4) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 0))
        rw [rot_inr_other G w (by decide) (by decide), rot_inr_other G w (by decide) (by decide)]; rfl
      · show G.rotEquiv w (Sum.inr 2) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 1))
        rw [rot_inr_other G w (by decide) (by decide), rot_inr_other G w (by decide) (by decide)]; rfl
      · show G.rotEquiv w (Sum.inr 1) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 2))
        rw [rot_inr_other G w (by decide) (by decide), rot_inr_other G w (by decide) (by decide)]; rfl
      · show G.rotEquiv w (Sum.inl w) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 3))
        rw [rot_inl_w, rot_inr3, insP_α_inl]
        unfold oα
        rw [if_neg (Ne.symm hy), if_pos (G.α2 _).symm]
      · show G.rotEquiv w (Sum.inr 0) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 4))
        rw [rot_inr_other G w (by decide) (by decide), rot_inr_other G w (by decide) (by decide)]; rfl
      · show G.rotEquiv w (Sum.inl (G.α w)) = (G.insP _ _).α (G.rotEquiv w (Sum.inr 5))
        rw [rot_inl_other G w (fun h => hw h) hwy, rot_inr5, insP_α_inl]
        unfold oα
        rw [if_neg (Ne.symm hvw), if_neg (by rw [G.α2]; exact Ne.symm n1)]

end Gluing

end QuiverMutation.Surfaces
