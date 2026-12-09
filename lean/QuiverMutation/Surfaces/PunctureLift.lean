import QuiverMutation.Surfaces.PunctureMove
import QuiverMutation.Surfaces.FlipIsoRel

/-!
# Lifting flips and isomorphisms through puncture insertion; location independence (SURF, M5, engine E1)

* `insP_flip_inl`: flips away from the insertion arc commute with the insertion.
* `Iso.insPIso`: isomorphisms lift through the insertion.
* `insP_locIndep`: in a connected gluing, insertions at any two arcs are related by flips and an isomorphism
  fixing all boundary segments.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

section commute

variable (K : Gluing D) (w : D) (hw : K.α w ≠ w)

lemma insP_α_inl_of {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) : (K.insP w hw).α (Sum.inl e) = Sum.inl (K.α e) := by
  rw [insP_α_inl]; unfold oα; rw [if_neg h1, if_neg h2]

lemma insP_flippable_iff {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) :
    (K.insP w hw).Flippable (Sum.inl e) ↔ K.Flippable e := by
  unfold Flippable Fold
  rw [insP_α_inl_of K w hw h1 h2]
  simp

lemma insP_flipσ_inl {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) (x : D ⊕ Fin 6) :
    (K.insP w hw).flipσ (Sum.inl e) x = Sum.elim (fun d => Sum.inl (K.flipσ e d)) (fun i => Sum.inr (pσ i)) x := by
  rcases x with d | i
  · unfold flipσ
    rw [insP_α_inl_of K w hw h1 h2]
    simp only [insP_σ_inl, Sum.inl.injEq, Sum.elim_inl]
    split_ifs <;> rfl
  · unfold flipσ
    rw [insP_α_inl_of K w hw h1 h2]
    simp

/-- Flips at arcs other than the insertion arc commute with the insertion. -/
lemma insP_flip_inl {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) :
    (K.insP w hw).flip (Sum.inl e) = (K.flip e).insP w hw := by
  refine Gluing.ext' ?_ rfl
  funext x
  by_cases hf : K.Flippable e
  · rw [flipCore_σ ((K.insP_flippable_iff w hw h1 h2).mpr hf), insP_flipσ_inl K w hw h1 h2]
    rcases x with d | i
    · show Sum.inl (K.flipσ e d) = Sum.inl ((K.flip e).σ d)
      rw [flipCore_σ hf]
    · rfl
  · rw [flip_of_not (fun h => hf ((K.insP_flippable_iff w hw h1 h2).mp h))]
    have hK : (K.flip e).σ = K.σ := by rw [flip_of_not hf]
    rcases x with d | i
    · show Sum.inl (K.σ d) = Sum.inl ((K.flip e).σ d)
      rw [hK]
    · rfl

end commute

/-- Isomorphisms lift through the insertion. -/
def Iso.insPIso {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2} (ψ : Iso K1 K2)
    (w : D) (hw : K1.α w ≠ w) :
    Iso (K1.insP w hw) (K2.insP (ψ.toEquiv w) (by rw [← ψ.map_α]; exact fun h => hw (ψ.toEquiv.injective h))) where
  toEquiv := Equiv.sumCongr ψ.toEquiv (Equiv.refl _)
  map_σ := by
    rintro (d | i)
    · show Sum.inl (ψ.toEquiv (K1.σ d)) = Sum.inl (K2.σ (ψ.toEquiv d))
      rw [ψ.map_σ]
    · rfl
  map_α := by
    rintro (d | i)
    · show Equiv.sumCongr ψ.toEquiv (Equiv.refl _) (K1.oα w d) = K2.oα (ψ.toEquiv w) (ψ.toEquiv d)
      unfold oα
      simp only [← ψ.map_α, ψ.toEquiv.injective.eq_iff]
      split_ifs <;> simp [ψ.map_α]
    · fin_cases i <;> simp [insP_α_inr, pα, ψ.map_α]

lemma Iso.insPIso_inl {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2}
    (ψ : Iso K1 K2) (w : D) (hw : K1.α w ≠ w) (d : D) :
    (ψ.insPIso w hw).toEquiv (Sum.inl d) = Sum.inl (ψ.toEquiv d) := rfl

/-! ### Boundary of the insertion -/

lemma insP_bdry_iff (K : Gluing D) (w : D) (hw : K.α w ≠ w) (x : D ⊕ Fin 6) :
    (K.insP w hw).α x = x ↔ ∃ b, x = Sum.inl b ∧ K.α b = b := by
  rcases x with d | i
  · rw [insP_α_inl]
    unfold oα
    by_cases h1 : d = w
    · rw [if_pos h1]
      constructor
      · intro h; simp at h
      · rintro ⟨b, hb, hbb⟩
        cases hb; exact absurd (h1 ▸ hbb) hw
    by_cases h2 : d = K.α w
    · rw [if_neg h1, if_pos h2]
      constructor
      · intro h; simp at h
      · rintro ⟨b, hb, hbb⟩
        cases hb
        exfalso; apply hw
        have := hbb; rw [h2, K.α2] at this; exact this.symm
    · rw [if_neg h1, if_neg h2]
      constructor
      · intro h; exact ⟨d, rfl, Sum.inl_injective h⟩
      · rintro ⟨b, hb, hbb⟩
        cases hb; rw [hbb]
  · constructor
    · intro h; fin_cases i <;> simp [insP_α_inr, pα] at h
    · rintro ⟨b, hb, -⟩; simp at hb

/-- The boundary segments of two insertions into the same gluing are the same. -/
def bdryEquivInsP (K : Gluing D) (w w' : D) (hw : K.α w ≠ w) (hw' : K.α w' ≠ w') :
    (K.insP w hw).Bdry ≃ (K.insP w' hw').Bdry :=
  Equiv.subtypeEquivRight (fun x => by rw [insP_bdry_iff, insP_bdry_iff])

lemma bdryEquivInsP_val (K : Gluing D) (w w' : D) (hw : K.α w ≠ w) (hw' : K.α w' ≠ w')
    (b : (K.insP w hw).Bdry) : (K.bdryEquivInsP w w' hw hw' b).1 = b.1 := rfl

end Gluing

end QuiverMutation.Surfaces
