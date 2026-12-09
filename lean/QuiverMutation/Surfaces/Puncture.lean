import QuiverMutation.Surfaces.EarStep

/-!
# Inserting a puncture (SURF, milestone M5, engine E1)

`insP G w`: replace the arc `{w, α w}` of `G` by a once-punctured digon, triangulated by a self-folded triangle
`Δ0 = (0, 1, 2)` (folded along `1 ~ 2`, loop `0`) and a triangle `Δ = (3, 4, 5)` with `4 ~ 0`, `3 ~ w`, `5 ~ α w`.

Location independence: `insP G w` and `insP G (α w)` are related by two flips inside the digon (`flip_insP_alpha`),
and flipping the arc `w ~ 3` moves the digon to the arc `α (σ² w)` (`flip_insP_rot`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- `σ` on the six new darts. -/
def pσ (i : Fin 6) : Fin 6 := ![1, 2, 0, 4, 5, 3] i

/-- `α` on the six new darts (given the insertion arc `w`). -/
def pα (G : Gluing D) (w : D) (i : Fin 6) : D ⊕ Fin 6 :=
  ![Sum.inr 4, Sum.inr 2, Sum.inr 1, Sum.inl w, Sum.inr 0, Sum.inl (G.α w)] i

/-- `α` of the insertion on old darts. -/
def oα (G : Gluing D) (w d : D) : D ⊕ Fin 6 :=
  if d = w then Sum.inr 3 else if d = G.α w then Sum.inr 5 else Sum.inl (G.α d)

lemma pσ_three (i : Fin 6) : pσ (pσ (pσ i)) = i := by fin_cases i <;> rfl

lemma pσ_ne (i : Fin 6) : pσ i ≠ i := by fin_cases i <;> decide

/-- Insertion of a once-punctured digon at the arc of `w`. -/
def insP (G : Gluing D) (w : D) (hw : G.α w ≠ w) : Gluing (D ⊕ Fin 6) where
  σ := Sum.elim (fun d => Sum.inl (G.σ d)) (fun i => Sum.inr (pσ i))
  α := Sum.elim (G.oα w) (G.pα w)
  σ3 := by
    rintro (d | i)
    · simp [G.σ3]
    · simp [pσ_three]
  σne := by
    rintro (d | i)
    · simp [G.σne]
    · simp [pσ_ne]
  α2 := by
    have hww : G.α w ≠ w := hw
    rintro (d | i)
    · simp only [Sum.elim_inl, oα]
      by_cases h1 : d = w
      · subst h1; simp [pα]
      · by_cases h2 : d = G.α w
        · subst h2; simp [pα, h1]
        · simp only [if_neg h1, if_neg h2, Sum.elim_inl, oα]
          rw [if_neg (fun h => h2 (by rw [← h, G.α2])), if_neg (fun h => h1 (G.α_injective h)), G.α2]
    · fin_cases i <;> simp [pα, oα, hww]

variable (G : Gluing D) (w : D) (hw : G.α w ≠ w)

@[simp] lemma insP_σ_inl (d : D) : (G.insP w hw).σ (Sum.inl d) = Sum.inl (G.σ d) := rfl
@[simp] lemma insP_σ_inr (i : Fin 6) : (G.insP w hw).σ (Sum.inr i) = Sum.inr (pσ i) := rfl
lemma insP_α_inl (d : D) : (G.insP w hw).α (Sum.inl d) = G.oα w d := rfl
lemma insP_α_inr (i : Fin 6) : (G.insP w hw).α (Sum.inr i) = G.pα w i := rfl

/-! ### Moving the loop to the other end of the digon -/

lemma insP_flippable4 : (G.insP w hw).Flippable (Sum.inr 4) := by
  refine ⟨by simp [insP_α_inr, pα], ?_⟩
  simp [Fold, insP_α_inr, pα, pσ]

lemma insP_flip4_σ : ((G.insP w hw).flip (Sum.inr 4)).σ =
    Sum.elim (fun d => Sum.inl (G.σ d)) (fun i => Sum.inr (![2, 4, 5, 1, 3, 0] i)) := by
  have hf := G.insP_flippable4 w hw
  rw [flipCore_σ hf]
  funext x
  rcases x with d | i
  · rfl
  · fin_cases i <;> rfl

lemma insP_flip4_flippable1 : ((G.insP w hw).flip (Sum.inr 4)).Flippable (Sum.inr 1) := by
  have h := G.insP_flip4_σ w hw
  refine ⟨by show (G.insP w hw).α (Sum.inr 1) ≠ _; simp [insP_α_inr, pα], ?_⟩
  unfold Fold
  rw [h]
  show ¬((G.insP w hw).α (Sum.inr 1) = _ ∨ (G.insP w hw).α (Sum.inr 1) = _)
  simp [insP_α_inr, pα]

lemma insP_flip41_σ : (((G.insP w hw).flip (Sum.inr 4)).flip (Sum.inr 1)).σ =
    Sum.elim (fun d => Sum.inl (G.σ d)) (fun i => Sum.inr (![4, 3, 0, 5, 2, 1] i)) := by
  have hf := G.insP_flip4_flippable1 w hw
  have h1 := G.insP_flip4_σ w hw
  rw [flipCore_σ hf]
  funext x
  have hα : ((G.insP w hw).flip (Sum.inr 4)).α = (G.insP w hw).α := rfl
  rcases x with d | i
  · simp only [flipσ, sixPos, h1, hα]; rfl
  · fin_cases i <;> (simp only [flipσ, sixPos, h1, hα]; rfl)

/-- **Location independence (a)**: two flips inside the digon move the loop to the other end. -/
def flip_insP_alpha (h' : G.α (G.α w) ≠ G.α w) :
    Iso (((G.insP w hw).flip (Sum.inr 4)).flip (Sum.inr 1)) (G.insP (G.α w) h') where
  toEquiv := Equiv.sumCongr (Equiv.refl D)
    { toFun := fun i => ![1, 4, 0, 5, 2, 3] i
      invFun := fun i => ![2, 0, 4, 5, 1, 3] i
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  map_σ := by
    rw [G.insP_flip41_σ w hw]
    rintro (d | i)
    · rfl
    · fin_cases i <;> rfl
  map_α := by
    have hα : (((G.insP w hw).flip (Sum.inr 4)).flip (Sum.inr 1)).α = (G.insP w hw).α := rfl
    rw [hα]
    rintro (d | i)
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, insP_α_inl, oα]
      by_cases h1 : d = w
      · subst h1; simp [h'.symm, hw, Ne.symm hw, G.α2]
      · by_cases h2 : d = G.α w
        · subst h2; simp [h1]
        · have h3 : d ≠ G.α (G.α w) := by rw [G.α2]; exact h1
          simp [h1, h2, h3]
    · fin_cases i <;> simp [insP_α_inr, pα, G.α2]

end Gluing

end QuiverMutation.Surfaces
