import QuiverMutation.Surfaces.Prop410

/-!
# Opening a puncture into a hole (SURF2, engine E3')

`insC K w`: the arc `{w, α w}` of `K` is opened into a digon which is closed by one triangle `(0, 1, 2)` with a
boundary side `0` (a boundary component with a single marked point), `1 ~ w`, `2 ~ α w`.  If the end of `w` is a
puncture `P` of `K`, then `insC K w` is `K` with `P` replaced by a boundary component with one marked point; the
inverse operation (removing the triangle of a one-segment boundary component and gluing its two other sides) is in
`HoleRemove.lean`.

Location independence: flipping the arc `1 ~ w` moves the triangle to the next arc `α (σ w)` around the end of `w`
(`flip_insC_rot`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- `σ` on the three new darts. -/
def hσ (i : Fin 3) : Fin 3 := ![1, 2, 0] i

/-- `α` on the three new darts. -/
def hαN (G : Gluing D) (w : D) (i : Fin 3) : D ⊕ Fin 3 :=
  ![Sum.inr 0, Sum.inl w, Sum.inl (G.α w)] i

/-- `α` of the insertion on old darts. -/
def hαO (G : Gluing D) (w d : D) : D ⊕ Fin 3 :=
  if d = w then Sum.inr 1 else if d = G.α w then Sum.inr 2 else Sum.inl (G.α d)

lemma hσ_three (i : Fin 3) : hσ (hσ (hσ i)) = i := by fin_cases i <;> rfl

lemma hσ_ne (i : Fin 3) : hσ i ≠ i := by fin_cases i <;> decide

/-- Opening the arc of `w` into a digon closed by a triangle with one boundary side. -/
def insC (G : Gluing D) (w : D) (hw : G.α w ≠ w) : Gluing (D ⊕ Fin 3) where
  σ := Sum.elim (fun d => Sum.inl (G.σ d)) (fun i => Sum.inr (hσ i))
  α := Sum.elim (G.hαO w) (G.hαN w)
  σ3 := by
    rintro (d | i)
    · simp [G.σ3]
    · simp [hσ_three]
  σne := by
    rintro (d | i)
    · simp [G.σne]
    · simp [hσ_ne]
  α2 := by
    have hww : G.α w ≠ w := hw
    rintro (d | i)
    · simp only [Sum.elim_inl, hαO]
      by_cases h1 : d = w
      · subst h1; simp [hαN]
      · by_cases h2 : d = G.α w
        · subst h2; simp [hαN, h1]
        · simp only [if_neg h1, if_neg h2, Sum.elim_inl, hαO]
          rw [if_neg (fun h => h2 (by rw [← h, G.α2])), if_neg (fun h => h1 (G.α_injective h)), G.α2]
    · fin_cases i <;> simp [hαN, hαO, hww]

variable (G : Gluing D) (w : D) (hw : G.α w ≠ w)

@[simp] lemma insC_σ_inl (d : D) : (G.insC w hw).σ (Sum.inl d) = Sum.inl (G.σ d) := rfl
@[simp] lemma insC_σ_inr (i : Fin 3) : (G.insC w hw).σ (Sum.inr i) = Sum.inr (hσ i) := rfl
lemma insC_α_inl (d : D) : (G.insC w hw).α (Sum.inl d) = G.hαO w d := rfl
lemma insC_α_inr (i : Fin 3) : (G.insC w hw).α (Sum.inr i) = G.hαN w i := rfl
@[simp] lemma insC_α_inr0 : (G.insC w hw).α (Sum.inr 0) = Sum.inr 0 := rfl
@[simp] lemma insC_α_inr1 : (G.insC w hw).α (Sum.inr 1) = Sum.inl w := rfl
@[simp] lemma insC_α_inr2 : (G.insC w hw).α (Sum.inr 2) = Sum.inl (G.α w) := rfl
@[simp] lemma insC_α_w : (G.insC w hw).α (Sum.inl w) = Sum.inr 1 := by
  simp [insC_α_inl, hαO]
@[simp] lemma insC_α_αw : (G.insC w hw).α (Sum.inl (G.α w)) = Sum.inr 2 := by
  simp [insC_α_inl, hαO, hw]
lemma insC_α_of {d : D} (h1 : d ≠ w) (h2 : d ≠ G.α w) : (G.insC w hw).α (Sum.inl d) = Sum.inl (G.α d) := by
  simp [insC_α_inl, hαO, h1, h2]
@[simp] lemma hσ0 : hσ 0 = 1 := rfl
@[simp] lemma hσ1 : hσ 1 = 2 := rfl
@[simp] lemma hσ2 : hσ 2 = 0 := rfl

/-! ### Flipping the arc `1 ~ w` -/

lemma insC_flippable1 : (G.insC w hw).Flippable (Sum.inr 1) := by
  refine ⟨by simp, ?_⟩
  simp [Fold]

lemma insC_flip1_σ (x : D ⊕ Fin 3) : ((G.insC w hw).flip (Sum.inr 1)).σ x =
    if x = Sum.inr 1 then Sum.inr 0 else if x = Sum.inr 0 then Sum.inl (G.σ w)
    else if x = Sum.inl (G.σ w) then Sum.inr 1 else if x = Sum.inl w then Sum.inl (G.σ (G.σ w))
    else if x = Sum.inl (G.σ (G.σ w)) then Sum.inr 2 else if x = Sum.inr 2 then Sum.inl w
    else (G.insC w hw).σ x := by
  rw [flipCore_σ (G.insC_flippable1 w hw)]
  simp [flipσ]

/-- The four-cycle `inl (σ w) → inr 1 → inr 2 → inl w → inl (σ w)`. -/
def rotCf (x : D ⊕ Fin 3) : D ⊕ Fin 3 :=
  if x = Sum.inl (G.σ w) then Sum.inr 1 else if x = Sum.inr 1 then Sum.inr 2
  else if x = Sum.inr 2 then Sum.inl w else if x = Sum.inl w then Sum.inl (G.σ w) else x

/-- The inverse four-cycle. -/
def rotCg (x : D ⊕ Fin 3) : D ⊕ Fin 3 :=
  if x = Sum.inr 1 then Sum.inl (G.σ w) else if x = Sum.inr 2 then Sum.inr 1
  else if x = Sum.inl w then Sum.inr 2 else if x = Sum.inl (G.σ w) then Sum.inl w else x

lemma σw_ne_w : G.σ w ≠ w := G.σne w

/-- The four-cycle as a permutation. -/
def rotC : D ⊕ Fin 3 ≃ D ⊕ Fin 3 where
  toFun := G.rotCf w
  invFun := G.rotCg w
  left_inv := by
    intro x
    have hne := G.σne w
    unfold rotCf rotCg
    by_cases h1 : x = Sum.inl (G.σ w)
    · subst h1; simp
    by_cases h2 : x = Sum.inr 1
    · subst h2; simp
    by_cases h3 : x = Sum.inr 2
    · subst h3; simp [hne]
    by_cases h4 : x = Sum.inl w
    · subst h4; simp [hne, Ne.symm hne]
    simp [h1, h2, h3, h4]
  right_inv := by
    intro x
    have hne := G.σne w
    unfold rotCf rotCg
    by_cases h1 : x = Sum.inr 1
    · subst h1; simp
    by_cases h2 : x = Sum.inr 2
    · subst h2; simp
    by_cases h3 : x = Sum.inl w
    · subst h3; simp [hne, Ne.symm hne]
    by_cases h4 : x = Sum.inl (G.σ w)
    · subst h4; simp [hne, Ne.symm hne]
    simp [h1, h2, h3, h4]

lemma rotC_σw : G.rotC w (Sum.inl (G.σ w)) = Sum.inr 1 := by simp [rotC, rotCf]
lemma rotC_inr1 : G.rotC w (Sum.inr 1) = Sum.inr 2 := by simp [rotC, rotCf]
lemma rotC_inr2 : G.rotC w (Sum.inr 2) = Sum.inl w := by simp [rotC, rotCf]
lemma rotC_w : G.rotC w (Sum.inl w) = Sum.inl (G.σ w) := by
  simp [rotC, rotCf, Ne.symm (G.σne w)]
lemma rotC_inr0 : G.rotC w (Sum.inr 0) = Sum.inr 0 := by simp [rotC, rotCf]
lemma rotC_of {d : D} (h1 : d ≠ G.σ w) (h2 : d ≠ w) : G.rotC w (Sum.inl d) = Sum.inl d := by
  simp [rotC, rotCf, h1, h2]

lemma insC_α_eq_inr1 {x : D} (hx : x = w) : (G.insC w hw).α (Sum.inl x) = Sum.inr 1 := by
  rw [hx]; exact G.insC_α_w w hw
lemma insC_α_eq_inr2 {x : D} (hx : x = G.α w) : (G.insC w hw).α (Sum.inl x) = Sum.inr 2 := by
  rw [hx]; exact G.insC_α_αw w hw

/-- **Location independence**: flipping the arc `1 ~ w` moves the triangle with the boundary side to the next arc
`α (σ w)` around the end of `w` (when `σ w` is glued). -/
def flip_insC_rot (hσw : G.α (G.σ w) ≠ G.σ w) (hw' : G.α (G.α (G.σ w)) ≠ G.α (G.σ w)) :
    Iso ((G.insC w hw).flip (Sum.inr 1)) (G.insC (G.α (G.σ w)) hw') where
  toEquiv := G.rotC w
  map_σ := by
    intro x
    have n1 := G.σne w
    have n2 := G.σσ_ne w
    have n3 := G.σ_ne_σσ w
    have n1' := Ne.symm n1
    have n2' := Ne.symm n2
    have n3' := Ne.symm n3
    rw [G.insC_flip1_σ w hw x]
    rcases x with d | i
    · by_cases h1 : d = G.σ w
      · rw [h1]; simp [rotC_σw, rotC_inr1]
      by_cases h2 : d = w
      · rw [h2]; simp [n1', n2, rotC_w, G.rotC_of w n3' n2]
      by_cases h3 : d = G.σ (G.σ w)
      · rw [h3]; simp [n3', n2, rotC_inr2, G.rotC_of w n3' n2, G.σ3]
      · have h1' : G.σ d ≠ G.σ w := fun h => h2 (G.σ_injective h)
        have h2' : G.σ d ≠ w := fun h => h3 (by rw [← h, G.σ3])
        simp [h1, h2, h3, G.rotC_of w h1 h2, G.rotC_of w h1' h2']
    · fin_cases i
      · simp [rotC_σw, rotC_inr0]
      · simp [rotC_inr1, rotC_inr0]
      · simp [rotC_inr2, rotC_w]
  map_α := by
    have hα : ((G.insC w hw).flip (Sum.inr 1)).α = (G.insC w hw).α := rfl
    rw [hα]
    intro x
    have n1 := G.σne w
    have n2 := G.σσ_ne w
    have n3 := G.σ_ne_σσ w
    have hw'' : G.α (G.α (G.σ w)) = G.σ w := G.α2 _
    rcases x with d | i
    · by_cases ha : d = w
      · -- case (a)
        rw [ha, insC_α_w, rotC_inr1, rotC_w, insC_α_eq_inr2 G _ hw' hw''.symm]
      by_cases hb : d = G.σ w
      · -- case (b)
        rw [hb, rotC_σw, insC_α_inr1]
        by_cases hb' : G.σ w = G.α w
        · rw [insC_α_eq_inr2 G w hw hb', rotC_inr2, hb', G.α2]
        · rw [insC_α_of G w hw (hb ▸ ha) hb', rotC_of G w hσw
            (fun h => hb' ((G.α2 _).symm.trans (congrArg G.α h)))]
      by_cases hc : d = G.σ (G.σ w)
      · -- case (c)
        rw [hc, rotC_of G w (Ne.symm n3) n2]
        by_cases hc1 : G.σ (G.σ w) = G.α w
        · have e1 : G.α w ≠ G.α (G.σ w) := fun h => n1 (G.α_injective h).symm
          have e2 : G.α w ≠ G.α (G.α (G.σ w)) := by rw [hw'', ← hc1]; exact Ne.symm n3
          rw [insC_α_eq_inr2 G w hw hc1, rotC_inr2, hc1, insC_α_of G _ hw' e1 e2, G.α2]
        · rw [insC_α_of G w hw n2 hc1]
          by_cases hc2 : G.σ (G.σ w) = G.α (G.σ w)
          · rw [show G.α (G.σ (G.σ w)) = G.σ w by rw [hc2, hw''], rotC_σw,
              insC_α_eq_inr1 G _ hw' hc2]
          · have hc3 : G.α (G.σ (G.σ w)) ≠ G.σ w := fun h => hc2 (G.α_injective (h.trans hw''.symm))
            have hc4 : G.α (G.σ (G.σ w)) ≠ w := fun h => hc1 ((G.α2 _).symm.trans (congrArg G.α h))
            rw [rotC_of G w hc3 hc4, insC_α_of G _ hw' hc2 (by rw [hw'']; exact Ne.symm n3)]
      by_cases hd : d = G.α w
      · -- case (d)
        have e1 : G.α w ≠ G.α (G.σ w) := fun h => n1 (G.α_injective h).symm
        have e2 : G.α w ≠ G.α (G.α (G.σ w)) := by rw [hw'']; exact hd ▸ hb
        rw [hd, insC_α_αw, rotC_inr2, rotC_of G w (hd ▸ hb) (hd ▸ ha), insC_α_of G _ hw' e1 e2, G.α2]
      by_cases he : d = G.α (G.σ w)
      · -- case (e)
        rw [insC_α_of G w hw ha hd, he, hw'', rotC_σw, rotC_of G w (he ▸ hb) (he ▸ ha),
          insC_α_eq_inr1 G _ hw' rfl]
      · -- case (f)
        rw [insC_α_of G w hw ha hd]
        have f1 : G.α d ≠ G.σ w := fun h => he (by rw [← h, G.α2])
        have f2 : G.α d ≠ w := fun h => hd (by rw [← h, G.α2])
        rw [rotC_of G w f1 f2, rotC_of G w hb ha, insC_α_of G _ hw' he (by rw [hw'']; exact hb)]
    · fin_cases i
      · simp [rotC_inr0]
      · show G.rotC w (Sum.inl w) = (G.insC _ hw').α (G.rotC w (Sum.inr 1))
        rw [rotC_inr1, rotC_w]
        show _ = Sum.inl (G.α (G.α (G.σ w)))
        rw [hw'']
      · show G.rotC w (Sum.inl (G.α w)) = (G.insC _ hw').α (G.rotC w (Sum.inr 2))
        rw [rotC_inr2]
        by_cases hx : G.α w = G.σ w
        · rw [hx, rotC_σw]
          exact (insC_α_eq_inr1 G _ hw' (by rw [← hx, G.α2])).symm
        · have hx' : w ≠ G.α (G.σ w) := fun h => hx ((congrArg G.α h).trans hw'')
          rw [rotC_of G w hx hw, insC_α_of G _ hw' hx' (by rw [hw'']; exact Ne.symm n1)]

end Gluing

end QuiverMutation.Surfaces
