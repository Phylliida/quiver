import QuiverMutation.Affine.Play

/-!
# Words on a component and plays of `y`

A component is given by a list `cs` of nodes; its indices are `Fin cs.length`, `c a = cs.get a`. Its matrix
`compM a b = (Γ c_b, Γ c_a)` and the positions `posV a = (Γ y, Γ c_a)` make a firing of `c a` in the state
(`fireAt`) a firing of `a` of the functional (`fireG`), so a word `w` on the component is played by `runW`,
with positions `playG` and fired totals `regG`; `stateOf X` computes the end state from an extended matrix.

* `posV_runW`, `runW_y`, `runW_eq_stateOf`: the dictionary.
* **`reach_runW`**: a positive play of the positions whose end state is not flagged is a legal play.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ}

/-- The matrix of a component: `compM a b = (Γ c_b, Γ c_a)`. -/
def compM (Γ : Fin n → Vec n) (cs : List (Fin n)) : Matrix (Fin cs.length) (Fin cs.length) ℤ :=
  fun a b => bil A (Γ (cs.get b)) (Γ (cs.get a))

/-- The positions on a component. -/
def posV (Γ : Fin n → Vec n) (y : Fin n) (cs : List (Fin n)) : Fin cs.length → ℤ :=
  fun a => posR A Γ y (cs.get a)

/-- Playing a word of the component. -/
def runW (y : Fin n) (cs : List (Fin n)) : (Fin n → Vec n) → List (Fin cs.length) → Fin n → Vec n
  | Γ, [] => Γ
  | Γ, a :: w => runW y cs (fireAt A Γ y (cs.get a)) w

/-- The end state computed from an extended matrix. -/
def stateOf (Γ : Fin n → Vec n) (y : Fin n) (cs : List (Fin n)) (X : EMat (Fin cs.length)) :
    Fin n → Vec n :=
  Function.update Γ y (Γ y - ∑ a, actR X (posV A Γ y cs) a • Γ (cs.get a))

variable {S : Finset (Fin n)} {y : Fin n} {cs : List (Fin n)}

lemma cs_ne_y {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (a : Fin cs.length) : cs.get a ≠ y :=
  fun h => hF.yS (h ▸ hcs a)

lemma compM_fire {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (σ : Fin n) :
    compM A (fireAt A Γ y σ) cs = compM A Γ cs := by
  funext a b
  simp only [compM, fireAt_ne A (cs_ne_y A hF hcs a), fireAt_ne A (cs_ne_y A hF hcs b)]

lemma posV_fire {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (a : Fin cs.length) :
    posV A (fireAt A Γ y (cs.get a)) y cs = fireG (compM A Γ cs) (posV A Γ y cs) a := by
  funext b
  simp only [posV, fireG, compM, smul_eq_mul]
  rw [posR_fireAt A hF (hcs a) (hcs b)]; ring

lemma Frame_runW {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) :
    ∀ w, Frame A φ S y (runW A y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => exact hF
  | cons a w ih => exact ih (hF.fire A _)

lemma compM_runW {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, compM A (runW A y cs Γ w) cs = compM A Γ cs := by
  intro w
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih => simp only [runW]; rw [ih (hF.fire A _), compM_fire A hF hcs]

lemma posV_runW {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, posV A (runW A y cs Γ w) y cs = playG (compM A Γ cs) (posV A Γ y cs) w := by
  intro w
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih =>
    simp only [runW, playG_cons]
    rw [ih (hF.fire A _), compM_fire A hF hcs, posV_fire A hF hcs]

lemma runW_ne {Γ : Fin n → Vec n} {τ : Fin n} (hτ : τ ≠ y) : ∀ w, runW A y cs Γ w τ = Γ τ := by
  intro w
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih => simp only [runW]; rw [ih, fireAt_ne A hτ]

lemma sum_single_smul {m : ℕ} (a : Fin m) (c : ℤ) (v : Fin m → Vec n) :
    ∑ b, (Pi.single a c : Fin m → ℤ) b • v b = c • v a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma runW_y {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, runW A y cs Γ w y =
      Γ y - ∑ a, regG (compM A Γ cs) (posV A Γ y cs) w a • Γ (cs.get a) := by
  intro w
  induction w generalizing Γ with
  | nil => simp [runW, regG]
  | cons a w ih =>
    simp only [runW, regG]
    rw [ih (hF.fire A _), compM_fire A hF hcs, posV_fire A hF hcs, fireAt_self]
    have hc : ∀ b, fireAt A Γ y (cs.get a) (cs.get b) = Γ (cs.get b) :=
      fun b => fireAt_ne A (cs_ne_y A hF hcs b)
    simp only [hc, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul]
    rw [sub_add_eq_sub_sub]; rfl

lemma runW_eq_stateOf {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S)
    (w : List (Fin cs.length)) : runW A y cs Γ w = stateOf A Γ y cs (mats (compM A Γ cs) w) := by
  funext τ
  by_cases hτ : τ = y
  · subst hτ
    rw [runW_y A hF hcs, stateOf, Function.update_self, actR_mats]
  · rw [runW_ne A hτ, stateOf, Function.update_of_ne hτ]

lemma runW_append (Γ : Fin n → Vec n) (w w' : List (Fin cs.length)) :
    runW A y cs Γ (w ++ w') = runW A y cs (runW A y cs Γ w) w' := by
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih => exact ih _

/-- Along a positive play the flag persists. -/
lemma flag_runW {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, PosPlay (compM A Γ cs) (posV A Γ y cs) w → Flag A φ S y Γ →
      Flag A φ S y (runW A y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => intro _ h; exact h
  | cons a w ih =>
    intro hw hfl
    obtain ⟨ha, hw'⟩ := hw
    simp only [runW]
    refine ih (hF.fire A _) ?_ (flag_fire A hF (hcs a) ha hfl)
    rw [compM_fire A hF hcs, posV_fire A hF hcs]; exact hw'

/-- **A positive play ending at a non-flagged state is a legal play.** -/
theorem reach_runW {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, PosPlay (compM A Γ cs) (posV A Γ y cs) w → ¬ Flag A φ S y (runW A y cs Γ w) →
      Reach A φ S y cs.toFinset Γ (runW A y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => intro _ _; exact .refl _
  | cons a w ih =>
    intro hw hfl
    obtain ⟨ha, hw'⟩ := hw
    have hw'' : PosPlay (compM A (fireAt A Γ y (cs.get a)) cs)
        (posV A (fireAt A Γ y (cs.get a)) y cs) w := by
      rw [compM_fire A hF hcs, posV_fire A hF hcs]; exact hw'
    have hT : ¬ TPosR A φ S y Γ := by
      intro hT
      exact hfl (flag_runW A hF hcs (a :: w) ⟨ha, hw'⟩ (Or.inl hT))
    exact .step _ hT (List.mem_toFinset.2 (List.get_mem _ _)) ha (ih (hF.fire A _) hw'' hfl)

end Affine

end QuiverMutation
