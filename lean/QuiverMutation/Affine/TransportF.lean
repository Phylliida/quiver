import QuiverMutation.Affine.MacroF
import QuiverMutation.Affine.Transport

/-!
# Frame change for the fueled affine macro

`affMacroF_tr`: `(affMacroF A O S y X (tr T Γ) P).val = tr T (affMacroF A' O' S y X Γ P).val` under
`FrameChange A A' T φ ψ η`. The budget uses only pairings (positions and fired totals), so the proof is the
one of `affMacro_tr`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {φ ψ : Fin n → ℝ} (O : Oracle φ) (O' : Oracle ψ) {A A' T : Mat n} {η : ℝ}
  (hF : FrameChange A A' T φ ψ η) (S : Finset (Fin n)) (y : Fin n)

include hF

lemma simPB_tr (P : Finset (Fin n)) :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n),
      (simPB A O S y P f b (tr T Γ)).val = Prod.map (tr T) id (simPB A' O' S y P f b Γ).val := by
  intro f
  induction f with
  | zero => intro b Γ; rfl
  | succ f ih =>
    intro b Γ
    simp only [simPB, Costed.val_bind, tposC_tr O O' hF, selC_tr hF]
    split_ifs
    · rfl
    · rcases selC A' P y Γ with _ | σ
      · rfl
      · simp only [Costed.val_bind, posR_tr hF, fireAt_tr hF]
        split_ifs
        · exact ih _ _
        · rfl

lemma flagX_tr (bud : ℕ) (Γ : Fin n → Vec n) (cs : List (Fin n)) (X : EMat (Fin cs.length)) :
    (flagX A O S y bud (tr T Γ) cs X).val = (flagX A' O' S y bud Γ cs X).val := by
  simp only [flagX, Costed.val_bind, posV_tr hF, stateOf_tr hF]
  split_ifs
  · exact flagC_tr O O' hF S y _
  · rfl

lemma blockB_tr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    ∀ (R : Fin m → LQ) (Γc : Fin n → Vec n) (rem used f : ℕ),
      (blockB A O S y M c R (tr T Γc) rem used f).val =
        (blockB A' O' S y M c R Γc rem used f).val.map (Prod.map (tr T) id) := by
  intro R Γc rem used f
  induction f generalizing R Γc rem used with
  | zero => rfl
  | succ f ih =>
    simp only [blockB]
    rcases firstPos R with _ | a
    · rfl
    · simp only [Costed.val_bind, posR_tr hF, fireAt_tr hF]
      split_ifs
      · simp only [Costed.val_bind, flagC_tr O O' hF]
        split_ifs
        · rfl
        · exact ih _ _ _ _
      · rfl

lemma fastB_tr (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (fastB A O S y X bud cs (tr T Γ)).val = (fastB A' O' S y X bud cs Γ).val.map (Prod.map (tr T) id) := by
  unfold fastB
  simp only [compM_tr hF, posV_tr hF]
  by_cases hm : 0 < cs.length
  swap
  · simp only [dif_neg hm]; rfl
  simp only [dif_pos hm, Costed.val_bind, flagC_tr O O' hF]
  by_cases hf0 : (flagC A' O' S y Γ).val = true
  · simp only [if_pos hf0]; rfl
  simp only [if_neg hf0, posR_tr hF]
  by_cases hnp : decide (∀ a, posR A' Γ y (cs.get a) ≤ 0) = true
  · simp only [if_pos hnp]; rfl
  simp only [if_neg hnp]
  split
  · rfl
  rename_i sd _
  split_ifs
  all_goals first
    | rfl
    | (simp only [Costed.val_bind]
       split
       · rfl
       rename_i XU _
       simp only [Costed.val_bind, flagX_tr O O' hF, stateOf_tr hF, posR_tr hF]
       by_cases hfU : (flagX A' O' S y bud Γ cs XU).val = true
       · simp only [hfU, Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind]
         rw [bisectC_congr _ _ _ (flagX A O S y bud (tr T Γ) cs) (flagX A' O' S y bud Γ cs)
           (fun X => flagX_tr O O' hF S y bud Γ cs X)]
         rcases (bisectC _ _ (flagX A' O' S y bud Γ cs) _ _ _ _).val with _ | ⟨tL, XL, tR⟩
         · rfl
         · exact blockB_tr O O' hF S y _ _ _ _ _ _ _
       · have hfU' : (flagX A' O' S y bud Γ cs XU).val = false := by simpa using hfU
         simp only [hfU', Bool.not_false, if_true, Costed.val_pure]
         split_ifs <;> rfl)

lemma compRunB_tr (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (compRunB A O S y X bud cs (tr T Γ)).val = Prod.map (tr T) id (compRunB A' O' S y X bud cs Γ).val := by
  simp only [compRunB, Costed.val_bind, simPB_tr O O' hF, Prod.map_fst, Prod.map_snd, id]
  split_ifs
  · rfl
  · simp only [Costed.val_bind, fastB_tr O O' hF]
    rcases (fastB A' O' S y X (simPB A' O' S y cs.toFinset ((cs.length + 1) ^ 3 + 1) bud Γ).val.2.2 cs
      (simPB A' O' S y cs.toFinset ((cs.length + 1) ^ 3 + 1) bud Γ).val.1).val with _ | ⟨Γ2, used⟩
    · rfl
    · rfl

lemma phase1B_tr (X : ℕ) (P : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n),
      (phase1B A O S y X P l bud (tr T Γ)).val = tr T (phase1B A' O' S y X P l bud Γ).val := by
  intro l
  induction l with
  | nil => intro bud Γ; rfl
  | cons i l ih =>
    intro bud Γ
    simp only [phase1B, Costed.val_bind, compOf_tr hF, compRunB_tr O O' hF, Prod.map_fst, Prod.map_snd, id,
      ih]

/-- **The fueled macro commutes with frame changes.** -/
theorem affMacroF_tr (X : ℕ) (Γ : Fin n → Vec n) (P : Finset (Fin n)) :
    (affMacroF A O S y X (tr T Γ) P).val = tr T (affMacroF A' O' S y X Γ P).val := by
  unfold affMacroF
  split_ifs
  · rfl
  · exact phase1B_tr O O' hF S y X P (nodesOf P) (2 ^ X) Γ

end Affine

end QuiverMutation
