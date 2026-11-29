import QuiverMutation.Affine.Macro
import QuiverMutation.AccelTransport

/-!
# Frame change for the affine macro

Under `Accel.FrameChange A A' T φ ψ η` (`Tᵀ A T = A'`, `ψ = η · φ ∘ T`, `η > 0`), the macro commutes with
`Γ ↦ T ∘ Γ` (`Accel.tr T`):

`(affMacro A O S y (tr T Γ) P).val = tr T (affMacro A' O' S y Γ P).val`  (`affMacro_tr`).

Every decision of the macro depends only on pairings `bil A` of the vectors of `Γ` (the component matrix,
positions, closure), integer combinations of them (fired totals, end states) and oracle signs of integer
combinations; so no inverse of `T` is needed.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {φ ψ : Fin n → ℝ} (O : Oracle φ) (O' : Oracle ψ) {A A' T : Mat n} {η : ℝ}
  (hF : FrameChange A A' T φ ψ η) (S : Finset (Fin n)) (y : Fin n)

include hF

lemma compM_tr (Γ : Fin n → Vec n) (cs : List (Fin n)) : compM A (tr T Γ) cs = compM A' Γ cs := by
  funext a b; simp only [compM, tr_apply, hF.bil]

lemma posV_tr (Γ : Fin n → Vec n) (cs : List (Fin n)) : posV A (tr T Γ) y cs = posV A' Γ y cs := by
  funext a; simp only [posV, posR_tr hF]

lemma flagC_tr (Γ : Fin n → Vec n) : (flagC A O S y (tr T Γ)).val = (flagC A' O' S y Γ).val := by
  simp only [flagC, Costed.val_bind, Costed.val_pure, tposC_tr O O' hF, tr_apply, ← lin_tr O O' hF]

lemma simP_tr (P : Finset (Fin n)) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n),
      (simP A O S P y f (tr T Γ)).val = Prod.map (tr T) id (simP A' O' S P y f Γ).val := by
  intro f
  induction f with
  | zero => intro Γ; rfl
  | succ f ih =>
    intro Γ
    simp only [simP, Costed.val_bind, tposC_tr O O' hF, selC_tr hF]
    split_ifs
    · rfl
    · rcases selC A' P y Γ with _ | σ
      · rfl
      · simp only [Costed.val_bind, fireAt_tr hF, ih]

lemma expOK_tr (cs : List (Fin n)) (Γ : Fin n → Vec n) (k : ℕ) :
    ExpOK O y cs (tr T Γ) k ↔ ExpOK O' y cs Γ k := by
  unfold ExpOK
  simp only [tr_apply, ← mulVec_smul, ← mulVec_sub, ← lin_tr O O' hF]

lemma heightExpC_tr (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (heightExpC O y cs (tr T Γ)).val = (heightExpC O' y cs Γ).val := by
  have hc : (∀ a : Fin cs.length, (O.lin (tr T Γ (cs.get a))).val = SignType.pos) ↔
      ∀ a : Fin cs.length, (O'.lin (Γ (cs.get a))).val = SignType.pos := by
    simp only [tr_apply, ← lin_tr O O' hF]
  unfold heightExpC
  by_cases h : ∀ a : Fin cs.length, (O'.lin (Γ (cs.get a))).val = SignType.pos
  · rw [dif_pos (hc.2 h), dif_pos h]
    exact Nat.find_congr' (expOK_tr O O' hF y cs Γ _)
  · rw [dif_neg (fun h' => h (hc.1 h')), dif_neg h]

lemma stateOf_tr (Γ : Fin n → Vec n) (cs : List (Fin n)) (X : EMat (Fin cs.length)) :
    stateOf A (tr T Γ) y cs X = tr T (stateOf A' Γ y cs X) := by
  simp only [stateOf, posV_tr hF, tr_update, tr_apply, mulVec_sub, mulVec_sum, mulVec_smul]

omit hF in
lemma bisectC_congr {m : ℕ} (ra : ℚ → Option (EMat (Fin m))) (rc rc' : ℚ → ℕ)
    (fl fl' : EMat (Fin m) → Costed Bool) (hfl : ∀ X, (fl X).val = (fl' X).val) :
    ∀ k tL XL tR, (bisectC ra rc fl k tL XL tR).val = (bisectC ra rc' fl' k tL XL tR).val := by
  intro k
  induction k with
  | zero => intro tL XL tR; rfl
  | succ k ih =>
    intro tL XL tR
    simp only [bisectC, Costed.val_bind]
    rcases ra ((tL + tR) / 2) with _ | Xm
    · rfl
    · simp only [Costed.val_bind, hfl]
      split_ifs
      · exact ih _ _ _
      · exact ih _ _ _

lemma blockC_tr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    ∀ (R : Fin m → LQ) (Γc : Fin n → Vec n) (f : ℕ),
      (blockC A O S y M c R (tr T Γc) f).val = (blockC A' O' S y M c R Γc f).val.map (tr T) := by
  intro R Γc f
  induction f generalizing R Γc with
  | zero => rfl
  | succ f ih =>
    simp only [blockC]
    rcases firstPos R with _ | a
    · rfl
    · simp only [Costed.val_bind, fireAt_tr hF, flagC_tr O O' hF]
      split_ifs
      · rfl
      · exact ih _ _

/-- **The fast path commutes with the frame change.** -/
lemma fastC_tr (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (fastC A O S y cs (tr T Γ)).val = (fastC A' O' S y cs Γ).val.map (tr T) := by
  unfold fastC
  simp only [compM_tr hF, posV_tr hF]
  by_cases hm : 0 < cs.length
  swap
  · simp only [dif_neg hm]; rfl
  simp only [dif_pos hm]
  by_cases hchk : (gcmCheck (compM A' Γ cs) && connCheck (compM A' Γ cs) &&
      nullCheck (compM A' Γ cs) (kernelVec cs.length (compM A' Γ cs))) = true
  swap
  · simp only [if_neg hchk]; rfl
  simp only [if_pos hchk, Costed.val_bind, flagC_tr O O' hF]
  by_cases hf0 : (flagC A' O' S y Γ).val = true
  · simp only [if_pos hf0]; rfl
  simp only [if_neg hf0]
  split
  · rfl
  rename_i sd _
  simp only [Costed.val_bind, heightExpC_tr O O' hF]
  split
  · rfl
  rename_i XU _
  simp only [Costed.val_bind, stateOf_tr hF, flagC_tr O O' hF, posR_tr hF]
  by_cases hfU : (flagC A' O' S y (stateOf A' Γ y cs XU)).val = true
  · simp only [hfU, Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind]
    rw [bisectC_congr _ _ _ (fun X => flagC A O S y (tr T (stateOf A' Γ y cs X)))
      (fun X => flagC A' O' S y (stateOf A' Γ y cs X)) (fun X => flagC_tr O O' hF S y _)]
    rcases (bisectC _ _ (fun X => flagC A' O' S y (stateOf A' Γ y cs X)) _ _ _ _).val with _ | ⟨tL, XL, tR⟩
    · rfl
    · exact blockC_tr O O' hF S y _ _ _ _ _
  · have hfU' : (flagC A' O' S y (stateOf A' Γ y cs XU)).val = false := by simpa using hfU
    simp only [hfU', Bool.not_false, if_true, Costed.val_pure]
    split_ifs <;> rfl

lemma compOf_tr (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    compOf A (tr T Γ) P i = compOf A' Γ P i := by
  simp only [compOf, tr_apply, hF.bil]

lemma compRun_tr (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (compRun A O S y cs (tr T Γ)).val = tr T (compRun A' O' S y cs Γ).val := by
  simp only [compRun, Costed.val_bind, simP_tr O O' hF, Prod.map_fst, Prod.map_snd, id]
  split_ifs
  · rfl
  · simp only [Costed.val_bind, Costed.val_pure, fastC_tr O O' hF]
    rcases (fastC A' O' S y cs (simP A' O' S cs.toFinset y ((cs.length + 1) ^ 3 + 1) Γ).val.1).val
      with _ | Γ2
    · rfl
    · rfl

lemma phase1_tr (P : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (Γ : Fin n → Vec n),
      (phase1 A O S y P l (tr T Γ)).val = tr T (phase1 A' O' S y P l Γ).val := by
  intro l
  induction l with
  | nil => intro Γ; rfl
  | cons i l ih =>
    intro Γ
    simp only [phase1, Costed.val_bind, compOf_tr hF, compRun_tr O O' hF, ih]

lemma endC_tr (P : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (endC A O S y P (tr T Γ)).val = (endC A' O' S y P Γ).val := by
  simp only [endC, Costed.val_bind, Costed.val_pure, tposC_tr O O' hF, posR_tr hF]

lemma naiveFinish_tr (P : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (naiveFinish A O S y P (tr T Γ)).val = tr T (naiveFinish A' O' S y P Γ).val := by
  simp only [naiveFinish, Costed.val_bind, endC_tr O O' hF]
  split_ifs
  · rfl
  · simp only [Costed.val_bind, Costed.val_pure, heightExpC_tr O O' hF, simP_tr O O' hF,
      Prod.map_fst]

/-- **The affine macro commutes with frame changes**: no inverse of `T` is needed. -/
theorem affMacro_tr (Γ : Fin n → Vec n) (P : Finset (Fin n)) :
    (affMacro A O S y (tr T Γ) P).val = tr T (affMacro A' O' S y Γ P).val := by
  simp only [affMacro, Costed.val_bind, phase1_tr O O' hF, naiveFinish_tr O O' hF]

end Affine

end QuiverMutation
