import QuiverMutation.SkewUG.MCost2S
import QuiverMutation.AccelTransport

/-!
# Frame change for the symmetrizable affine macro (SKEWAFF5)

Species version of `Affine/Transport.lean` and `Affine/TransportF.lean`. Under `Accel.FrameChange A A' T φ ψ η`
(`Tᵀ A T = A'`, `ψ = η · φ ∘ T`, `η > 0`) every primitive of the symmetrizable affine macro commutes with
`Γ ↦ T ∘ Γ` (`Accel.tr T`): coroot pairings (`copG_tr`), positions, firings, the T-test and the flag test, the
component matrix and the fueled fast path, and finally

`(affMacroFS A O S y X (tr T Γ) P).val = tr T (affMacroFS A' O' S y X Γ P).val`  (`affMacroFS_tr`).

Every decision depends only on pairings `bil A` of the vectors of `Γ`, integer combinations of them and oracle
signs of integer combinations; no inverse of `T` is needed.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma stateOfS_tr (T : Mat n) (Γ : Fin n → Vec n) (y : Fin n) (cs : List (Fin n)) (X : Fin cs.length → ℤ) :
    stateOfS (tr T Γ) y cs X = tr T (stateOfS Γ y cs X) := by
  simp only [stateOfS, tr_update, tr_apply, mulVec_sub, mulVec_sum, mulVec_smul]

lemma bisectS_congr {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl fl' : α → Costed Bool)
    (hfl : ∀ X, (fl X).val = (fl' X).val) :
    ∀ k tL XL tR, (bisectS ra rc fl k tL XL tR).val = (bisectS ra rc fl' k tL XL tR).val := by
  intro k
  induction k with
  | zero => intro tL XL tR; rfl
  | succ k ih =>
    intro tL XL tR
    simp only [bisectS, Costed.val_bind]
    rcases ra ((tL + tR) / 2) with _ | Xm
    · rfl
    · simp only [Costed.val_bind, hfl]
      split_ifs
      · exact ih _ _ _
      · exact ih _ _ _

variable {φ ψ : Fin n → ℝ} (O : Oracle φ) (O' : Oracle ψ) {A A' T : Mat n} {η : ℝ}
  (hF : FrameChange A A' T φ ψ η) (S : Finset (Fin n)) (y : Fin n)

include hF

lemma copG_tr (u x : Vec n) : copG A (T *ᵥ u) (T *ᵥ x) = copG A' u x := by
  simp only [copG, hF.bil]

lemma posS_tr (Γ : Fin n → Vec n) (z σ : Fin n) : posS A (tr T Γ) z σ = posS A' Γ z σ := by
  simp only [posS, tr_apply, copG_tr hF]

lemma fireAtS_tr (Γ : Fin n → Vec n) (z σ : Fin n) : fireAtS A (tr T Γ) z σ = tr T (fireAtS A' Γ z σ) := by
  simp only [fireAtS, tr_update, posS_tr hF, tr_apply, mulVec_sub, mulVec_smul]

lemma tposCS_tr (Γ : Fin n → Vec n) : (tposCS A O S y (tr T Γ)).val = (tposCS A' O' S y Γ).val := by
  simp only [tposCS, Costed.val_bind, posS_tr hF]
  split_ifs
  · rfl
  · rw [val_anyC, val_anyC]
    congr 1
    funext σ
    simp only [Costed.val_bind, Costed.val_pure, lin_tr O O' hF, mulVec_sub, mulVec_smul, tr_apply]

lemma flagCS_tr (Γ : Fin n → Vec n) : (flagCS A O S y (tr T Γ)).val = (flagCS A' O' S y Γ).val := by
  simp only [flagCS, Costed.val_bind, Costed.val_pure, tposCS_tr O O' hF, tr_apply, ← lin_tr O O' hF]

lemma compRS_tr (Γ : Fin n → Vec n) (cs : List (Fin n)) : compRS A (tr T Γ) cs = compRS A' Γ cs := by
  funext a b; simp only [compRS, tr_apply, copG_tr hF]

lemma posVS_tr (Γ : Fin n → Vec n) (cs : List (Fin n)) : posVS A (tr T Γ) y cs = posVS A' Γ y cs := by
  funext a; simp only [posVS, posS_tr hF]

lemma selCS_tr (P : Finset (Fin n)) (Γ : Fin n → Vec n) : selCS A y P (tr T Γ) = selCS A' y P Γ := by
  simp only [selCS, posS_tr hF]

lemma simPBS_tr (P : Finset (Fin n)) :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n),
      (simPBS A O S y P f b (tr T Γ)).val = Prod.map (tr T) id (simPBS A' O' S y P f b Γ).val := by
  intro f
  induction f with
  | zero => intro b Γ; rfl
  | succ f ih =>
    intro b Γ
    simp only [simPBS, Costed.val_bind, tposCS_tr O O' hF, selCS_tr hF]
    split_ifs
    · rfl
    · rcases selCS A' y P Γ with _ | σ
      · rfl
      · simp only [Costed.val_bind, posS_tr hF, fireAtS_tr hF]
        split_ifs
        · exact ih _ _
        · rfl

lemma flagXS_tr (bud : ℕ) (Γ : Fin n → Vec n) (cs : List (Fin n)) (X : Fin cs.length → ℤ) :
    (flagXS A O S y bud (tr T Γ) cs X).val = (flagXS A' O' S y bud Γ cs X).val := by
  simp only [flagXS, Costed.val_bind, stateOfS_tr]
  split_ifs
  · exact flagCS_tr O O' hF S y _
  · rfl

lemma blockBS_tr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    ∀ (ph βh : Fin m → ℤ) (Γc : Fin n → Vec n) (rem used f : ℕ),
      (blockBS A O S y M c ph βh (tr T Γc) rem used f).val =
        (blockBS A' O' S y M c ph βh Γc rem used f).val.map (Prod.map (tr T) id) := by
  intro ph βh Γc rem used f
  induction f generalizing ph βh Γc rem used with
  | zero => rfl
  | succ f ih =>
    simp only [blockBS]
    rcases (List.finRange m).find? (fun a => lexPos (ph a) (βh a)) with _ | a
    · rfl
    · simp only [Costed.val_bind, posS_tr hF, fireAtS_tr hF]
      split_ifs
      · simp only [Costed.val_bind, flagCS_tr O O' hF]
        split_ifs
        · rfl
        · exact ih _ _ _ _ _
      · rfl

lemma flOfS_tr (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) (W : Fin (cs.length - 1) → List (Fin cs.length))
    (p : Fin cs.length → ℤ) (Xc : CW cs.length) :
    (flOfS A O S y bud cs (tr T Γ) W p Xc).val = (flOfS A' O' S y bud cs Γ W p Xc).val := by
  simp only [flOfS, compRS_tr hF]
  rcases pushW (compRS A' Γ cs) W Xc p with _ | r
  · rfl
  · exact flagXS_tr O O' hF S y _ _ _ _

lemma tailOfS_tr (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n)
    (W : Fin (cs.length - 1) → List (Fin cs.length)) (b p δ : Fin cs.length → ℤ) (XL : CW cs.length) (tR : ℚ) :
    (tailOfS A O S y bud cs (tr T Γ) W b p δ XL tR).val =
      (tailOfS A' O' S y bud cs Γ W b p δ XL tR).val.map (Prod.map (tr T) id) := by
  simp only [tailOfS, compRS_tr hF]
  rcases pushW (compRS A' Γ cs) W XL p with _ | rL <;>
  rcases pushW (compRS A' Γ cs) W XL (famP p b δ tR) with _ | rP <;>
  rcases pushW (compRS A' Γ cs) W XL (fun j => -b j) with _ | rB
  all_goals first
    | rfl
    | (dsimp only; rw [stateOfS_tr]; exact blockBS_tr O O' hF S y _ _ _ _ _ _ _ _)

lemma fastCore_tr (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n)
    (W : Fin (cs.length - 1) → List (Fin cs.length)) (kk : Fin (cs.length - 1) → ℤ) (b p δ : Fin cs.length → ℤ)
    (cvS : Fin (cs.length - 1) → ℚ) (fuel : ℕ) (U : ℚ) :
    (fastCore A O S y bud cs (tr T Γ) W kk b p δ cvS fuel U).val =
      (fastCore A' O' S y bud cs Γ W kk b p δ cvS fuel U).val.map (Prod.map (tr T) id) := by
  rw [fastCore_eq, fastCore_eq]
  simp only [compRS_tr hF, Costed.val_bind]
  rcases raWS (compRS A' Γ cs) W kk cvS b p δ fuel U with _ | XU
  · rfl
  · simp only [Costed.val_bind, flOfS_tr O O' hF]
    by_cases hfU : (flOfS A' O' S y bud cs Γ W p XU).val = true
    · simp only [hfU, Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind]
      rw [bisectS_congr _ _ (flOfS A O S y bud cs (tr T Γ) W p) (flOfS A' O' S y bud cs Γ W p)
        (flOfS_tr O O' hF S y bud cs Γ W p)]
      rcases (bisectS _ _ (flOfS A' O' S y bud cs Γ W p) _ _ _ _).val with _ | ⟨tL, XL, tR⟩
      · rfl
      · exact tailOfS_tr O O' hF S y _ _ _ _ _ _ _ _ _
    · have hfU' : (flOfS A' O' S y bud cs Γ W p XU).val = false := by simpa using hfU
      simp only [hfU', Bool.not_false, if_true, Costed.val_pure]
      rcases pushW (compRS A' Γ cs) W XU p with _ | r
      · rfl
      · dsimp only
        rw [stateOfS_tr]
        split_ifs <;> rfl

lemma fastBS_tr (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (fastBS A O S y X bud cs (tr T Γ)).val = (fastBS A' O' S y X bud cs Γ).val.map (Prod.map (tr T) id) := by
  unfold fastBS
  simp only [compRS_tr hF, posVS_tr hF, posS_tr hF]
  by_cases hm : 0 < cs.length
  swap
  · simp only [dif_neg hm]; rfl
  simp only [dif_pos hm, Costed.val_bind, flagCS_tr O O' hF]
  by_cases hf0 : (flagCS A' O' S y Γ).val = true
  · simp only [if_pos hf0]; rfl
  simp only [if_neg hf0]
  split_ifs
  all_goals first
    | rfl
    | exact fastCore_tr O O' hF S y _ _ _ _ _ _ _ _ _ _ _

lemma compRunBS_tr (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (compRunBS A O S y X bud cs (tr T Γ)).val = Prod.map (tr T) id (compRunBS A' O' S y X bud cs Γ).val := by
  simp only [compRunBS, Costed.val_bind, simPBS_tr O O' hF, Prod.map_fst, Prod.map_snd, id]
  split_ifs
  · rfl
  · simp only [Costed.val_bind, fastBS_tr O O' hF]
    rcases (fastBS A' O' S y X (simPBS A' O' S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.2 cs
      (simPBS A' O' S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.1).val with _ | ⟨Γ2, used⟩
    · rfl
    · rfl

lemma compOfS_tr (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    compOfS A (tr T Γ) P i = compOfS A' Γ P i := by
  simp only [compOfS, tr_apply, hF.bil]

lemma phase1BS_tr (X : ℕ) (P : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n),
      (phase1BS A O S y X P l bud (tr T Γ)).val = tr T (phase1BS A' O' S y X P l bud Γ).val := by
  intro l
  induction l with
  | nil => intro bud Γ; rfl
  | cons i l ih =>
    intro bud Γ
    simp only [phase1BS, Costed.val_bind, compOfS_tr hF, compRunBS_tr O O' hF, Prod.map_fst, Prod.map_snd, id,
      ih]

/-- **The symmetrizable fueled affine macro commutes with frame changes.** -/
theorem affMacroFS_tr (X : ℕ) (Γ : Fin n → Vec n) (P : Finset (Fin n)) :
    (affMacroFS A O S y X (tr T Γ) P).val = tr T (affMacroFS A' O' S y X Γ P).val := by
  unfold affMacroFS
  split_ifs
  · rfl
  · exact phase1BS_tr O O' hF S y X P (Affine.nodesOf P) (2 ^ X) Γ

end SkewUG

end QuiverMutation
