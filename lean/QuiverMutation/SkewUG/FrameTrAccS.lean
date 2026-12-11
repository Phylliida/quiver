import QuiverMutation.SkewUG.FrameTrS
import QuiverMutation.SkewUG.AccelCS

/-!
# Frame change for the computable symmetrizable ACCEL-R (SKEWAFF5)

Species version of `AccelTransport.lean`. Under `Accel.FrameChange A A' T φ ψ η` and a cap test with
`cap (T ∘ Γ) = cap' Γ`, every piece of `accelCS` commutes with `Γ ↦ T ∘ Γ`:
* the fast rank-2 macro: `lowC_tr`, `mvC_tr`, `loopR2C_tr`, `affSearchC_tr`, `affC_tr`, `r2C_tr`, `thickR2C_tr`;
* REDUCE: `selCS_trR`, `gramCS_tr`, `reduceCS_tr` (with `affMacroFS_tr`);
* the main loop: **`accelCS_tr`**.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {φ ψ : Fin n → ℝ} (O : Oracle φ) (O' : Oracle ψ) {A A' T : Mat n} {η : ℝ}
  (hF : FrameChange A A' T φ ψ η)

include hF

/-! ### The fast rank-2 macro -/

lemma lowC_tr (Γ : Fin n → Vec n) (a b : Fin n) : (lowC A O (tr T Γ) a b).val = (lowC A' O' Γ a b).val := by
  simp only [lowC, Costed.val_bind, Costed.val_pure, tr_apply, copG_tr hF, lin_tr O O' hF, mulVec_sub,
    mulVec_smul]

lemma mvC_tr (Γ : Fin n → Vec n) (a b : Fin n) : (mvC A O (tr T Γ) a b).val = tr T (mvC A' O' Γ a b).val := by
  simp only [mvC, Costed.val_bind, Costed.val_pure, tr_apply, copG_tr hF, ← mulVec_smul, ← mulVec_sub,
    normPosC_tr O O' hF, tr_update]

lemma affSearchC_tr (R : ℕ) (x y w v : Vec n) :
    (affSearchC O R (T *ᵥ x) (T *ᵥ y) (T *ᵥ w) (T *ᵥ v)).val = (affSearchC O' R x y w v).val := by
  unfold affSearchC
  rw [val_floorSearchC, val_floorSearchC]
  congr 1
  funext m
  simp only [Costed.val_bind, Costed.val_pure, lin_tr O O' hF, mulVec_add, mulVec_smul]

lemma affC_tr (R : ℕ) (Γ : Fin n → Vec n) (a b : Fin n) :
    (affC A O R (tr T Γ) a b).val = tr T (affC A' O' R Γ a b).val := by
  simp only [affC, Costed.val_bind, tr_apply, copG_tr hF, ← mulVec_smul, ← mulVec_sub,
    ← mulVec_add, affSearchC_tr O O' hF, ← lin_tr O O' hF]
  split_ifs
  · simp only [Costed.val_pure, tr_update, tr_apply]
  · simp only [Costed.val_bind, Costed.val_pure, normPosC_tr O O' hF, tr_update, tr_apply]

variable {cap cap' : (Fin n → Vec n) → Bool} (hcap : ∀ Γ, cap (tr T Γ) = cap' Γ)

include hcap in
lemma loopR2C_tr (i j : Fin n) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), (loopR2C A O cap i j f (tr T Γ)).val = tr T (loopR2C A' O' cap' i j f Γ).val := by
  intro f
  induction f with
  | zero => intro Γ; rfl
  | succ f ih =>
    intro Γ
    simp only [loopR2C, tr_apply, hF.bil, hcap]
    split_ifs
    · rfl
    · simp only [Costed.val_bind, lowC_tr O O' hF]
      by_cases h1 : (lowC A' O'.toRawO Γ i j).val = true
      · simp only [h1, ↓reduceIte, Costed.val_bind, mvC_tr O O' hF, ih]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Costed.val_bind, lowC_tr O O' hF]
        by_cases h2 : (lowC A' O'.toRawO Γ j i).val = true
        · simp only [h2, ↓reduceIte, Costed.val_bind, mvC_tr O O' hF, ih]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl

include hcap in
lemma r2C_tr (R F : ℕ) (Γ : Fin n → Vec n) (i j : Fin n) :
    (r2C A O cap R F (tr T Γ) i j).val = tr T (r2C A' O' cap' R F Γ i j).val := by
  simp only [r2C, tr_apply, hF.bil, copG_tr hF]
  split_ifs
  · rfl
  · simp only [Costed.val_bind, ← mulVec_smul, ← mulVec_sub, ← lin_tr O O' hF]
    split_ifs
    · exact affC_tr O O' hF R Γ i j
    · exact affC_tr O O' hF R Γ j i
    · rfl
  · exact loopR2C_tr O O' hF hcap i j F Γ

include hcap in
lemma thickR2C_tr (R F : ℕ) (Γ : Fin n → Vec n) (i j : Fin n) :
    (thickR2C A O cap R F (tr T Γ) i j).val = (thickR2C A' O' cap' R F Γ i j).val := by
  simp only [thickR2C, Costed.val_bind, Costed.val_pure, r2C_tr O O' hF hcap, tr_apply, quad_tr O O' hF]

/-! ### REDUCE -/

lemma selCS_trR (I : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    selCS A I y (tr T Γ) = selCS A' I y Γ := by
  simp only [selCS, posS_tr hF]

lemma gramCS_tr (Γ : Fin n → Vec n) (S : Finset (Fin n)) : gramCS A (tr T Γ) S = gramCS A' Γ S := by
  funext σ τ; simp only [gramCS, tr_apply, copG_tr hF]

include hcap in
lemma reduceCS_tr (X : ℕ) (S : Finset (Fin n)) (y : Fin n) :
    ∀ (b : ℕ) (P : Finset (Fin n)) (Γ : Fin n → Vec n) (k : ℕ),
      (reduceCS A O X cap S y b P (tr T Γ) k).val =
        (reduceCS A' O' X cap' S y b P Γ k).val.map (Prod.map (tr T) id) := by
  intro b
  induction b with
  | zero => intro P Γ k; rfl
  | succ b ih =>
    intro P Γ k
    simp only [reduceCS, hcap]
    split_ifs
    · rfl
    · simp only [Costed.val_bind, tposCS_tr O O' hF, selCS_trR hF]
      split_ifs
      · rfl
      · rcases selCS A' S y Γ with _ | i
        · rfl
        · simp only [Costed.val_bind, fireAtS_tr hF, gramCS_tr hF]
          split_ifs
          · simp only [Costed.val_bind, affMacroFS_tr O O' hF, ih]
          · exact ih _ _ _

/-! ### The main loop -/

include hcap in
lemma thickPairCS_tr (R F : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) (p : Fin n × Fin n) :
    (thickPairCS A O cap R F I (tr T Γ) p).val = (thickPairCS A' O' cap' R F I Γ p).val := by
  simp only [thickPairCS, tr_apply, hF.bil]
  split_ifs
  · simp only [Costed.val_bind, thickR2C_tr O O' hF hcap]
  · rfl

include hcap in
lemma findThickCS_tr (R F : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (findThickCS A O cap R F I (tr T Γ)).val = (findThickCS A' O' cap' R F I Γ).val :=
  findC_congr _ _ _ (thickPairCS_tr O O' hF hcap R F I Γ)

include hcap in
/-- **The symmetrizable main loop commutes with the frame change.** Run in the input frame from `Γ`, it returns
`Γ'` with `b` budget left exactly when the run in the seed frame from `T ∘ Γ` returns `T ∘ Γ'` with `b` left. -/
theorem accelCS_tr (X R F Ub : ℕ) (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (accelCS A O X cap R F Ub budget I (tr T Γ)).val.map Subtype.val =
      (accelCS A' O' X cap' R F Ub budget I Γ).val.map (fun p => (tr T p.1.1, p.1.2)) := by
  induction budget using Nat.strong_induction_on generalizing I Γ with
  | _ b ihb =>
  induction hI : I.card using Nat.strong_induction_on generalizing I Γ with
  | _ m ihI =>
  rw [accelCS.eq_1, accelCS.eq_1]
  simp only [tr_apply, hF.bil, hcap]
  split_ifs with h0 hb hc <;> try rfl
  · simp only [Costed.val_bind, findThickCS_tr O O' hF hcap]
    rcases (findThickCS A' O'.toRawO cap' R F I Γ).val with _ | ⟨i, j⟩
    · simp only [Costed.val_bind, topC_tr O O' hF]
      rcases (topC O'.toRawO I Γ).val with _ | y
      · rfl
      · dsimp only
        split_ifs with hy
        · have h1 := ihI (I.erase y).card (by rw [← hI]; exact Finset.card_erase_lt_of_mem hy) (I.erase y) Γ rfl
          simp only [Costed.val_bind]
          rcases hr1 : (accelCS A' O'.toRawO X cap' R F Ub b (I.erase y) Γ).val with _ | ⟨⟨Γ1, b1⟩, hb1⟩
          · rw [hr1, Option.map_none, Option.map_eq_none_iff] at h1
            rw [h1]; rfl
          · rw [hr1, Option.map_some, Option.map_eq_some_iff] at h1
            obtain ⟨⟨⟨Γq, bq⟩, hbq⟩, hq, hq'⟩ := h1
            simp only [Prod.mk.injEq] at hq'
            obtain ⟨hq1, hq2⟩ := hq'
            subst Γq bq
            rw [hq]
            dsimp only
            simp only [Costed.val_bind, reduceCS_tr O O' hF hcap]
            rcases (reduceCS A' O'.toRawO X cap' (I.erase y) y (Ub + 1) ∅ Γ1 0).val with _ | ⟨Γ2, k⟩
            · rfl
            · dsimp only [Option.map_some, Prod.map, id]
              split_ifs with hk
              · simp only [Costed.val_bind, Costed.val_pure, Option.map_map]
                exact ihb (b1 - k - 1) (by simp at hb1; omega) I Γ2
              · rfl
        · rfl
    · simp only [Costed.val_bind, Costed.val_pure, Option.map_map, r2C_tr O O' hF hcap]
      exact ihb (b - 1) (by omega) I _

end QuiverMutation.SkewUG.AccS
