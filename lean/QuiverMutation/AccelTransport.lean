import QuiverMutation.AccelLoop

/-!
# FrameChange change for the computable ACCEL-R

The algorithm computes in the *input frame*: the pairing `A'` (the Gram matrix `U + Uᵀ` of the companion) and the
functional `φ'` (`ψ = sλ₊ + s⁻¹λ₋`). The proofs work in the frame of an acyclic seed: the pairing `A = cartan Q`
and the functional `φ = φ_u`. An integer matrix `L` with `Lᵀ A L = A'` and `φ' = η · φ ∘ L` (`η > 0`) carries one
frame to the other (`FrameChange`), and every piece of the computable loop commutes with `Γ ↦ L ∘ Γ` (`tr L Γ`):
* the oracle answers (`lin_tr`, `quad_tr`), the comparison, the Euclidean quotient, the macro-move and the thick
  test;
* the pairings, firings, T-test and PSD test of REDUCE (`reduceC_tr`);
* the main loop (`accelC_tr`), given the same for the cap test and the affine macro.

No inverse of `L` is needed.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace Accel

/-- A state carried along `L`. -/
def tr (L : Mat n) (Γ : Fin n → Vec n) : Fin n → Vec n := fun i => L *ᵥ Γ i

@[simp] lemma tr_apply (L : Mat n) (Γ : Fin n → Vec n) (i : Fin n) : tr L Γ i = L *ᵥ Γ i := rfl

lemma tr_update (L : Mat n) (Γ : Fin n → Vec n) (i : Fin n) (v : Vec n) :
    tr L (Function.update Γ i v) = Function.update (tr L Γ) i (L *ᵥ v) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma bil_mulVec (A L : Mat n) (x y : Vec n) : bil A (L *ᵥ x) (L *ᵥ y) = bil (Lᵀ * A * L) x y := by
  simp only [bil, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `L` carries the frame `(A', φ')` to the frame `(A, φ)`. -/
structure FrameChange (A A' L : Mat n) (φ φ' : Fin n → ℝ) (η : ℝ) : Prop where
  gram : Lᵀ * A * L = A'
  pos : 0 < η
  fn : ∀ v, ev φ' v = η * ev φ (L *ᵥ v)

variable {φ φ' : Fin n → ℝ} (O : Oracle φ) (O' : Oracle φ') {A A' L : Mat n} {η : ℝ}
  (hF : FrameChange A A' L φ φ' η)

include hF

lemma FrameChange.bil (x y : Vec n) : bil A (L *ᵥ x) (L *ᵥ y) = bil A' x y := by
  rw [bil_mulVec, hF.gram]

/-! ### The primitives -/

lemma lin_tr (v : Vec n) : (O'.lin v).val = (O.lin (L *ᵥ v)).val := by
  rw [O'.lin_spec, O.lin_spec, hF.fn, sign_mul, sign_pos hF.pos, one_mul]

lemma quad_tr (x y a b : Vec n) :
    (O'.quad x y a b).val = (O.quad (L *ᵥ x) (L *ᵥ y) (L *ᵥ a) (L *ᵥ b)).val := by
  rw [O'.quad_spec, O.quad_spec, hF.fn, hF.fn, hF.fn, hF.fn]
  have : η * ev φ (L *ᵥ x) * (η * ev φ (L *ᵥ y)) - 2 * (η * ev φ (L *ᵥ a) * (η * ev φ (L *ᵥ b))) =
      (η * η) * (ev φ (L *ᵥ x) * ev φ (L *ᵥ y) - 2 * (ev φ (L *ᵥ a) * ev φ (L *ᵥ b))) := by ring
  rw [this, sign_mul, sign_pos (mul_pos hF.pos hF.pos), one_mul]

lemma normPosC_tr (v : Vec n) : (normPosC O (L *ᵥ v)).val = L *ᵥ (normPosC O' v).val := by
  simp only [normPosC, Costed.val_bind, Costed.val_pure, lin_tr O O' hF v]
  split_ifs <;> simp [mulVec_neg]

lemma ltC_tr (x y : Vec n) : (ltC O (L *ᵥ x) (L *ᵥ y)).val = (ltC O' x y).val := by
  simp only [ltC, Costed.val_bind, Costed.val_pure, lin_tr O O' hF, mulVec_sub]

lemma divKC_tr (E : ℕ) (x y : Vec n) : (divKC O E (L *ᵥ x) (L *ᵥ y)).val = (divKC O' E x y).val := by
  unfold divKC
  rw [val_floorSearchC, val_floorSearchC]
  congr 1
  funext b
  simp only [Costed.val_bind, Costed.val_pure, lin_tr O O' hF, mulVec_sub, mulVec_smul]

lemma macroNewC_tr (E : ℕ) (x y : Vec n) :
    (macroNewC O A E (L *ᵥ x) (L *ᵥ y)).val = Prod.map (L *ᵥ ·) (L *ᵥ ·) (macroNewC O' A' E x y).val := by
  simp only [macroNewC, Costed.val_bind, hF.bil, lin_tr O O' hF, mulVec_sub, mulVec_smul]
  split_ifs with h
  · simp only [Costed.val_bind, Costed.val_pure, divKC_tr O O' hF, mulVec_sub, mulVec_smul, Prod.map]
  · simp only [Costed.val_bind, Costed.val_pure, ← normPosC_tr O O' hF, mulVec_sub, mulVec_smul, Prod.map]

lemma thickC_tr (E : ℕ) (x y : Vec n) : (thickC O A E (L *ᵥ x) (L *ᵥ y)).val = (thickC O' A' E x y).val := by
  simp only [thickC, Costed.val_bind, Costed.val_pure, macroNewC_tr O O' hF, quad_tr O O' hF, Prod.map_fst,
    Prod.map_snd]

/-! ### REDUCE -/

lemma posR_tr (Γ : Fin n → Vec n) (y σ : Fin n) : posR A (tr L Γ) y σ = posR A' Γ y σ := by
  simp only [posR, tr_apply, hF.bil]

lemma gramR_tr (Γ : Fin n → Vec n) (S : Finset (Fin n)) : gramR A (tr L Γ) S = gramR A' Γ S := by
  funext σ τ; simp only [gramR, tr_apply, hF.bil]

lemma tposC_tr (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (tposC O A S y (tr L Γ)).val = (tposC O' A' S y Γ).val := by
  simp only [tposC, Costed.val_bind, posR_tr hF]
  split_ifs
  · rfl
  · rw [val_anyC, val_anyC]
    congr 1
    funext σ
    simp only [Costed.val_bind, Costed.val_pure, lin_tr O O' hF, mulVec_sub, mulVec_smul, tr_apply]

lemma selC_tr (T : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : selC A T y (tr L Γ) = selC A' T y Γ := by
  simp only [selC, posR_tr hF]

lemma fireAt_tr (Γ : Fin n → Vec n) (y σ : Fin n) : fireAt A (tr L Γ) y σ = tr L (fireAt A' Γ y σ) := by
  simp only [fireAt, tr_update, posR_tr hF, tr_apply, mulVec_sub, mulVec_smul]

variable {affM affM' : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
  (haff : ∀ Γ P, (affM (tr L Γ) P).val = tr L (affM' Γ P).val)
  {cap cap' : (Fin n → Vec n) → Bool} (hcap : ∀ Γ, cap (tr L Γ) = cap' Γ)

include hcap in
lemma simBlock_tr (S P : Finset (Fin n)) (y : Fin n) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n),
      (simBlock O A cap S P y f (tr L Γ)).val = Prod.map (tr L) id (simBlock O' A' cap' S P y f Γ).val := by
  intro f
  induction f with
  | zero => intro Γ; simp [simBlock, hcap]
  | succ f ih =>
    intro Γ
    simp only [simBlock, hcap]
    split_ifs
    · rfl
    · simp only [Costed.val_bind, tposC_tr O O' hF, selC_tr hF]
      split_ifs
      · rfl
      · rcases selC A' P y Γ with _ | σ
        · rfl
        · simp only [Costed.val_bind, fireAt_tr hF, ih]

include haff hcap in
lemma reduceC_tr (S : Finset (Fin n)) (y : Fin n) :
    ∀ (b : ℕ) (P : Finset (Fin n)) (Γ : Fin n → Vec n) (k : ℕ),
      (reduceC O A affM cap S y b P (tr L Γ) k).val =
        (reduceC O' A' affM' cap' S y b P Γ k).val.map (Prod.map (tr L) id) := by
  intro b
  induction b with
  | zero => intro P Γ k; rfl
  | succ b ih =>
    intro P Γ k
    simp only [reduceC, hcap]
    split_ifs
    · rfl
    · simp only [Costed.val_bind, tposC_tr O O' hF, selC_tr hF]
      split_ifs
      · rfl
      · rcases selC A' S y Γ with _ | i
        · rfl
        · simp only [Costed.val_bind, fireAt_tr hF, gramR_tr hF]
          split_ifs
          · simp only [Costed.val_bind, simBlock_tr O O' hF hcap]
            rcases (simBlock O'.toRawO A' cap' S (insert i P) y ((S.card + 1) ^ 3 + 1) (fireAt A' Γ y i)).val
              with ⟨Γ2, d⟩
            cases d
            · simp only [Prod.map, id, Bool.false_eq_true, if_false, Costed.val_bind, haff, ih]
            · simp only [Prod.map, id, if_true, Costed.val_bind, Costed.val_pure, ih]
          · exact ih _ _ _

/-! ### The main loop -/

omit hF in
lemma findC_congr {α : Type} (l : List α) (p q : α → Costed Bool) (h : ∀ a, (p a).val = (q a).val) :
    (findC l p).val = (findC l q).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [findC, Costed.val_bind, h a]
    split_ifs
    · rfl
    · exact ih

omit hF in
lemma foldl_val_congr {α β : Type} (F F' : Costed β → α → Costed β)
    (hFF : ∀ acc acc' a, acc.val = acc'.val → (F acc a).val = (F' acc' a).val) :
    ∀ (l : List α) (acc acc' : Costed β), acc.val = acc'.val → (l.foldl F acc).val = (l.foldl F' acc').val
  | [], _, _, h => h
  | a :: l, acc, acc', h => foldl_val_congr F F' hFF l _ _ (hFF acc acc' a h)

lemma thickPairC_tr (E : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) (p : Fin n × Fin n) :
    (thickPairC O A E I (tr L Γ) p).val = (thickPairC O' A' E I Γ p).val := by
  simp only [thickPairC, tr_apply, hF.bil]
  split_ifs
  · simp only [Costed.val_bind, ltC_tr O O' hF]
    split_ifs
    · exact thickC_tr O O' hF E _ _
    · rfl
  · rfl

lemma findThickC_tr (E : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (findThickC O A E I (tr L Γ)).val = (findThickC O' A' E I Γ).val :=
  findC_congr _ _ _ (thickPairC_tr O O' hF E I Γ)

lemma topC_tr (I : Finset (Fin n)) (Γ : Fin n → Vec n) : (topC O I (tr L Γ)).val = (topC O' I Γ).val := by
  unfold topC
  refine foldl_val_congr _ _ (fun acc acc' j h => ?_) _ _ _ rfl
  simp only [Costed.val_bind, h]
  rcases acc'.val with _ | y
  · rfl
  · simp only [Costed.val_bind, Costed.val_pure, tr_apply, ltC_tr O O' hF]

include hcap in
/-- **The main loop commutes with the frame change.** Run in the input frame from `Γ`, it returns `Γ'` with
`b` budget left exactly when the run in the seed frame from `L ∘ Γ` returns `L ∘ Γ'` with `b` left. -/
theorem accelC_tr {affA affA' : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
    (haffA : ∀ S y Γ P, (affA S y (tr L Γ) P).val = tr L (affA' S y Γ P).val)
    (E Ub : ℕ) (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (accelC O A affA cap E Ub budget I (tr L Γ)).val.map Subtype.val =
      (accelC O' A' affA' cap' E Ub budget I Γ).val.map (fun p => (tr L p.1.1, p.1.2)) := by
  induction budget using Nat.strong_induction_on generalizing I Γ with
  | _ b ihb =>
  induction hI : I.card using Nat.strong_induction_on generalizing I Γ with
  | _ m ihI =>
  rw [accelC.eq_1, accelC.eq_1]
  simp only [tr_apply, hF.bil, hcap]
  split_ifs with h0 hb hc <;> try rfl
  · simp only [Costed.val_bind, findThickC_tr O O' hF]
    rcases (findThickC O'.toRawO A' E I Γ).val with _ | ⟨i, j⟩
    · simp only [Costed.val_bind, topC_tr O O' hF]
      rcases (topC O'.toRawO I Γ).val with _ | y
      · rfl
      · dsimp only
        split_ifs with hy
        · have h1 := ihI (I.erase y).card (by rw [← hI]; exact Finset.card_erase_lt_of_mem hy) (I.erase y) Γ rfl
          simp only [Costed.val_bind]
          rcases hr1 : (accelC O'.toRawO A' affA' cap' E Ub b (I.erase y) Γ).val with _ | ⟨⟨Γ1, b1⟩, hb1⟩
          · rw [hr1, Option.map_none, Option.map_eq_none_iff] at h1
            rw [h1]; rfl
          · rw [hr1, Option.map_some, Option.map_eq_some_iff] at h1
            obtain ⟨⟨⟨Γq, bq⟩, hbq⟩, hq, hq'⟩ := h1
            simp only [Prod.mk.injEq] at hq'
            obtain ⟨hq1, hq2⟩ := hq'
            subst Γq bq
            rw [hq]
            dsimp only
            simp only [Costed.val_bind, reduceC_tr O O' hF (haffA (I.erase y) y) hcap]
            rcases (reduceC O'.toRawO A' (affA' (I.erase y) y) cap' (I.erase y) y (Ub + 1) ∅ Γ1 0).val with _ | ⟨Γ2, k⟩
            · rfl
            · dsimp only [Option.map_some, Prod.map, id]
              split_ifs with hk
              · simp only [Costed.val_bind, Costed.val_pure, Option.map_map]
                exact ihb (b1 - k - 1) (by simp at hb1; omega) I Γ2
              · rfl
        · rfl
    · simp only [Costed.val_bind, Costed.val_pure, Option.map_map, macroNewC_tr O O' hF, Prod.map_fst,
        Prod.map_snd, ← tr_update]
      exact ihb (b - 1) (by omega) I _

/-! ### The opposite functional -/

omit hF in
lemma ev_neg_fun (φ : Fin n → ℝ) (v : Vec n) : ev (-φ) v = -ev φ v := by
  simp [ev, Finset.sum_neg_distrib]

/-- The raw oracle with the linear answers negated, at the same cost. -/
def RawO.neg (O : RawO n) : RawO n where
  lin v := ⟨-(O.lin v).val, (O.lin v).cost⟩
  quad x y a b := O.quad x y a b

/-- The oracle of `−φ` from an oracle of `φ`, at the same cost. -/
def Oracle.neg {φ : Fin n → ℝ} (O : Oracle φ) : Oracle (-φ) where
  lin v := ⟨-(O.lin v).val, (O.lin v).cost⟩
  quad x y a b := O.quad x y a b
  lin_spec v := by simp only [O.lin_spec, ev_neg_fun, Left.sign_neg]
  quad_spec x y a b := by rw [O.quad_spec]; simp only [ev_neg_fun]; ring_nf

omit hF in
/-- The raw part of `Oracle.neg` is `RawO.neg`. -/
lemma Oracle.neg_toRawO {φ : Fin n → ℝ} (O : Oracle φ) : (Oracle.neg O).toRawO = RawO.neg O.toRawO := rfl

end Accel

end QuiverMutation
