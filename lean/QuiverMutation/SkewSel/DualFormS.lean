import QuiverMutation.SkewSel.DualityS
import QuiverMutation.SkewSel.InversionsS
import QuiverMutation.SkewP.Final
import QuiverMutation.SkewSel.CertificateS

/-! # Ordered bases and sign inequalities for the normalized Euler dual -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

lemma eq_of_det_mul_eqS {A M N : Mat n} (hA : A.det ≠ 0) (he : A * M = A * N) : M = N := by
  apply sub_eq_zero.mp
  apply ST.eq_zero_of_det_mul hA
  rw [Matrix.mul_sub, he, sub_self]

lemma eq_of_mul_det_eqS {A M N : Mat n} (hA : A.det ≠ 0) (he : M * A = N * A) : M = N := by
  have ht := congrArg Matrix.transpose he
  simp only [transpose_mul] at ht
  exact transpose_injective (eq_of_det_mul_eqS (by rwa [det_transpose]) ht)

lemma colMat_mulVec_simpleS (M : Mat n) : colMat (fun a => M *ᵥ simple a) = M := by
  ext i j
  simp [colMat, simple]

/-- The normalized right and left Euler duals in an order with the companion Gram identity. -/
theorem dvec_eq_cmat_gramS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n))
    (σ : Equiv.Perm (Fin n))
    (hgram : ∀ a b, bil (companionS d B0) ((seedOf B0 ks).cvec (σ a)) ((seedOf B0 ks).cvec (σ b)) =
      companionAtS d (seedOf B0 ks).B σ a b) :
    let Q := relabel σ (seedOf B0 ks).B
    let C := colMat fun a => (seedOf B0 ks).cvec (σ a)
    (colMat fun a => dvecS B0 ks (σ a)) = C * (companionInv (dualExchangeS Q))ᵀ ∧
      (colMat fun a => -(coxeter B0 *ᵥ dvecS B0 ks (σ a))) = C * companionInv Q := by
  dsimp only
  let Q := relabel σ (seedOf B0 ks).B
  let e := d ∘ σ
  let U := companionS d B0
  let C := colMat fun a => (seedOf B0 ks).cvec (σ a)
  let L := colMat fun a => dvecS B0 ks (σ a)
  have hs : IsSymz d (seedOf B0 ks).B := by rw [seedOf_B]; exact h.mutateSeq ks
  have hQ : IsSymz e Q := isSymz_relabel hs σ
  have hG : Cᵀ * U * C = companionS e Q := by
    ext a b
    exact (transpose_colMat_mul_mul_colMat_apply _ _ _ a b).trans (hgram a b)
  have hC : C.det ≠ 0 := by
    intro hn
    have hp := det_companionS_ne_zero hQ
    rw [← hG, det_mul, hn, mul_zero] at hp
    exact hp rfl
  have hD : Lᵀ * U * C = diagonal e := by
    ext a b
    rw [transpose_colMat_mul_mul_colMat_apply, bil_dvec_cvecS h]
    by_cases hab : a = b
    · subst b
      simp [e]
    · rw [diagonal_apply_ne _ (σ.injective.ne hab), diagonal_apply_ne _ hab]
  have hU : U.det ≠ 0 := det_companionS_ne_zero h
  constructor
  · apply transpose_injective
    apply eq_of_mul_det_eqS (A := U * C) (by rw [det_mul]; exact mul_ne_zero hU hC)
    change Lᵀ * (U * C) = (C * (companionInv (dualExchangeS Q))ᵀ)ᵀ * (U * C)
    rw [← Matrix.mul_assoc Lᵀ, hD, transpose_mul, transpose_transpose]
    symm
    calc
      _ = companionInv (dualExchangeS Q) * (Cᵀ * U * C) := by simp only [Matrix.mul_assoc]
      _ = diagonal e := by
        rw [hG, companionS_eq_diagonal_mul, ← companion_dual_mul_diagonalS hQ,
          ← Matrix.mul_assoc, companionInv_mul, Matrix.one_mul]
  · have hE : (colMat fun a => -(coxeter B0 *ᵥ dvecS B0 ks (σ a))) = -(coxeter B0 * L) := by
      ext j a
      simp [L, colMat, mulVec, dotProduct, mul_apply]
    rw [hE]
    apply eq_of_det_mul_eqS (A := Cᵀ * U) (by rw [det_mul, det_transpose]; exact mul_ne_zero hC hU)
    have hDt := congrArg Matrix.transpose hD
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at hDt
    calc
      (Cᵀ * U) * -(coxeter B0 * L) = Cᵀ * (-(U * coxeter B0) * L) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = diagonal e := by
        rw [companionS_mul_coxeter h hup, neg_neg]
        exact hDt
      _ = (Cᵀ * U) * (C * companionInv Q) := by
        rw [← Matrix.mul_assoc, hG, companionS_eq_diagonal_mul, Matrix.mul_assoc,
          mul_eq_one_comm.1 (companionInv_mul Q), Matrix.mul_one]

lemma dvec_nonpos_and_leftDual_nonnegS (h : IsSymz d B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    (Nonpos ((seedOf B0 ks).cvec a) → Nonpos (dvecS B0 ks a)) ∧
      (Nonneg ((seedOf B0 ks).cvec a) → Nonneg (-(coxeter B0 *ᵥ dvecS B0 ks a))) := by
  let t := seedOf B0 ks
  obtain ⟨σ, hG, hst, -, hpos, -⟩ := seedOrderS h hup ks
  obtain ⟨b, rfl⟩ := σ.surjective a
  let Q := relabel σ t.B
  let e := d ∘ σ
  have hs : IsSymz d t.B := by
    rw [show t.B = mutateSeq ks B0 from seedOf_B _ _]
    exact h.mutateSeq ks
  have hQ : IsSymz e Q := isSymz_relabel hs σ
  let c := fun a => t.cvec (σ a)
  have hneg (a b : Fin n) (hab : a ≤ b) (ha : Nonpos (c a)) : Nonpos (c b) := by
    rcases hab.lt_or_eq with hh | rfl
    · rcases cvec_signCoherentS h hup ks (σ b) with hp | hn
      · exact (hpos a b hh ⟨ha, hp⟩).elim
      · exact hn
    · exact ha
  have hpos' (a b : Fin n) (hab : a ≤ b) (hb : Nonneg (c b)) : Nonneg (c a) := by
    rcases hab.lt_or_eq with hh | rfl
    · rcases cvec_signCoherentS h hup ks (σ a) with hp | hn
      · exact hp
      · exact (hpos a b hh ⟨hn, hb⟩).elim
    · exact hb
  have hroots (a : Fin n) : IsRealRoot (cartan B0) (c a) :=
    ((speyerThomasS_onlyIf h hup t.cvec) ⟨ks, 1, fun _ => rfl⟩).1 (σ a)
  have hcone (a b : Fin n) (hab : a < b) (hs : SameSign (c a) (c b)) :
      companion Q a b ≤ 0 ∧ companion (dualExchangeS Q) a b ≤ 0 := by
    have ht : companionS e Q a b ≤ 0 := by
      apply (hst a b hab).1
      change (if Nonneg (c a) then (1 : ℤ) else -1) = (if Nonneg (c b) then 1 else -1)
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp [ha, hb]
      · have hna : ¬ Nonneg (c a) := fun hp => (realRoot_nonneg_xorS h (hroots a)).2 ⟨hp, ha⟩
        have hnb : ¬ Nonneg (c b) := fun hp => (realRoot_nonneg_xorS h (hroots b)).2 ⟨hp, hb⟩
        simp only [if_neg hna, if_neg hnb]
    have ht₁ : e a * companion Q a b ≤ 0 := by
      rw [companionS_eq_diagonal_mul, diagonal_mul] at ht
      exact ht
    have ht₂ : companion (dualExchangeS Q) a b * e b ≤ 0 := by
      have hh := congrFun (congrFun (companion_dual_mul_diagonalS hQ) a) b
      rw [mul_diagonal, diagonal_mul] at hh
      rwa [← hh] at ht₁
    exact ⟨nonpos_of_mul_nonpos_right ht₁ (hQ.pos a), nonpos_of_mul_nonpos_left ht₂ (hQ.pos b)⟩
  obtain ⟨hD, hE⟩ := dvec_eq_cmat_gramS h hup ks σ hG
  constructor
  · intro hb i
    have hf := congrFun (congrFun hD i) b
    change dvecS B0 ks (σ b) i = ∑ a, c a i * companionInv (dualExchangeS Q) b a at hf
    rw [hf]
    refine Finset.sum_nonpos fun a _ => ?_
    by_cases ha : a < b
    · rw [companionInv_lower _ ha, mul_zero]
    · have hba := le_of_not_gt ha
      refine mul_nonpos_of_nonpos_of_nonneg (hneg b a hba hb i) ?_
      exact unitri_block_inv_nonneg (companion_isUnitri _) (mul_eq_one_comm.1 (companionInv_mul _)) b a
        (fun l r hl hr _ => (hcone l r hr (Or.inr ⟨hneg b l hl hb, hneg b r (hl.trans hr.le) hb⟩)).2)
  · intro hb i
    have hf := congrFun (congrFun hE i) b
    change (-(coxeter B0 *ᵥ dvecS B0 ks (σ b))) i = ∑ a, c a i * companionInv Q a b at hf
    rw [hf]
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : b < a
    · rw [companionInv_lower _ ha, mul_zero]
    · have hab := le_of_not_gt ha
      refine mul_nonneg (hpos' a b hab hb i) ?_
      exact unitri_block_inv_nonneg (companion_isUnitri _) (mul_eq_one_comm.1 (companionInv_mul _)) a b
        (fun l r _ hr hrb => (hcone l r hr (Or.inl ⟨hpos' l b (hr.le.trans hrb) hb, hpos' r b hrb hb⟩)).1)

end QuiverMutation.SkewSel
