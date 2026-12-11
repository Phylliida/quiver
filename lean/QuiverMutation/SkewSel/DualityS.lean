import QuiverMutation.SkewSel.CoxeterS
import QuiverMutation.SignCohSym.Facet
import QuiverMutation.Comb.DualSign

/-! # Tropical and Euler duality for skew-symmetrizable seeds -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.FK

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- Integral reciprocal weights for the exchange matrix with interchanged valuations. -/
def dualWeightsS (d : Fin n → ℤ) (i : Fin n) : ℤ := ∏ j ∈ Finset.univ.erase i, d j

lemma dualWeights_mulS (d : Fin n → ℤ) (i : Fin n) :
    dualWeightsS d i * d i = ∏ j, d j := by
  rw [dualWeightsS, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

lemma dualExchange_isSymzS (h : IsSymz d B) : IsSymz (dualWeightsS d) (dualExchangeS B) := by
  refine ⟨fun i => Finset.prod_pos (fun j _ => h.pos j), fun i j => ?_⟩
  change dualWeightsS d i * (-B j i) = -(dualWeightsS d j * (-B i j))
  apply mul_left_cancel₀ (mul_pos (h.pos i) (h.pos j)).ne'
  calc
    (d i * d j) * (dualWeightsS d i * (-B j i)) = (∏ k, d k) * (-(d j * B j i)) := by
      rw [← dualWeights_mulS d i]
      ring
    _ = (∏ k, d k) * (d i * B i j) := by rw [← h.2 i j]
    _ = (d i * d j) * -(dualWeightsS d j * (-B i j)) := by
      rw [← dualWeights_mulS d j]
      ring

lemma dualExchange_mutateS (k : Fin n) (B : Mat n) :
    dualExchangeS (mutate k B) = mutate k (dualExchangeS B) := by
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [dualExchangeS, mutate, hi, hj] <;> ring

lemma dualExchange_mutateSeqS (q : List (Fin n)) (B : Mat n) :
    dualExchangeS (mutateSeq q B) = mutateSeq q (dualExchangeS B) := by
  induction q generalizing B with
  | nil => rfl
  | cons k q ih => rw [mutateSeq_cons, ih, dualExchange_mutateS, mutateSeq_cons]

/-- Opposite-end `c`-matrix duality and the initial-vertex mutation formula. -/
theorem nzDualS (h : IsSymz d B) (q : List (Fin n)) :
    (seedOf B q).C * oppC B q = 1 ∧
      ∀ k, (seedOf (mutate k B) (k :: q)).C = leftE (sgnCol (oppC B q) k) k B * (seedOf B q).C :=
  nz_len_ofS (facet_mainS q.length).1 q.length le_rfl B h q rfl

lemma oppC_transportedSignS (h : IsSymz d B) (q : List (Fin n)) (k : Fin n) :
    (∀ i, 0 ≤ oppC B q i k) ∨ ∀ i, oppC B q i k ≤ 0 :=
  oppC_sc_ofS (facet_mainS q.length).1 h (by rfl) k

lemma det_cmat_isUnitS (h : IsSymz d B) (q : List (Fin n)) : IsUnit (seedOf B q).C.det := by
  have he := congrArg det (nzDualS h q).1
  rw [det_mul, det_one] at he
  exact IsUnit.of_mul_eq_one _ he

lemma rowE_dual_mul_diagonalS (h : IsSymz d B) (s : ℤ) (k : Fin n) :
    (1 + rowE s k (dualExchangeS B)) * diagonal d = diagonal d * (1 + rowE s k B) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      simp [rowE]
    · simp only [add_apply, one_apply, hj, Ne.symm hj, if_false, add_zero, zero_add, rowE, if_true]
      rw [mul_comm _ (d j), mul_pos_eq (h.pos j), mul_pos_eq (h.pos k)]
      congr 1
      have he : d j * dualExchangeS B k j = d k * B k j := by
        change d j * (-B j k) = _
        rw [mul_neg, h.2 k j]
      linear_combination s * he
  · by_cases hij : i = j
    · subst j
      simp [rowE, hi]
    · simp [rowE, hi, hij]

/-- The principal-coefficient matrices of dual exchange data are intertwined by the diagonal. -/
theorem cmat_dual_mul_diagonalS (h : IsSymz d B) (q : List (Fin n)) :
    (seedOf (dualExchangeS B) q).C * diagonal d = diagonal d * (seedOf B q).C := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q k ih =>
    let t := seedOf B q
    let u := seedOf (dualExchangeS B) q
    have hB : u.B = dualExchangeS t.B := by
      simp [u, t, ← dualExchange_mutateSeqS]
    have hsym : IsSymz d t.B := by rw [show t.B = mutateSeq q B from seedOf_B _ _]; exact h.mutateSeq q
    have he (i : Fin n) : u.C i k * d k = d i * t.C i k := by
      have he := congrFun (congrFun ih i) k
      rwa [mul_diagonal, diagonal_mul] at he
    have hn : (∀ i, 0 ≤ u.C i k) ↔ ∀ i, 0 ≤ t.C i k := by
      constructor <;> intro hg i
      · apply nonneg_of_mul_nonneg_right _ (h.pos i)
        rw [← he i]
        exact mul_nonneg (hg i) (h.pos k).le
      · apply nonneg_of_mul_nonneg_left _ (h.pos k)
        rw [he i]
        exact mul_nonneg (h.pos i).le (hg i)
    have hs : sgnCol u.C k = sgnCol t.C k := by simp only [sgnCol, hn]
    have hcoh := cvec_signCoherent_of_isSymz h.1 h.2 q k
    have hcoh' := cvec_signCoherent_of_isSymz (dualExchange_isSymzS h).1 (dualExchange_isSymzS h).2 q k
    obtain ⟨hts, hts'⟩ := sgnCol_spec hcoh
    obtain ⟨hus, hus'⟩ := sgnCol_spec hcoh'
    rw [seedOf_append_singleton, seedOf_append_singleton, mutate_C_eq_mul u k hus hus',
      mutate_C_eq_mul t k hts hts', hs, hB, Matrix.mul_assoc,
      rowE_dual_mul_diagonalS hsym, ← Matrix.mul_assoc u.C, ih, Matrix.mul_assoc]

/-- The Euler-dual basis normalized so that the pairing with a seed column uses its vertex weight. -/
def dualBasisS (B : Mat n) (q : List (Fin n)) : Mat n :=
  (companionInv (dualExchangeS B))ᵀ * (oppC (dualExchangeS B) q)ᵀ

def dvecS (B : Mat n) (q : List (Fin n)) (a : Fin n) : Vec n := dualBasisS B q *ᵥ simple a

theorem dualBasis_specS (h : IsSymz d B) (q : List (Fin n)) :
    (dualBasisS B q)ᵀ * companionS d B * (seedOf B q).C = diagonal d := by
  rw [dualBasisS, transpose_mul, transpose_transpose, transpose_transpose,
    companionS_eq_diagonal_mul, ← companion_dual_mul_diagonalS h]
  calc
    _ = oppC (dualExchangeS B) q * (companionInv (dualExchangeS B) * companion (dualExchangeS B)) *
        (diagonal d * (seedOf B q).C) := by simp only [Matrix.mul_assoc]
    _ = diagonal d := by
      rw [companionInv_mul, Matrix.mul_one, ← cmat_dual_mul_diagonalS h,
        ← Matrix.mul_assoc, mul_eq_one_comm.1 (nzDualS (dualExchange_isSymzS h) q).1, Matrix.one_mul]

/-- The weighted Euler dual gives the Kronecker pairing scaled by the vertex weight. -/
lemma bil_dvec_cvecS (h : IsSymz d B) (q : List (Fin n)) (a b : Fin n) :
    bil (companionS d B) (dvecS B q a) ((seedOf B q).cvec b) = diagonal d a b := by
  have hL : colMat (fun i => dvecS B q i) = dualBasisS B q := by
    ext i j
    simp [dvecS, colMat, simple]
  have hC : colMat (seedOf B q).cvec = (seedOf B q).C := (ST.C_eq_colMat_cvec _).symm
  rw [← transpose_colMat_mul_mul_colMat_apply, hL, hC, dualBasis_specS h]

end QuiverMutation.SkewSel
