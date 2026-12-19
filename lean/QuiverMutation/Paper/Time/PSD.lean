import Mathlib

/-!
# Testing positive semidefiniteness by symmetric elimination (Algorithm 8.1, step 2)

`psdQ k A` (for a rational `k × k` matrix): if `a = A₀₀ < 0`, no; if `a = 0`, the first row must vanish and the
rest is tested; if `a > 0`, test the Schur complement `A_{ij} - A_{i0}A_{0j}/a` (`i, j ≥ 1`).

`psdQ_iff`: for symmetric `A`, `psdQ k A = true ↔ (A.map (↑) : Matrix _ _ ℝ).PosSemidef`.
-/

namespace QuiverMutation.Paper.PSD

open Matrix

/-- The quadratic form is nonnegative. -/
def QPSD {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Prop := ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)

lemma qform_succ {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x : Fin (k + 1) → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x 0 * A 0 0 * x 0 + x 0 * (∑ j : Fin k, A 0 j.succ * x j.succ) +
      (∑ i : Fin k, x i.succ * A i.succ 0) * x 0 +
      (fun i => x i.succ) ⬝ᵥ ((A.submatrix Fin.succ Fin.succ) *ᵥ fun i => x i.succ) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, submatrix_apply, mul_add, add_mul, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_mul]
  ring

/-- The Schur complement at a nonzero pivot `A₀₀`. -/
noncomputable def schurR {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

lemma qform_schur {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hA : Aᵀ = A) (ha : A 0 0 ≠ 0)
    (x : Fin (k + 1) → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = A 0 0 * (x 0 + (∑ j : Fin k, A 0 j.succ * x j.succ) / A 0 0) ^ 2 +
      (fun i => x i.succ) ⬝ᵥ (schurR A *ᵥ fun i => x i.succ) := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A j i, hA]
  rw [qform_succ]
  have e1 : (∑ i : Fin k, x i.succ * A i.succ 0) = ∑ j : Fin k, A 0 j.succ * x j.succ := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hsym]; ring
  rw [e1]
  have e2 : (fun i => x i.succ) ⬝ᵥ (schurR A *ᵥ fun i => x i.succ) =
      (fun i => x i.succ) ⬝ᵥ ((A.submatrix Fin.succ Fin.succ) *ᵥ fun i => x i.succ) -
        (∑ j : Fin k, A 0 j.succ * x j.succ) ^ 2 / A 0 0 := by
    simp only [dotProduct, mulVec, schurR, of_apply, submatrix_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub]
    rw [sq, Finset.sum_mul, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym 0 i.succ]
    field_simp
  rw [e2]
  field_simp
  ring

/-- **One elimination step.** -/
theorem qpsd_succ_iff {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hA : Aᵀ = A) :
    QPSD A ↔ 0 ≤ A 0 0 ∧ (A 0 0 = 0 → (∀ j, A 0 j = 0) ∧ QPSD (A.submatrix Fin.succ Fin.succ)) ∧
      (A 0 0 ≠ 0 → QPSD (schurR A)) := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A j i, hA]
  constructor
  · intro h
    have ha : 0 ≤ A 0 0 := by
      have := h (Pi.single 0 1)
      simpa [dotProduct, mulVec, Pi.single_apply] using this
    refine ⟨ha, fun h0 => ⟨fun j => ?_, fun y => ?_⟩, fun h0 y => ?_⟩
    · by_contra hj
      have hj0 : j ≠ 0 := by rintro rfl; exact hj h0
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      set c := A 0 j'.succ
      have hc : c ≠ 0 := hj
      set t := -(A j'.succ j'.succ + 1) / (2 * c)
      have hx := h (Fin.cons t (Pi.single j' 1))
      rw [qform_succ] at hx
      simp only [Fin.cons_zero, Fin.cons_succ] at hx
      have e1 : ∑ l : Fin k, A 0 l.succ * (Pi.single j' (1 : ℝ) : Fin k → ℝ) l = c := by
        rw [Finset.sum_eq_single j']
        · simp [c]
        · intro b _ hb; simp [hb]
        · simp
      have e2 : ∑ l : Fin k, (Pi.single j' (1 : ℝ) : Fin k → ℝ) l * A l.succ 0 = c := by
        rw [Finset.sum_eq_single j']
        · simp [c, hsym 0 j'.succ]
        · intro b _ hb; simp [hb]
        · simp
      have e3 : (Pi.single j' (1 : ℝ) : Fin k → ℝ) ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ Pi.single j' 1) =
          A j'.succ j'.succ := by
        rw [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one]; rfl
      rw [e1, e2, e3, h0] at hx
      have e4 : t * c + c * t + A j'.succ j'.succ = -1 := by simp only [t]; field_simp; ring
      nlinarith
    · have := h (Fin.cons 0 y)
      rw [qform_succ] at this
      simpa using this
    · set x : Fin (k + 1) → ℝ := Fin.cons (-(∑ j : Fin k, A 0 j.succ * y j) / A 0 0) y
      have := h x
      rw [qform_schur hA h0] at this
      have e : x 0 + (∑ j : Fin k, A 0 j.succ * x j.succ) / A 0 0 = 0 := by
        simp only [x, Fin.cons_zero, Fin.cons_succ]; ring
      rw [e] at this
      simpa [x] using this
  · rintro ⟨ha, hz, hs⟩ x
    by_cases h0 : A 0 0 = 0
    · obtain ⟨hrow, hsub⟩ := hz h0
      rw [qform_succ]
      have : ∑ j : Fin k, A 0 j.succ * x j.succ = 0 := Finset.sum_eq_zero fun j _ => by rw [hrow]; ring
      have h2 : ∑ i : Fin k, x i.succ * A i.succ 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hsym, hrow]; ring
      rw [this, h2, h0]
      simpa using hsub _
    · rw [qform_schur hA h0]
      have := hs h0 (fun i => x i.succ)
      have : 0 ≤ A 0 0 * (x 0 + (∑ j : Fin k, A 0 j.succ * x j.succ) / A 0 0) ^ 2 :=
        mul_nonneg ha (sq_nonneg _)
      linarith

/-! ### The computable test over `ℚ` -/

/-- The Schur complement over `ℚ`. -/
def schurQ {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- **The semidefiniteness test by symmetric elimination.** -/
def psdQ : (k : ℕ) → Matrix (Fin k) (Fin k) ℚ → Bool
  | 0, _ => true
  | k + 1, A =>
    if A 0 0 < 0 then false
    else if A 0 0 = 0 then (List.finRange (k + 1)).all (fun j => decide (A 0 j = 0)) &&
      psdQ k (A.submatrix Fin.succ Fin.succ)
    else psdQ k (schurQ A)

/-- The real matrix of a rational matrix. -/
noncomputable def qR {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : Matrix (Fin k) (Fin k) ℝ := A.map (↑)

lemma qR_schur {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ) : qR (schurQ A) = schurR (qR A) := by
  ext i j; simp [qR, schurQ, schurR]

lemma qpsd_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : QPSD A := fun x => by simp [dotProduct]

/-- **Correctness of the test.** -/
theorem psdQ_iff : ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℚ), Aᵀ = A → (psdQ k A = true ↔ QPSD (qR A))
  | 0, A, _ => by simp [psdQ, qpsd_zero]
  | k + 1, A, hA => by
    have hAR : (qR A)ᵀ = qR A := by rw [qR, ← transpose_map, hA]
    rw [qpsd_succ_iff hAR]
    have e00 : qR A 0 0 = (A 0 0 : ℝ) := rfl
    simp only [psdQ]
    split_ifs with h1 h2
    · simp only [false_iff, not_and]
      intro h; exfalso; rw [e00] at h; exact (not_le.2 (by exact_mod_cast h1)) h
    · have hsub : (A.submatrix Fin.succ Fin.succ)ᵀ = A.submatrix Fin.succ Fin.succ := by
        rw [transpose_submatrix, hA]
      rw [Bool.and_eq_true, psdQ_iff k _ hsub, List.all_eq_true]
      have hq : qR (A.submatrix Fin.succ Fin.succ) = (qR A).submatrix Fin.succ Fin.succ := rfl
      rw [hq, e00]
      have h2' : (A 0 0 : ℝ) = 0 := by exact_mod_cast h2
      simp only [List.mem_finRange, decide_eq_true_eq, true_implies, h2', le_refl, true_and,
        ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨fun j => by simp [qR, h3 j], h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨fun j => by have := h3 j; simpa [qR] using this, h4⟩
    · have hsc : (schurQ A)ᵀ = schurQ A := by
        ext i j
        simp only [transpose_apply, schurQ, of_apply]
        have h := fun a b => congrFun (congrFun hA a) b
        simp only [transpose_apply] at h
        rw [h j.succ i.succ, h 0 i.succ, h j.succ 0]; ring
      rw [psdQ_iff k _ hsc, qR_schur, e00]
      have h1' : (0 : ℝ) ≤ A 0 0 := by exact_mod_cast not_lt.1 h1
      have h2' : (A 0 0 : ℝ) ≠ 0 := by exact_mod_cast h2
      simp only [h1', h2', true_and, IsEmpty.forall_iff, true_implies, ne_eq, not_false_eq_true]

/-- `QPSD` is `PosSemidef` for symmetric real matrices. -/
lemma qpsd_iff_posSemidef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) : QPSD A ↔ A.PosSemidef := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [QPSD, hH, true_and, star_trivial]

end QuiverMutation.Paper.PSD
