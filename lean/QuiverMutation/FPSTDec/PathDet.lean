import Mathlib

/-!
# The path pencil `Uᵀ - s U` of a bipartite path and its determinant

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2.

For the path `0 - 1 - ⋯ - (n-1)` with the bipartite orientation whose sources are the vertices `i` with
`i + ε` even, `pathN n ε` is the adjacency matrix from sources to their neighbours and `pathU n ε = 1 - pathN n ε`
the corresponding unipotent matrix (the Fomin–Neville companion of the bipartite path for an order with sources
first). `pathN² = 0`, so `pathU⁻¹ = 1 + pathN`.

**`det_pencil`**: `det (Uᵀ - s U) = Σ_{i ≤ n} (-s)^i` (tridiagonal continuant).
-/

namespace QuiverMutation.FPSTDec

open Matrix Finset

/-- Vertex `i` of the path is a source of the bipartite orientation with parity `ε`. -/
def Src (ε i : ℕ) : Prop := (i + ε) % 2 = 0

instance (ε i : ℕ) : Decidable (Src ε i) := by unfold Src; infer_instance

/-- Adjacency matrix of the bipartite path, from sources to their neighbours. -/
def pathN (n ε : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if Src ε i.val ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1) then 1 else 0

/-- The unipotent matrix `U = 1 - N` of the bipartite path. -/
def pathU (n ε : ℕ) : Matrix (Fin n) (Fin n) ℤ := 1 - pathN n ε

lemma src_succ (ε i : ℕ) : Src ε (i + 1) ↔ ¬ Src ε i := by unfold Src; omega

lemma src_shift (ε i : ℕ) : Src ε (i + 1) ↔ Src (ε + 1) i := by unfold Src; omega

lemma src_shift2 (ε i : ℕ) : Src ε (i + 2) ↔ Src ε i := by unfold Src; omega

lemma pathN_mul_self (n ε : ℕ) : pathN n ε * pathN n ε = 0 := by
  ext i k
  simp only [mul_apply, pathN, zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : Src ε i.val ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)
  · have : ¬ Src ε j.val := by
      rcases h1.2 with h | h
      · rw [h, src_succ]; exact not_not.mpr h1.1
      · intro hj; have := (src_succ ε j.val).1 (h ▸ h1.1); exact this hj
    rw [if_pos h1, one_mul, if_neg (fun h => this h.1)]
  · rw [if_neg h1, zero_mul]

lemma pathU_mul_inv (n ε : ℕ) : pathU n ε * (1 + pathN n ε) = 1 := by
  rw [pathU, sub_mul, one_mul, mul_add, mul_one, pathN_mul_self]; abel

lemma inv_mul_pathU (n ε : ℕ) : (1 + pathN n ε) * pathU n ε = 1 := by
  rw [pathU, mul_sub, mul_one, add_mul, one_mul, pathN_mul_self]; abel

/-! ### The pencil, entrywise -/

variable {R : Type*} [CommRing R]

/-- Entries of the pencil `Uᵀ - s U` on natural indices. -/
def pe (ε : ℕ) (s : R) (i j : ℕ) : R :=
  if i = j then 1 - s
  else if j = i + 1 then (if Src ε i then s else -1)
  else if i = j + 1 then (if Src ε j then -1 else s)
  else 0

/-- The pencil `Uᵀ - s U` (over `R`). -/
def pencil (n ε : ℕ) (s : R) : Matrix (Fin n) (Fin n) R :=
  ((pathU n ε).map (Int.cast : ℤ → R))ᵀ - s • (pathU n ε).map (Int.cast : ℤ → R)

lemma pencil_apply (n ε : ℕ) (s : R) (i j : Fin n) : pencil n ε s i j = pe ε s i.val j.val := by
  simp only [pencil, pathU, pathN, sub_apply, transpose_apply, map_apply, smul_apply, one_apply, pe,
    smul_eq_mul, Fin.ext_iff]
  by_cases hij : i.val = j.val
  · rw [if_pos hij, if_pos hij.symm, if_pos hij]
    have h1 : ¬ (Src ε j.val ∧ (i.val = j.val + 1 ∨ j.val = i.val + 1)) := by omega
    have h2 : ¬ (Src ε i.val ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)) := by omega
    rw [if_neg h1, if_neg h2]; push_cast; ring
  · rw [if_neg hij, if_neg (Ne.symm hij), if_neg hij]
    by_cases h1 : j.val = i.val + 1
    · rw [if_pos h1]
      by_cases hs : Src ε i.val
      · have : ¬ Src ε j.val := by rw [h1, src_succ]; exact not_not.mpr hs
        rw [if_pos hs, if_neg (fun h => this h.1), if_pos ⟨hs, Or.inl h1⟩]; push_cast; ring
      · have : Src ε j.val := by rw [h1, src_succ]; exact hs
        rw [if_neg hs, if_pos ⟨this, Or.inr h1⟩, if_neg (fun h => hs h.1)]; push_cast; ring
    · rw [if_neg h1]
      by_cases h2 : i.val = j.val + 1
      · rw [if_pos h2]
        by_cases hs : Src ε j.val
        · have : ¬ Src ε i.val := by rw [h2, src_succ]; exact not_not.mpr hs
          rw [if_pos hs, if_pos ⟨hs, Or.inl h2⟩, if_neg (fun h => this h.1)]; push_cast; ring
        · have : Src ε i.val := by rw [h2, src_succ]; exact hs
          rw [if_neg hs, if_neg (fun h => hs h.1), if_pos ⟨this, Or.inr h2⟩]; push_cast; ring
      · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]; simp

lemma pe_shift (ε : ℕ) (s : R) (i j : ℕ) : pe ε s (i + 1) (j + 1) = pe (ε + 1) s i j := by
  unfold pe
  simp only [Nat.add_right_cancel_iff, src_shift]

lemma pe_shift2 (ε : ℕ) (s : R) (i j : ℕ) : pe ε s (i + 2) (j + 2) = pe ε s i j := by
  unfold pe
  simp only [Nat.add_right_cancel_iff, show i + 2 + 1 = (i + 1) + 2 by ring,
    show j + 2 + 1 = (j + 1) + 2 by ring, src_shift2]

lemma pe_zero_far (ε : ℕ) (s : R) (j : ℕ) (hj : 2 ≤ j) : pe ε s 0 j = 0 := by
  unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma pe_far_zero (ε : ℕ) (s : R) (i : ℕ) (hi : 2 ≤ i) : pe ε s i 0 = 0 := by
  unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma pe_01_10 (ε : ℕ) (s : R) : pe ε s 0 1 * pe ε s 1 0 = -s := by
  unfold pe
  simp only [show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, if_false, zero_add, if_true]
  by_cases h : Src ε 0
  · simp [h]
  · simp [h]

/-- The continuant `f_n(s) = Σ_{i ≤ n} (-s)^i`. -/
def fp (n : ℕ) (s : R) : R := ∑ i ∈ range (n + 1), (-s) ^ i

lemma fp_rec (n : ℕ) (s : R) : fp (n + 2) s = (1 - s) * fp (n + 1) s + s * fp n s := by
  simp only [fp, sum_range_succ]
  ring

lemma det_of_pe (n ε : ℕ) (s : R) :
    (Matrix.of fun i j : Fin n => pe ε s i.val j.val).det = (pencil n ε s).det := by
  congr 1; ext i j; rw [pencil_apply]; rfl

/-- **The determinant of the path pencil**: `det (Uᵀ - s U) = Σ_{i ≤ n} (-s)^i`. -/
theorem det_pencil : ∀ (n ε : ℕ) (s : R), (pencil n ε s).det = fp n s
  | 0, ε, s => by simp [fp]
  | 1, ε, s => by
    rw [det_unique, pencil_apply]; simp [pe, fp]; ring
  | n + 2, ε, s => by
    rw [← det_of_pe, det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin n, (-1 : R) ^ (j.succ.succ : ℕ) *
        (Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val) 0 j.succ.succ *
        ((Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ
          (j.succ.succ).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [of_apply, Fin.val_zero, Fin.val_succ]
      rw [pe_zero_far ε s _ (by omega)]; ring
    rw [hrest, add_zero]
    -- first minor: shift by one
    have m1 : (Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
        Matrix.of fun i j : Fin (n + 1) => pe (ε + 1) s i.val j.val := by
      ext i j; simp [Fin.succAbove_zero, pe_shift]
    -- second minor: expand along its first column
    have m2 : ((Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ
        (1 : Fin (n + 2)).succAbove).det = pe ε s 1 0 * (pencil n ε s).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∑ i : Fin n, (-1 : R) ^ (i.succ : ℕ) *
          ((Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ
            (1 : Fin (n + 2)).succAbove) i.succ 0 *
          (((Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ
            (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [submatrix_apply, of_apply, Fin.val_succ]
        rw [show ((1 : Fin (n + 2)).succAbove 0 : ℕ) = 0 by rfl, pe_far_zero ε s _ (by omega)]; ring
      rw [hz, add_zero, ← det_of_pe]
      have hsub : (((Matrix.of fun i j : Fin (n + 2) => pe ε s i.val j.val).submatrix Fin.succ
          (1 : Fin (n + 2)).succAbove).submatrix (0 : Fin (n + 1)).succAbove Fin.succ) =
          Matrix.of fun i j : Fin n => pe ε s i.val j.val := by
        ext i j
        simp only [submatrix_apply, of_apply, Fin.succAbove_zero, Fin.val_succ]
        have : ((1 : Fin (n + 2)).succAbove j.succ : ℕ) = j.val + 2 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])]; simp
        rw [this, show (i : ℕ) + 1 + 1 = i + 2 by ring, pe_shift2]
      rw [hsub]
      simp only [submatrix_apply, of_apply, Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
      rfl
    simp only [of_apply, Fin.val_zero, Fin.succ_zero_eq_one, pow_zero, one_mul]
    rw [m1, det_of_pe, m2, det_pencil (n + 1) (ε + 1) s, det_pencil n ε s, fp_rec]
    have h00 : pe ε s 0 0 = 1 - s := by simp [pe]
    rw [h00, show ((1 : Fin (n + 2)) : ℕ) = 1 from rfl]
    have := pe_01_10 ε s
    linear_combination (-(fp n s)) * this

end QuiverMutation.FPSTDec
