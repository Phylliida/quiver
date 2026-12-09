import QuiverMutation.COQ2.TreeAlex

/-!
# Unipotent companions and cosquares of the `A_n`, `D_n`, `E_n` COQs ([FN, Ex 10.1–10.3])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

The COQs are `famMat arrA n`, `famMat arrD n`, `famMat arrE n` (`COQ2/TreeAlex.lean`: vertices
`v_1, …, v_n` indexed `0, …, n-1`, cyclic ordering `(v_1, …, v_n)`):
`A_n = (v_1 → v_2 → ⋯ → v_n)`; `D_n`: `v_1 → v_3`, `v_2 → v_3`, `v_3 → v_4 → ⋯ → v_n`;
`E_n`: `v_1 → v_2 → v_4 → ⋯ → v_n`, `v_3 → v_4`.

* **`fn_ex_10_1_companion`**, **`fn_ex_10_1_cosquare`**: `U_Q` and `U_Q^{-T} U_Q` for `A_n`.
* **`fn_ex_10_2_companion`**, **`fn_ex_10_2_cosquare`**: the same for `D_n`.
* **`fn_ex_10_3_cosquare`**: `U_Q^{-T} U_Q` for `E_n`.

The matrices are those displayed in [FN] (0-indexed; the `⋯` of the displays continue the visible
diagonal patterns). The identities hold for every `n` (in [FN], `n ≥ 4` for `D_n`, `n ≥ 6` for `E_n`).
The Alexander polynomials, Markov invariants and determinants of these examples are in
`COQ2/TreeAlex.lean`.
-/

namespace QuiverMutation.COQ3

open Matrix QuiverMutation QuiverMutation.COQ QuiverMutation.COQ2

variable {n : ℕ}

/-- If `Uᵀ M = U` for a unipotent upper triangular `U`, then the cosquare `U^{-T} U` is `M`. -/
lemma cosquare_eq_of {U M : Mat n} (hU : IsUnitri U) (h : Uᵀ * M = U) : cosquare U = M := by
  have hdet : IsUnit Uᵀ.det := by rw [det_transpose, ST.det_of_isUnitri hU]; exact isUnit_one
  unfold cosquare
  rw [Matrix.transpose_nonsing_inv]
  calc Uᵀ⁻¹ * U = Uᵀ⁻¹ * (Uᵀ * M) := by rw [h]
    _ = M := Matrix.nonsing_inv_mul_cancel_left _ _ hdet

/-- Entries of `U_Qᵀ M`, `U_Q = companion B`. -/
lemma companion_T_mul_apply (B M : Mat n) (i j : Fin n) :
    ((companion B)ᵀ * M) i j = M i j - ∑ k, (if k < i then B k i * M k j else 0) := by
  simp only [mul_apply, transpose_apply, companion]
  have : ∀ k, (if k = i then (1 : ℤ) else if k < i then -B k i else 0) * M k j =
      (if k = i then M k j else 0) - (if k < i then B k i * M k j else 0) := by
    intro k
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : k < i <;> simp [h1, h2]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- For a family whose arrows all go from smaller to larger indices, the correction sum is the sum of
`M k j` over the in-neighbours `k` of `i`. -/
lemma sum_famMat {arr : ℕ → ℕ → Bool} (hup : ∀ i j, arr i j = true → i < j) (M : ℕ → ℕ → ℤ)
    (i j : Fin n) :
    ∑ k : Fin n, (if k < i then famMat arr n k i * M k j else 0) =
      ∑ k ∈ (Finset.range n).filter (fun k => arr k i = true), M k j := by
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun k => if arr k i = true then M k j else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold famMat
  by_cases h1 : arr k i = true
  · have : k < i := Fin.lt_def.2 (hup _ _ h1)
    simp [h1, this]
  · have h2 : ¬ (arr i k = true ∧ k < i) := fun ⟨h, hk⟩ => absurd (hup _ _ h) (by
      have := Fin.lt_def.1 hk; omega)
    by_cases h3 : k < i
    · have : arr i k = false := by
        by_contra h; exact h2 ⟨by simpa using h, h3⟩
      simp [h1, h3, this]
    · simp [h1, h3]

/-- The cosquare of a family COQ from an entrywise identity: `M_{ij} - ∑_{k ∈ In(i)} M_{kj}` equals the
`(i, j)` entry of `U_Q`. -/
lemma cosquare_fam {arr : ℕ → ℕ → Bool} {M : ℕ → ℕ → ℤ} {pred : ℕ → Finset ℕ}
    (hpred : ∀ i k, arr k i = true ↔ k ∈ pred i) (hlt : ∀ i k, k ∈ pred i → k < i)
    (hentry : ∀ i j, M i j - ∑ k ∈ pred i, M k j =
      if i = j then 1 else if i < j then -(if arr i j = true then 1 else if arr j i = true then -1
        else 0) else 0) :
    cosquare (companion (famMat arr n)) = fun i j => M i.val j.val := by
  have hup : ∀ i j, arr i j = true → i < j := fun i j h => hlt j i ((hpred j i).1 h)
  apply cosquare_eq_of (companion_isUnitri _)
  ext i j
  rw [companion_T_mul_apply, sum_famMat hup (fun a b => M a b)]
  have hf : (Finset.range n).filter (fun k => arr k i = true) = pred i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hpred]
    exact ⟨fun h => h.2, fun h => ⟨(hlt _ _ h).trans i.isLt, h⟩⟩
  rw [hf, hentry]
  simp only [companion, famMat, Fin.ext_iff, Fin.lt_def]

/-! ### `A_n` -/

/-- The cosquare of `A_n` displayed in [FN, Ex 10.1] (0-indexed). -/
def cosqA (i j : ℕ) : ℤ := if j = 0 then 1 else if j = i + 1 then -1 else 0

/-- **[FN, Ex 10.1]** `U_Q` for `A_n`: `1` on the diagonal, `-1` on the superdiagonal. -/
theorem fn_ex_10_1_companion (n : ℕ) :
    companion (famMat arrA n) = fun i j => if i = j then 1 else if j.val = i.val + 1 then -1 else 0 := by
  ext i j
  simp only [companion, famMat, arrA]
  by_cases h : i = j
  · simp [h]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases h2 : j.val = i.val + 1
    · have : i < j := Fin.lt_def.2 (by omega)
      simp [h, h2, this]
    · by_cases h3 : i < j
      · have h4 : ¬ (i.val = j.val + 1) := by have := Fin.lt_def.1 h3; omega
        simp [h, h2, h3, h4]
      · simp [h, h2, h3]

/-- **[FN, Ex 10.1]** The cosquare `U_Q^{-T} U_Q` of the `A_n` COQ `(v_1 → ⋯ → v_n)`: first column
`1`, superdiagonal `-1`, all other entries `0`. -/
theorem fn_ex_10_1_cosquare (n : ℕ) :
    cosquare (companion (famMat arrA n)) = fun i j => cosqA i.val j.val := by
  apply cosquare_eq_of (companion_isUnitri _)
  ext i j
  rw [companion_T_mul_apply, sum_famMat (by intro i j h; simp [arrA] at h; omega) (fun a b => cosqA a b)]
  have hf : (Finset.range n).filter (fun k => arrA k i = true) =
      if 1 ≤ i.val then {i.val - 1} else ∅ := by
    ext k; split_ifs <;> simp [arrA] <;> omega
  have hi := i.isLt; have hj := j.isLt
  rw [hf]
  simp only [companion, famMat, arrA, cosqA, Fin.ext_iff, Fin.lt_def, beq_iff_eq]
  by_cases hi1 : 1 ≤ i.val
  · rw [if_pos hi1, Finset.sum_singleton]
    split_ifs <;> omega
  · rw [if_neg hi1, Finset.sum_empty]
    split_ifs <;> omega

/-! ### `D_n` -/

/-- The cosquare of `D_n` displayed in [FN, Ex 10.2] (0-indexed). -/
def cosqD (i j : ℕ) : ℤ :=
  if i = 0 then (if j = 0 then 1 else if j = 2 then -1 else 0)
  else if i = 1 then (if j = 1 then 1 else if j = 2 then -1 else 0)
  else (if j = 0 ∨ j = 1 then 1 else if j = 2 then -1 else if j = i + 1 then -1 else 0)

/-- **[FN, Ex 10.2]** `U_Q` for `D_n`: `1` on the diagonal, `-1` at the arrows `v_1 → v_3`, `v_2 → v_3`,
`v_i → v_{i+1}` (`i ≥ 3`). -/
theorem fn_ex_10_2_companion (n : ℕ) :
    companion (famMat arrD n) = fun i j => if i = j then 1 else
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) ∨ (2 ≤ i.val ∧ j.val = i.val + 1) then -1
      else 0 := by
  ext i j
  simp only [companion, famMat, arrD, Fin.ext_iff, Fin.lt_def, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> omega

/-- **[FN, Ex 10.2]** The cosquare `U_Q^{-T} U_Q` of the `D_n` COQ. -/
theorem fn_ex_10_2_cosquare (n : ℕ) :
    cosquare (companion (famMat arrD n)) = fun i j => cosqD i.val j.val := by
  refine cosquare_fam (pred := fun i => if i = 2 then {0, 1} else if 3 ≤ i then {i - 1} else ∅)
    (fun i k => ?_) (fun i k hk => ?_) (fun i j => ?_)
  · simp only [arrD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> simp <;> omega
  · dsimp only at hk; split_ifs at hk <;> simp at hk <;> omega
  · simp only [arrD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    match i with
    | 0 =>
      simp only [show ¬ ((0 : ℕ) = 2) by norm_num, show ¬ (3 ≤ (0 : ℕ)) by norm_num, if_false,
        Finset.sum_empty, sub_zero, cosqD, if_true]
      split_ifs <;> first | omega | simp_all
    | 1 =>
      simp only [show ¬ ((1 : ℕ) = 2) by norm_num, show ¬ (3 ≤ (1 : ℕ)) by norm_num, if_false,
        Finset.sum_empty, sub_zero, cosqD, show ¬ ((1 : ℕ) = 0) by norm_num, if_true]
      split_ifs <;> first | omega | simp_all
    | 2 =>
      simp only [if_true, Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num), cosqD,
        show ¬ ((2 : ℕ) = 0) by norm_num, show ¬ ((2 : ℕ) = 1) by norm_num,
        show ¬ ((1 : ℕ) = 0) by norm_num, if_false]
      split_ifs <;> omega
    | i + 3 =>
      have e : i + 3 - 1 = i + 2 := by omega
      simp only [cosqD, show i + 3 ≠ 2 by omega, show 3 ≤ i + 3 by omega, if_true, if_false, e,
        Finset.sum_singleton, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
        show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega]
      split_ifs <;> omega

/-! ### `E_n` -/

/-- The cosquare of `E_n` displayed in [FN, Ex 10.3] (0-indexed). -/
def cosqE (i j : ℕ) : ℤ :=
  if i = 0 then (if j = 0 then 1 else if j = 1 then -1 else 0)
  else if i = 1 then (if j = 0 then 1 else if j = 3 then -1 else 0)
  else if i = 2 then (if j = 2 then 1 else if j = 3 then -1 else 0)
  else (if j = 0 ∨ j = 2 then 1 else if j = 3 then -1 else if j = i + 1 then -1 else 0)

/-- **[FN, Ex 10.3]** The cosquare `U_Q^{-T} U_Q` of the `E_n` COQ. -/
theorem fn_ex_10_3_cosquare (n : ℕ) :
    cosquare (companion (famMat arrE n)) = fun i j => cosqE i.val j.val := by
  refine cosquare_fam (pred := fun i => if i = 1 then {0} else if i = 3 then {1, 2} else
      if 4 ≤ i then {i - 1} else ∅) (fun i k => ?_) (fun i k hk => ?_) (fun i j => ?_)
  · simp only [arrE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> simp <;> omega
  · dsimp only at hk; split_ifs at hk <;> simp at hk <;> omega
  · simp only [arrE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    match i with
    | 0 =>
      simp only [show ¬ ((0 : ℕ) = 1) by norm_num, show ¬ ((0 : ℕ) = 3) by norm_num,
        show ¬ (4 ≤ (0 : ℕ)) by norm_num, if_false, Finset.sum_empty, sub_zero, cosqE, if_true]
      split_ifs <;> first | omega | simp_all
    | 1 =>
      simp only [if_true, Finset.sum_singleton, cosqE, show ¬ ((1 : ℕ) = 0) by norm_num, if_false]
      split_ifs <;> first | omega | simp_all
    | 2 =>
      simp only [show ¬ ((2 : ℕ) = 1) by norm_num, show ¬ ((2 : ℕ) = 3) by norm_num,
        show ¬ (4 ≤ (2 : ℕ)) by norm_num, if_false, Finset.sum_empty, sub_zero, cosqE,
        show ¬ ((2 : ℕ) = 0) by norm_num, if_true]
      split_ifs <;> first | omega | simp_all
    | 3 =>
      simp only [show ¬ ((3 : ℕ) = 1) by norm_num, if_true, if_false,
        Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num), cosqE, show ¬ ((3 : ℕ) = 0) by norm_num,
        show ¬ ((3 : ℕ) = 2) by norm_num, show ¬ ((1 : ℕ) = 0) by norm_num,
        show ¬ ((2 : ℕ) = 0) by norm_num, show ¬ ((2 : ℕ) = 1) by norm_num]
      split_ifs <;> omega
    | i + 4 =>
      have e : i + 4 - 1 = i + 3 := by omega
      simp only [cosqE, show i + 4 ≠ 1 by omega, show i + 4 ≠ 3 by omega,
        show 4 ≤ i + 4 by omega, if_true, if_false, e, Finset.sum_singleton,
        show i + 4 ≠ 0 by omega, show i + 4 ≠ 2 by omega, show i + 3 ≠ 0 by omega,
        show i + 3 ≠ 1 by omega, show i + 3 ≠ 2 by omega]
      split_ifs <;> omega

end QuiverMutation.COQ3
