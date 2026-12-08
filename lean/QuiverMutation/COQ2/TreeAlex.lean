import QuiverMutation.COQ2.Markov

/-!
# Alexander polynomials of the Dynkin COQs `A_n`, `D_n`, `E_n` ([FN, Ex 10.1–10.3])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

`alexPoly_leaf`: if the last vertex is joined only to the second-to-last one, by `b` arrows, then
`Δ_Q = (t - 1) Δ_{Q - v_n} + b² t Δ_{Q - v_n - v_{n-1}}` (Laplace expansion along the last row of
`tU - Uᵀ`). This gives recurrences for the three families of [FN, §10] (with the cyclic ordering
`σ = (v_1, …, v_n)`, i.e. the identity linear order).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

variable {m : ℕ}

lemma companion_submatrix_castSucc {n : ℕ} (B : Mat (n + 1)) :
    companion (B.submatrix Fin.castSucc Fin.castSucc) = (companion B).submatrix Fin.castSucc Fin.castSucc := by
  ext a b
  simp only [companion, submatrix_apply, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]

lemma alexPoly_submatrix_castSucc {n : ℕ} (B : Mat (n + 1)) :
    alexPoly (companion (B.submatrix Fin.castSucc Fin.castSucc)) =
      (((X : ℤ[X]) • (companion B).map (C : ℤ →+* ℤ[X]) - (companion B)ᵀ.map C).submatrix
        Fin.castSucc Fin.castSucc).det := by
  rw [companion_submatrix_castSucc, alexPoly]
  congr 1

/-- **Leaf recursion** for Alexander polynomials (identity linear order). -/
theorem alexPoly_leaf (B : Mat (m + 2)) (hB : IsSkew B)
    (hleaf : ∀ j : Fin (m + 2), j ≠ (Fin.last m).castSucc → B j (Fin.last (m + 1)) = 0) :
    alexPoly (companion B) =
      (X - 1) * alexPoly (companion (B.submatrix Fin.castSucc Fin.castSucc)) +
        X * (C (B (Fin.last m).castSucc (Fin.last (m + 1)))) ^ 2 *
          alexPoly (companion ((B.submatrix Fin.castSucc Fin.castSucc).submatrix
            Fin.castSucc Fin.castSucc)) := by
  set U := companion B
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ[X] := (X : ℤ[X]) • U.map C - Uᵀ.map C with hM
  set p : Fin (m + 2) := (Fin.last m).castSucc
  set b := B p (Fin.last (m + 1))
  have hMe : ∀ i j, M i j = X * C (U i j) - C (U j i) := fun i j => by
    simp [hM, map_apply, transpose_apply, smul_eq_mul]
  have hU : ∀ i j, U i j = if i = j then 1 else if i < j then -B i j else 0 := fun i j => rfl
  have hD1 : alexPoly (companion (B.submatrix Fin.castSucc Fin.castSucc)) =
      (M.submatrix Fin.castSucc Fin.castSucc).det := alexPoly_submatrix_castSucc B
  have hD2 : alexPoly (companion ((B.submatrix Fin.castSucc Fin.castSucc).submatrix
      Fin.castSucc Fin.castSucc)) =
      ((M.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [alexPoly_submatrix_castSucc, companion_submatrix_castSucc]
    congr 1
  rw [hD1, hD2, alexPoly]
  change M.det = _
  rw [det_succ_row M (Fin.last (m + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  -- the generic terms vanish
  have hzero : ∀ k : Fin m, M (Fin.last (m + 1)) k.castSucc.castSucc = 0 := by
    intro k
    rw [hMe, hU, hU]
    have h1 : (Fin.last (m + 1)) ≠ k.castSucc.castSucc := by
      intro e; have := congrArg Fin.val e; simp at this <;> omega
    have h2 : ¬ (Fin.last (m + 1)) < k.castSucc.castSucc := by
      rw [Fin.lt_def]; simp <;> omega
    have h3 : k.castSucc.castSucc < Fin.last (m + 1) := by rw [Fin.lt_def]; simp <;> omega
    rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_pos h3,
      hleaf _ (by intro e; have := congrArg Fin.val e; simp [p] at this; omega)]
    simp
  simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  -- the last entry and the second-to-last entry of the last row
  have hlast : M (Fin.last (m + 1)) (Fin.last (m + 1)) = X - 1 := by
    rw [hMe, hU]; simp
  have hpen : M (Fin.last (m + 1)) p = C b := by
    rw [hMe, hU, hU]
    have h1 : (Fin.last (m + 1)) ≠ p := by
      intro e; have := congrArg Fin.val e; simp [p] at this
    have h2 : ¬ (Fin.last (m + 1)) < p := by rw [Fin.lt_def]; simp [p]
    have h3 : p < Fin.last (m + 1) := by rw [Fin.lt_def]; simp [p]
    rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_pos h3]
    simp [b]
  rw [hlast, hpen, Fin.succAbove_last]
  -- the minor at `p`: expand along its last column
  set N := M.submatrix Fin.castSucc p.succAbove with hN
  have hNcol : ∀ i : Fin (m + 1), N i (Fin.last m) =
      if i = Fin.last m then -(X * C b) else 0 := by
    intro i
    have hs : p.succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · exact le_refl _
    simp only [hN, submatrix_apply, hs]
    rw [hMe, hU, hU]
    have h1 : i.castSucc ≠ Fin.last (m + 1) := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    have h2 : i.castSucc < Fin.last (m + 1) := by
      rw [Fin.lt_def]; simp only [Fin.val_last, Fin.val_castSucc]; have := i.isLt; omega
    have h3 : ¬ Fin.last (m + 1) < i.castSucc := by
      rw [Fin.lt_def]; simp only [Fin.val_last, Fin.val_castSucc, not_lt]; have := i.isLt; omega
    rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_neg h3]
    by_cases hi : i = Fin.last m
    · rw [if_pos hi, hi]; simp [b, p]
    · rw [if_neg hi, hleaf _ (by intro e; apply hi; ext; have := congrArg Fin.val e; simpa [p] using this)]
      simp
  have hNdet : N.det = -(X * C b) *
      ((M.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [det_succ_column N (Fin.last m), Fin.sum_univ_castSucc]
    simp only [hNcol, Fin.castSucc_ne_last, if_false, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, if_true, Fin.succAbove_last]
    have hsub : N.submatrix Fin.castSucc Fin.castSucc =
        (M.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc := by
      ext a c
      simp only [hN, submatrix_apply]
      congr 2
      rw [Fin.succAbove_of_castSucc_lt]
      rw [Fin.lt_def]; simp [p]
    rw [hsub]
    have : ((-1 : ℤ[X]) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [this, one_mul]
  rw [hNdet]
  have e1 : ((-1 : ℤ[X]) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ))) = 1 := by
    rw [← two_mul, pow_mul]; simp
  have e2 : ((-1 : ℤ[X]) ^ ((Fin.last (m + 1) : ℕ) + (p : ℕ))) = -1 := by
    simp only [Fin.val_last, p, Fin.val_castSucc]
    rw [show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
  rw [e1, e2]
  ring


/-! ### The three families -/

/-- The quiver on `{v_1, …, v_n}` (0-indexed) with an arrow `v_i → v_j` iff `arr i j`. -/
def famMat (arr : ℕ → ℕ → Bool) (n : ℕ) : Mat n :=
  fun i j => if arr i j then 1 else if arr j i then -1 else 0

/-- `A_n`: `v_1 → v_2 → ⋯ → v_n`. -/
def arrA (i j : ℕ) : Bool := j == i + 1
/-- `D_n`: `v_1 → v_3`, `v_2 → v_3`, `v_3 → v_4 → ⋯ → v_n`. -/
def arrD (i j : ℕ) : Bool := (i == 0 && j == 2) || (i == 1 && j == 2) || (decide (2 ≤ i) && j == i + 1)
/-- `E_n`: `v_1 → v_2 → v_4 → v_5 → ⋯ → v_n`, `v_3 → v_4`. -/
def arrE (i j : ℕ) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 3) || (i == 2 && j == 3) || (decide (3 ≤ i) && j == i + 1)

lemma famMat_castSucc (arr : ℕ → ℕ → Bool) (n : ℕ) :
    (famMat arr (n + 1)).submatrix Fin.castSucc Fin.castSucc = famMat arr n := by
  ext i j; rfl

lemma famMat_skew {arr : ℕ → ℕ → Bool} (h : ∀ i j, arr i j = true → arr j i = false) (n : ℕ) :
    IsSkew (famMat arr n) := by
  intro i j
  unfold famMat
  by_cases h1 : arr i j = true
  · simp [h1, h _ _ h1]
  · by_cases h2 : arr j i = true <;> simp_all

/-- The Alexander polynomial of `(famMat arr n, (v_1, …, v_n))`. -/
noncomputable def famPoly (arr : ℕ → ℕ → Bool) (n : ℕ) : ℤ[X] := alexPoly (companion (famMat arr n))

/-- Recurrence when `v_{m+2}` is a leaf attached to `v_{m+1}` by one arrow `v_{m+1} → v_{m+2}`. -/
lemma famPoly_rec {arr : ℕ → ℕ → Bool} (hs : ∀ i j, arr i j = true → arr j i = false) (m : ℕ)
    (h1 : arr m (m + 1) = true) (h0 : ∀ j, j ≠ m → j ≤ m + 1 → arr j (m + 1) = false ∧ arr (m + 1) j = false) :
    famPoly arr (m + 2) = (X - 1) * famPoly arr (m + 1) + X * famPoly arr m := by
  unfold famPoly
  rw [alexPoly_leaf _ (famMat_skew hs _), famMat_castSucc, famMat_castSucc]
  · have : famMat arr (m + 2) (Fin.last m).castSucc (Fin.last (m + 1)) = 1 := by
      simp [famMat, h1]
    rw [this]; simp
  · intro j hj
    have hjv : j.val ≠ m := fun e => hj (Fin.ext (by simpa using e))
    obtain ⟨a, b⟩ := h0 j.val hjv (by have := j.isLt; omega)
    simp [famMat, a, b]

lemma famPoly_zero (arr : ℕ → ℕ → Bool) : famPoly arr 0 = 1 := by
  simp [famPoly, alexPoly]

lemma famPoly_one (arr : ℕ → ℕ → Bool) : famPoly arr 1 = X - 1 := by
  simp [famPoly, alexPoly, companion, det_unique]

lemma famPoly_rec0 {arr : ℕ → ℕ → Bool} (hs : ∀ i j, arr i j = true → arr j i = false) (m : ℕ)
    (h0 : ∀ j, j ≤ m + 1 → arr j (m + 1) = false ∧ arr (m + 1) j = false) :
    famPoly arr (m + 2) = (X - 1) * famPoly arr (m + 1) := by
  unfold famPoly
  rw [alexPoly_leaf _ (famMat_skew hs _), famMat_castSucc, famMat_castSucc]
  · have : famMat arr (m + 2) (Fin.last m).castSucc (Fin.last (m + 1)) = 0 := by
      obtain ⟨a, b⟩ := h0 m (by omega); simp [famMat, a, b]
    rw [this]; simp
  · intro j _
    obtain ⟨a, b⟩ := h0 j.val (by have := j.isLt; omega)
    simp [famMat, a, b]

lemma famPolyD3 : famPoly arrD 3 = X ^ 3 - X ^ 2 + X - 1 := by
  simp [famPoly, alexPoly, det_fin_three, companion, famMat, arrD]
  ring

lemma famPolyE4 : famPoly arrE 4 = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  simp [famPoly, alexPoly, det_succ_row_zero, Fin.sum_univ_succ, det_fin_three, companion, famMat,
    arrE, Fin.succAbove]
  ring

/-- `Σ_{k=0}^{n} (-1)^{n-k} t^k = t^n - t^{n-1} + ⋯ + (-1)^n`. -/
noncomputable def sA (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k) * X ^ k

lemma sA_succ (n : ℕ) : sA (n + 1) = X ^ (n + 1) - sA n := by
  unfold sA
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring

lemma mul_sA (n : ℕ) : (X + 1) * sA n = X ^ (n + 1) + (-1) ^ n := by
  induction n with
  | zero => simp [sA]
  | succ n ih => rw [sA_succ, mul_sub, ih]; ring

lemma X_add_one_ne_zero : (X + 1 : ℤ[X]) ≠ 0 := X_add_C_ne_zero 1

lemma arrA_skew : ∀ i j, arrA i j = true → arrA j i = false := by
  intro i j h; simp [arrA] at h ⊢; omega

lemma arrD_skew : ∀ i j, arrD i j = true → arrD j i = false := by
  intro i j h; simp [arrD] at h ⊢; omega

lemma arrE_skew : ∀ i j, arrE i j = true → arrE j i = false := by
  intro i j h; simp [arrE] at h ⊢; omega

lemma famPolyA_rec (m : ℕ) :
    famPoly arrA (m + 2) = (X - 1) * famPoly arrA (m + 1) + X * famPoly arrA m :=
  famPoly_rec arrA_skew m (by simp [arrA]) fun j hj hj' => by simp [arrA]; omega

lemma famPolyD_rec (m : ℕ) (hm : 2 ≤ m) :
    famPoly arrD (m + 2) = (X - 1) * famPoly arrD (m + 1) + X * famPoly arrD m :=
  famPoly_rec arrD_skew m (by simp [arrD]; omega) fun j hj hj' => by simp [arrD]; omega

lemma famPolyE_rec (m : ℕ) (hm : 3 ≤ m) :
    famPoly arrE (m + 2) = (X - 1) * famPoly arrE (m + 1) + X * famPoly arrE m :=
  famPoly_rec arrE_skew m (by simp [arrE]; omega) fun j hj hj' => by simp [arrE]; omega

/-- **[FN, Ex 10.1]** (type `A_n`, `σ = (v_1, …, v_n)`):
`Δ_Q(t) = t^n - t^{n-1} + t^{n-2} - ⋯ + (-1)^n`. -/
theorem fn_ex_10_1_alex (n : ℕ) : famPoly arrA n = sA n := by
  apply mul_left_cancel₀ X_add_one_ne_zero
  rw [mul_sA]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n, ih with
  | 0, _ => simp [famPoly_zero]
  | 1, _ => rw [famPoly_one]; ring
  | k + 2, ih =>
    rw [famPolyA_rec, mul_add, ← mul_assoc, mul_comm (X + 1) (X - 1), mul_assoc, ih (k + 1) (by omega),
      mul_left_comm, ih k (by omega)]
    ring

/-- **[FN, Ex 10.1]**, closed form: `Δ_Q(t) = (t^{n+1} + (-1)^n)/(t + 1)`. -/
theorem fn_ex_10_1_alex' (n : ℕ) : (X + 1) * famPoly arrA n = X ^ (n + 1) + (-1) ^ n := by
  rw [fn_ex_10_1_alex, mul_sA]

/-- **[FN, Ex 10.2]** (type `D_n`, `n ≥ 4`, `σ = (v_1, …, v_n)`):
`Δ_Q(t) = t^n - t^{n-1} + (-1)^{n-1} t + (-1)^n`. -/
theorem fn_ex_10_2_alex (n : ℕ) (hn : 4 ≤ n) :
    famPoly arrD n = X ^ n - X ^ (n - 1) + (-1) ^ (n - 1) * X + (-1) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  simp only [show k + 2 - 1 = k + 1 by omega]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ =>
    rw [famPoly_rec0 arrD_skew 0 (fun j hj => by simp [arrD]; omega), famPoly_one]; ring
  | 1, _ => rw [famPolyD3]; ring
  | k + 2, ih =>
    rw [famPolyD_rec (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
    ring

lemma famPolyE3 : famPoly arrE 3 = (X - 1) * (X ^ 2 - X + 1) := by
  rw [famPoly_rec0 arrE_skew 1 (fun j hj => by simp [arrE]; omega),
    famPoly_rec arrE_skew 0 (by simp [arrE]) (fun j hj hj' => by simp [arrE]; omega), famPoly_one,
    famPoly_zero]
  ring

/-- **[FN, Ex 10.3]** (type `E_n`, `n ≥ 6`, `σ = (v_1, …, v_n)`):
`Δ_Q(t) = t^n - t^{n-1} + t^{n-3} - t^{n-4} + ⋯ + (-1)^{n-1} t^4 + (-1)^n t^3 + (-1)^{n-1} t + (-1)^n`
`= (t - 1)(t^{n-1} + (-1)^{n-1}) + t^3 (t^{n-5} + (-1)^{n-4})/(t + 1)`; here
`t^3 (t^{n-5} + (-1)^{n-4})/(t + 1) = t^3 Σ_{k=0}^{n-6} (-1)^{n-6-k} t^k = t^{n-3} - t^{n-4} + ⋯ + (-1)^n t^3`. -/
theorem fn_ex_10_3_alex (n : ℕ) (hn : 6 ≤ n) :
    famPoly arrE n = (X - 1) * (X ^ (n - 1) + (-1) ^ (n - 1)) + X ^ 3 * sA (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel, show k + 6 - 1 = k + 5 by omega]
  have h5 : famPoly arrE 5 = (X - 1) * famPoly arrE 4 + X * famPoly arrE 3 :=
    famPolyE_rec 3 (le_refl 3)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ =>
    rw [famPolyE_rec 4 (by omega), h5, famPolyE4, famPolyE3]; simp [sA]; ring
  | 1, _ =>
    rw [famPolyE_rec 5 (by omega), famPolyE_rec 4 (by omega), h5, famPolyE4, famPolyE3]
    simp [sA, Finset.sum_range_succ]; ring
  | k + 2, ih =>
    rw [famPolyE_rec (k + 6) (by omega), ih (k + 1) (by omega), ih k (by omega), sA_succ (k + 1),
      sA_succ k]
    ring

/-- **[FN, Ex 10.3]**, closed form multiplied out by `t + 1`. -/
theorem fn_ex_10_3_alex' (n : ℕ) (hn : 6 ≤ n) :
    (X + 1) * famPoly arrE n =
      (X + 1) * ((X - 1) * (X ^ (n - 1) + (-1) ^ (n - 1))) + X ^ 3 * (X ^ (n - 5) + (-1) ^ (n - 4)) := by
  rw [fn_ex_10_3_alex n hn, mul_add, mul_left_comm (X + 1) (X ^ 3), mul_sA,
    show n - 6 + 1 = n - 5 by omega,
    show (-1 : ℤ[X]) ^ (n - 6) = (-1) ^ (n - 4) from by
      rw [show n - 4 = n - 6 + 2 by omega, pow_add]; simp]

/-! ### Markov invariants and determinants -/

lemma coeff_negOnePow_mul_X_pow (j k i : ℕ) :
    ((-1 : ℤ[X]) ^ j * X ^ k).coeff i = if i = k then (-1) ^ j else 0 := by
  rw [show ((-1 : ℤ[X])) ^ j = C ((-1) ^ j) by simp, coeff_C_mul_X_pow]

lemma coeff_sA (n i : ℕ) : (sA n).coeff i = if i ≤ n then (-1) ^ (n - i) else 0 := by
  unfold sA
  rw [finset_sum_coeff]
  simp only [coeff_negOnePow_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff]

lemma eval_one_sA (n : ℕ) : (sA n).eval 1 = if Even n then 1 else 0 := by
  induction n with
  | zero => simp [sA]
  | succ n ih =>
    rw [sA_succ, eval_sub, ih, eval_pow, eval_X, one_pow]
    by_cases h : Even n
    · simp [h, Nat.even_add_one]
    · simp [h, Nat.even_add_one]

lemma companionAt_one {n : ℕ} (B : Mat n) : companionAt B 1 = companion B := by
  simp [companionAt]

lemma famMat_skew' {arr : ℕ → ℕ → Bool} (h : ∀ i j, arr i j = true → arr j i = false) {n : ℕ} :
    IsSkew (famMat arr n) := famMat_skew h n

/-- **[FN, Ex 10.1]**: for `A_n` (`n ≥ 1`), `M_Q = n - 1`, and `det(B_Q) = 1` for `n` even, `0` for `n`
odd. -/
theorem fn_ex_10_1_markov_det (n : ℕ) (hn : 1 ≤ n) :
    markov (companionAt (famMat arrA n) 1) = n - 1 ∧
      (famMat arrA n).det = if Even n then 1 else 0 := by
  constructor
  · rw [companionAt_one, markov_eq_coeff (companion_isUnitri _) hn]
    change (n : ℤ) + (famPoly arrA n).coeff (n - 1) = n - 1
    rw [fn_ex_10_1_alex, coeff_sA, if_pos (by omega), show n - (n - 1) = 1 by omega]; ring
  · rw [fn_prop_8_11 (famMat_skew' arrA_skew) 1, companionAt_one]
    change (-1) ^ n * (famPoly arrA n).eval 1 = _
    rw [fn_ex_10_1_alex, eval_one_sA]
    split_ifs with h
    · rw [h.neg_one_pow, one_mul]
    · ring

/-- **[FN, Ex 10.2]**: for `D_n` (`n ≥ 4`), `M_Q = n - 1` and `det(B_Q) = 0`. -/
theorem fn_ex_10_2_markov_det (n : ℕ) (hn : 4 ≤ n) :
    markov (companionAt (famMat arrD n) 1) = n - 1 ∧ (famMat arrD n).det = 0 := by
  constructor
  · rw [companionAt_one, markov_eq_coeff (companion_isUnitri _) (by omega)]
    change (n : ℤ) + (famPoly arrD n).coeff (n - 1) = n - 1
    rw [fn_ex_10_2_alex n hn]
    rw [show (-1 : ℤ[X]) ^ (n - 1) * X = (-1 : ℤ[X]) ^ (n - 1) * X ^ 1 by rw [pow_one],
      show ((-1 : ℤ[X])) ^ n = (-1) ^ n * X ^ 0 by rw [pow_zero, mul_one]]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_negOnePow_mul_X_pow]
    rw [if_neg (show n - 1 ≠ 1 by omega), if_neg (show n - 1 ≠ 0 by omega),
      if_neg (show n - 1 ≠ n by omega)]
    simp; ring
  · rw [fn_prop_8_11 (famMat_skew' arrD_skew) 1, companionAt_one]
    change (-1) ^ n * (famPoly arrD n).eval 1 = _
    rw [fn_ex_10_2_alex n hn]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_neg, eval_one, one_pow, mul_one]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring

/-- **[FN, Ex 10.3]**: for `E_n` (`n ≥ 6`), `M_Q = n - 1`, and `det(B_Q) = 1` for `n` even, `0` for `n`
odd. -/
theorem fn_ex_10_3_markov_det (n : ℕ) (hn : 6 ≤ n) :
    markov (companionAt (famMat arrE n) 1) = n - 1 ∧
      (famMat arrE n).det = if Even n then 1 else 0 := by
  constructor
  · rw [companionAt_one, markov_eq_coeff (companion_isUnitri _) (by omega)]
    change (n : ℤ) + (famPoly arrE n).coeff (n - 1) = n - 1
    rw [fn_ex_10_3_alex n hn]
    have h3 : (X ^ 3 * sA (n - 6)).coeff (n - 1) = 0 := by
      rw [show n - 1 = (n - 4) + 3 by omega, coeff_X_pow_mul, coeff_sA, if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp only [show k + 6 - 1 = k + 5 by omega] at h3 ⊢
    rw [coeff_add, h3, add_zero,
      show (X - 1) * (X ^ (k + 5) + (-1 : ℤ[X]) ^ (k + 5)) =
        X ^ (k + 6) - X ^ (k + 5) + C ((-1) ^ (k + 5)) * X - C ((-1) ^ (k + 5)) by
        simp only [map_pow, map_neg, map_one]; ring]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rw [if_neg (show k + 5 ≠ k + 6 by omega), if_neg (show 1 ≠ k + 5 by omega),
      if_neg (show k + 5 ≠ 0 by omega)]
    push_cast; ring
  · rw [fn_prop_8_11 (famMat_skew' arrE_skew) 1, companionAt_one]
    change (-1) ^ n * (famPoly arrE n).eval 1 = _
    rw [fn_ex_10_3_alex n hn]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self,
      zero_mul, zero_add, one_mul, eval_one_sA]
    have he : Even (n - 6) ↔ Even n := by
      have h6 : Even 6 := ⟨3, rfl⟩
      rw [Nat.even_sub (by omega : 6 ≤ n)]; tauto
    by_cases h : Even n
    · rw [if_pos (he.2 h), if_pos h, h.neg_one_pow, mul_one]
    · rw [if_neg (fun h' => h (he.1 h')), if_neg h, mul_zero]

end QuiverMutation.COQ2
