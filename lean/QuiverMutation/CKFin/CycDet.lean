import QuiverMutation.CKFin.Transport
import QuiverMutation.CKFin.Cyc

/-!
# The Coxeter polynomial of an acyclic `n`-cycle at `2` (CKFin)

`chi2_cycQ`: `chi2 (cycQ n s) = 2^n + 1 − 2^p − 2^(n−p)` with `p = pcount s` (the Coxeter polynomial
`(x^p − 1)(x^q − 1)` evaluated at `2`). Proof: `chi2Mat (cycQ n s)` is the periodic tridiagonal matrix
`cycM` (diagonal `3`, edge entries `(−2, −1)` or `(−1, −2)`); Laplace expansion along the first row
reduces it to path determinants `2^(k+1) − 1` (`pathM_det`) and two triangular minors.

`pq_of_chi2`: the value determines `{p, n − p}`.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}


/-- Path (tridiagonal) matrix with diagonal 3. -/
def pathM (N : ℕ) (u l : ℕ → ℤ) : Matrix (Fin N) (Fin N) ℤ := fun i j =>
  if i = j then 3 else if j.val = i.val + 1 then u i.val else if i.val = j.val + 1 then l j.val else 0

lemma pathM_det : ∀ (N : ℕ) (u l : ℕ → ℤ), (∀ k, u k * l k = 2) → (pathM N u l).det = 2 ^ (N + 1) - 1
  | 0, u, l, _ => by simp
  | 1, u, l, _ => by
    rw [det_unique]; simp [pathM]
  | N + 2, u, l, h => by
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin N, (-1 : ℤ) ^ (j.succ.succ : ℕ) * pathM (N + 2) u l 0 j.succ.succ *
        ((pathM (N + 2) u l).submatrix Fin.succ (j.succ.succ).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : pathM (N + 2) u l 0 j.succ.succ = 0 := by
        simp only [pathM]
        rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this)]
        rw [if_neg (by simp), if_neg (by simp)]
      rw [this]; ring
    rw [hrest, add_zero]
    set M' := (pathM (N + 2) u l).submatrix Fin.succ ((Fin.succ (0 : Fin (N + 1))).succAbove)
    have h0 : pathM (N + 2) u l 0 0 = 3 := by simp [pathM]
    have h1 : pathM (N + 2) u l 0 (Fin.succ 0) = u 0 := by simp [pathM]
    have hsub0 : (pathM (N + 2) u l).submatrix Fin.succ (Fin.succAbove 0) =
        pathM (N + 1) (fun k => u (k + 1)) (fun k => l (k + 1)) := by
      ext i j
      simp only [submatrix_apply, Fin.succAbove_zero, pathM, Fin.succ_inj, Fin.val_succ]
      simp only [Nat.add_right_cancel_iff]
    have hsa0 : (Fin.succ (0 : Fin (N + 1))).succAbove 0 = 0 := rfl
    have hsa : ∀ x : Fin N, ((Fin.succ (0 : Fin (N + 1))).succAbove x.succ).val = x.val + 2 := by
      intro x; simp [Fin.succAbove, Fin.lt_def]
    have hsub1 : M'.det = l 0 * (pathM N (fun k => u (k + 2)) (fun k => l (k + 2))).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∀ i : Fin N, M' i.succ 0 = 0 := by
        intro i
        simp only [M', submatrix_apply, hsa0, pathM]
        rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this)]
        rw [if_neg (by simp), if_neg (by simp)]
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hl : M' 0 0 = l 0 := by
        simp only [M', submatrix_apply, hsa0, pathM]
        simp
      rw [hl]
      have hs : M'.submatrix (Fin.succAbove 0) Fin.succ =
          pathM N (fun k => u (k + 2)) (fun k => l (k + 2)) := by
        ext i j
        simp only [M', submatrix_apply, Fin.succAbove_zero, pathM]
        simp only [Fin.ext_iff, Fin.val_succ, hsa]
        by_cases h1 : i.val = j.val
        · simp [h1]
        · rw [if_neg (by omega), if_neg h1]
          by_cases h2 : j.val = i.val + 1
          · rw [if_pos (by omega), if_pos h2, show i.val + 1 + 1 = i.val + 2 by ring]
          · rw [if_neg (by omega), if_neg h2]
            by_cases h3 : i.val = j.val + 1
            · rw [if_pos (by omega), if_pos h3]
            · rw [if_neg (by omega), if_neg h3]
      rw [hs]; simp
    rw [h0, h1, hsub0, pathM_det (N + 1) _ _ (fun k => h (k + 1)), hsub1,
      pathM_det N _ _ (fun k => h (k + 2))]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have := h 0
    have e : u 0 * (l 0 * (2 ^ (N + 1) - 1)) = 2 * (2 ^ (N + 1) - 1) := by rw [← mul_assoc, this]
    rw [show ((-1 : ℤ) ^ (0 + 1)) * u 0 * (l 0 * (2 ^ (N + 1) - 1)) = -(u 0 * (l 0 * (2 ^ (N + 1) - 1))) by ring, e]
    ring

/-- The periodic tridiagonal matrix on `Fin (m + 1)`: diagonal `3`, edges `k — k+1` with entries
`u k` above and `l k` below, and the closing edge `m — 0` with `u m` at `(m, 0)` and `l m` at `(0, m)`. -/
def cycM (m : ℕ) (u l : ℕ → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j =>
  if i = j then 3
  else if j.val = i.val + 1 then u i.val
  else if i.val = j.val + 1 then l j.val
  else if i.val = m ∧ j.val = 0 then u m
  else if i.val = 0 ∧ j.val = m then l m
  else 0

lemma cycM_det (N : ℕ) (u l : ℕ → ℤ) (h : ∀ k, u k * l k = 2) :
    (cycM (N + 2) u l).det = 2 ^ (N + 3) + 1 + (-1) ^ N * (∏ k ∈ Finset.range (N + 3), u k +
      ∏ k ∈ Finset.range (N + 3), l k) := by
  set C := cycM (N + 2) u l
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  -- the row-0 entries
  have hC00 : C 0 0 = 3 := by simp [C, cycM]
  rw [Finset.sum_eq_add (0 : Fin (N + 2)) (Fin.last (N + 1))
    (by intro e; have := congrArg Fin.val e; simp at this)
    (by
      intro j _ hj
      have hC : C 0 j.succ = 0 := by
        simp only [C, cycM, Fin.val_succ, Fin.val_zero]
        have h1 : j.val ≠ 0 := fun e => hj.1 (Fin.ext e)
        have h2 : j.val ≠ N + 1 := fun e => hj.2 (Fin.ext (by simp [e]))
        rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hC]; ring)
    (by simp) (by simp)]
  have hC01 : C 0 (Fin.succ 0) = u 0 := by simp [C, cycM]
  have hC0m : C 0 (Fin.last (N + 1)).succ = l (N + 2) := by
    simp only [C, cycM, Fin.succ_last, Fin.val_last, Fin.val_zero]
    rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by simp)]
  rw [hC00, hC01, hC0m]
  -- the three minors
  have hT0 : (C.submatrix Fin.succ (Fin.succAbove 0)).det = 2 ^ (N + 3) - 1 := by
    have : C.submatrix Fin.succ (Fin.succAbove 0) = pathM (N + 2) (fun k => u (k + 1)) (fun k => l (k + 1)) := by
      ext i j
      simp only [C, cycM, submatrix_apply, Fin.succAbove_zero, pathM, Fin.succ_inj, Fin.val_succ]
      by_cases h1 : i = j
      · simp [h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : j.val = i.val + 1
        · rw [if_pos (by omega), if_pos h2]
        · rw [if_neg (by omega), if_neg h2]
          by_cases h3 : i.val = j.val + 1
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega)]
    rw [this, pathM_det _ _ _ (fun k => h (k + 1))]
  have hval : ∀ i j : Fin (N + 3), C i j =
      if i.val = j.val then 3 else if j.val = i.val + 1 then u i.val
      else if i.val = j.val + 1 then l j.val else if i.val = N + 2 ∧ j.val = 0 then u (N + 2)
      else if i.val = 0 ∧ j.val = N + 2 then l (N + 2) else 0 := by
    intro i j; simp only [C, cycM, Fin.ext_iff]
  have hsa0 : ((Fin.succ (0 : Fin (N + 2))).succAbove 0).val = 0 := rfl
  have hsa : ∀ x : Fin (N + 1), ((Fin.succ (0 : Fin (N + 2))).succAbove x.succ).val = x.val + 2 := by
    intro x; simp [Fin.succAbove, Fin.lt_def]
  -- `M1`: rows `1..m`, columns `0, 2, …, m`
  have hT1 : (C.submatrix Fin.succ ((Fin.succ (0 : Fin (N + 2))).succAbove)).det =
      l 0 * (2 ^ (N + 2) - 1) + (-1) ^ (N + 1) * u (N + 2) * ∏ k ∈ Finset.range (N + 1), u (k + 1) := by
    set M1 := C.submatrix Fin.succ ((Fin.succ (0 : Fin (N + 2))).succAbove)
    have hM1 : ∀ i j, M1 i j = C i.succ ((Fin.succ (0 : Fin (N + 2))).succAbove j) := fun i j => rfl
    rw [det_succ_column_zero, Finset.sum_eq_add (0 : Fin (N + 2)) (Fin.last (N + 1))
      (by intro e; have := congrArg Fin.val e; simp at this)
      (by
        intro i _ hi
        have h1 : i.val ≠ 0 := fun e => hi.1 (Fin.ext e)
        have h2 : i.val ≠ N + 1 := fun e => hi.2 (Fin.ext (by simp [e]))
        have hM : M1 i 0 = 0 := by
          rw [hM1, hval, hsa0, Fin.val_succ]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hM]; ring)
      (by simp) (by simp)]
    have hM10 : M1 0 0 = l 0 := by
      rw [hM1, hval, hsa0, Fin.val_succ, Fin.val_zero]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hM1m : M1 (Fin.last (N + 1)) 0 = u (N + 2) := by
      rw [hM1, hval, hsa0, Fin.val_succ, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hM10, hM1m]
    have hA : M1.submatrix (Fin.succAbove 0) Fin.succ = pathM (N + 1) (fun k => u (k + 2)) (fun k => l (k + 2)) := by
      ext i j
      rw [submatrix_apply, Fin.succAbove_zero, hM1, hval, Fin.val_succ, Fin.val_succ, hsa]
      simp only [pathM, Fin.ext_iff]
      by_cases h1 : i.val = j.val
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
        by_cases h2 : j.val = i.val + 1
        · rw [if_pos (by omega), if_pos h2, show i.val + 1 + 1 = i.val + 2 by ring]
        · rw [if_neg (by omega), if_neg h2]
          by_cases h3 : i.val = j.val + 1
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega)]
    have hB : (M1.submatrix (Fin.last (N + 1)).succAbove Fin.succ).det = ∏ k ∈ Finset.range (N + 1), u (k + 1) := by
      rw [Fin.succAbove_last, det_of_lowerTriangular]
      · rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [submatrix_apply, hM1, hval, Fin.val_succ, Fin.val_castSucc, hsa]
        rw [if_neg (by omega), if_pos (by omega)]
      · intro i j hij
        have : i.val < j.val := hij
        rw [submatrix_apply, hM1, hval, Fin.val_succ, Fin.val_castSucc, hsa]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hA, pathM_det _ _ _ (fun k => h (k + 2)), hB]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
  -- `M2`: rows `1..m`, columns `0..m-1`
  have hT2 : (C.submatrix Fin.succ ((Fin.last (N + 1)).succ.succAbove)).det =
      l 0 * ∏ k ∈ Finset.range (N + 1), l (k + 1) + (-1) ^ (N + 1) * u (N + 2) * (2 ^ (N + 2) - 1) := by
    rw [Fin.succ_last, Fin.succAbove_last]
    set M2 := C.submatrix Fin.succ Fin.castSucc
    have hM2 : ∀ i j, M2 i j = C i.succ (Fin.castSucc j) := fun i j => rfl
    rw [det_succ_column_zero, Finset.sum_eq_add (0 : Fin (N + 2)) (Fin.last (N + 1))
      (by intro e; have := congrArg Fin.val e; simp at this)
      (by
        intro i _ hi
        have h1 : i.val ≠ 0 := fun e => hi.1 (Fin.ext e)
        have h2 : i.val ≠ N + 1 := fun e => hi.2 (Fin.ext (by simp [e]))
        have hM : M2 i 0 = 0 := by
          rw [hM2, hval, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hM]; ring)
      (by simp) (by simp)]
    have hM20 : M2 0 0 = l 0 := by
      rw [hM2, hval, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hM2m : M2 (Fin.last (N + 1)) 0 = u (N + 2) := by
      rw [hM2, hval, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hM20, hM2m]
    have hA : (M2.submatrix (Fin.succAbove 0) Fin.succ).det = ∏ k ∈ Finset.range (N + 1), l (k + 1) := by
      rw [Fin.succAbove_zero, det_of_upperTriangular]
      · rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [submatrix_apply, hM2, hval, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)
      · intro i j hij
        have : j.val < i.val := hij
        simp only [submatrix_apply, hM2, hval, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)
    have hB : M2.submatrix (Fin.last (N + 1)).succAbove Fin.succ = pathM (N + 1) (fun k => u (k + 1)) (fun k => l (k + 1)) := by
      rw [Fin.succAbove_last]
      ext i j
      rw [submatrix_apply, hM2, hval, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]
      simp only [pathM, Fin.ext_iff]
      by_cases h1 : i.val = j.val
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
        by_cases h2 : j.val = i.val + 1
        · rw [if_pos (by omega), if_pos h2]
        · rw [if_neg (by omega), if_neg h2]
          by_cases h3 : i.val = j.val + 1
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega)]
    rw [hA, hB, pathM_det _ _ _ (fun k => h (k + 1))]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
  rw [hT0, hT1, hT2]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, pow_zero, one_mul, zero_add]
  have hpu : ∏ k ∈ Finset.range (N + 3), u k = u 0 * (∏ k ∈ Finset.range (N + 1), u (k + 1)) * u (N + 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ']; ring
  have hpl : ∏ k ∈ Finset.range (N + 3), l k = l 0 * (∏ k ∈ Finset.range (N + 1), l (k + 1)) * l (N + 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ']; ring
  rw [hpu, hpl]
  have h0 := h 0
  have hm := h (N + 2)
  have hneg : ((-1 : ℤ) ^ N) ^ 2 = 1 := by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨N, by ring⟩
  linear_combination (-(2 ^ (N + 2) - 1 : ℤ)) * h0 + (-(2 ^ (N + 2) - 1 : ℤ)) * hm +
    (u (N + 2) * l (N + 2) * (1 - 4 * 2 ^ N)) * hneg

/-! ### The cycle -/

/-- Upper edge entries of `chi2Mat (cycQ n s)`. -/
def uS (n : ℕ) (s : Fin n → Bool) : ℕ → ℤ := fun k => if h : k < n then (if s ⟨k, h⟩ then -2 else -1) else -2

/-- Lower edge entries of `chi2Mat (cycQ n s)`. -/
def lS (n : ℕ) (s : Fin n → Bool) : ℕ → ℤ := fun k => if h : k < n then (if s ⟨k, h⟩ then -1 else -2) else -1

lemma uS_mul_lS (n : ℕ) (s : Fin n → Bool) (k : ℕ) : uS n s k * lS n s k = 2 := by
  unfold uS lS; split_ifs <;> norm_num

lemma cycQ_at_rot (s : Fin n → Bool) (i : Fin n) :
    cycQ n s i (finRotate n i) = if s i then 1 else -1 := by
  unfold cycQ; rw [if_pos rfl]

lemma cycQ_rot_at (hn : 3 ≤ n) (s : Fin n → Bool) (i : Fin n) :
    cycQ n s (finRotate n i) i = if s i then -1 else 1 := by
  unfold cycQ
  rw [if_neg (fun h => finRotate_finRotate_ne hn i h.symm), if_pos rfl]

lemma cycQ_nonadj (s : Fin n → Bool) {i j : Fin n} (h1 : ¬ j = finRotate n i)
    (h2 : ¬ i = finRotate n j) : cycQ n s i j = 0 := by
  unfold cycQ; rw [if_neg h1, if_neg h2]

lemma chi2Mat_cycQ (N : ℕ) (s : Fin (N + 3) → Bool) :
    chi2Mat (cycQ (N + 3) s) = cycM (N + 2) (uS (N + 3) s) (lS (N + 3) s) := by
  have hn : 3 ≤ N + 3 := by omega
  have hrot : ∀ a : Fin (N + 3), (finRotate (N + 3) a).val = if a.val = N + 2 then 0 else a.val + 1 := by
    intro a
    by_cases ha : a.val = N + 2
    · have : a = Fin.last (N + 2) := Fin.ext (by simp [ha])
      rw [this, finRotate_last, if_pos (by simp)]; rfl
    · rw [if_neg ha]
      exact coe_finRotate_of_ne_last (fun e => ha (by rw [e]; simp))
  have hadj : ∀ a b : Fin (N + 3), b = finRotate (N + 3) a ↔
      (b.val = a.val + 1 ∨ (a.val = N + 2 ∧ b.val = 0)) := by
    intro a b
    rw [Fin.ext_iff, hrot]
    have := a.isLt; have := b.isLt
    split_ifs with h <;> omega
  have huS : ∀ a : Fin (N + 3), uS (N + 3) s a.val = if s a then -2 else -1 := by
    intro a; simp only [uS, dif_pos a.isLt, Fin.eta]
  have hlS : ∀ a : Fin (N + 3), lS (N + 3) s a.val = if s a then -1 else -2 := by
    intro a; simp only [lS, dif_pos a.isLt, Fin.eta]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [chi2Mat, cycM]
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hL : chi2Mat (cycQ (N + 3) s) i j =
      -(2 * pos (cycQ (N + 3) s i j)) - pos (cycQ (N + 3) s j i) := by
    simp only [chi2Mat, if_neg hij]
  have hR : cycM (N + 2) (uS (N + 3) s) (lS (N + 3) s) i j =
      if j.val = i.val + 1 then uS (N + 3) s i.val else if i.val = j.val + 1 then lS (N + 3) s j.val
      else if i.val = N + 2 ∧ j.val = 0 then uS (N + 3) s (N + 2)
      else if i.val = 0 ∧ j.val = N + 2 then lS (N + 3) s (N + 2) else 0 := by
    simp only [cycM, if_neg hij]
  rw [hL, hR]
  by_cases h1 : j = finRotate (N + 3) i
  · have hc1 : cycQ (N + 3) s i j = if s i then 1 else -1 := by rw [h1]; exact cycQ_at_rot s i
    have hc2 : cycQ (N + 3) s j i = if s i then -1 else 1 := by rw [h1]; exact cycQ_rot_at hn s i
    rw [hc1, hc2]
    rcases (hadj i j).1 h1 with h | ⟨ha, hb⟩
    · rw [if_pos h, huS]; cases s i <;> norm_num [pos]
    · rw [if_neg (show ¬ (j.val = i.val + 1) by omega), if_neg (show ¬ (i.val = j.val + 1) by omega),
        if_pos (show i.val = N + 2 ∧ j.val = 0 from ⟨ha, hb⟩), ← ha, huS]
      cases s i <;> norm_num [pos]
  · by_cases h2 : i = finRotate (N + 3) j
    · have hc1 : cycQ (N + 3) s i j = if s j then -1 else 1 := by rw [h2]; exact cycQ_rot_at hn s j
      have hc2 : cycQ (N + 3) s j i = if s j then 1 else -1 := by rw [h2]; exact cycQ_at_rot s j
      rw [hc1, hc2]
      rcases (hadj j i).1 h2 with h | ⟨ha, hb⟩
      · rw [if_neg (show ¬ (j.val = i.val + 1) by omega), if_pos h, hlS]; cases s j <;> norm_num [pos]
      · rw [if_neg (show ¬ (j.val = i.val + 1) by omega), if_neg (show ¬ (i.val = j.val + 1) by omega),
          if_neg (show ¬ (i.val = N + 2 ∧ j.val = 0) by omega),
          if_pos (show i.val = 0 ∧ j.val = N + 2 from ⟨hb, ha⟩), ← ha, hlS]
        cases s j <;> norm_num [pos]
    · rw [cycQ_nonadj s h1 h2, cycQ_nonadj s h2 h1]
      have hn1 := mt (hadj i j).2 h1
      have hn2 := mt (hadj j i).2 h2
      push Not at hn1 hn2
      rw [if_neg (show ¬ (j.val = i.val + 1) by omega), if_neg (show ¬ (i.val = j.val + 1) by omega),
        if_neg (show ¬ (i.val = N + 2 ∧ j.val = 0) by omega),
        if_neg (show ¬ (i.val = 0 ∧ j.val = N + 2) by omega)]
      norm_num [pos]

lemma prod_uS (n : ℕ) (s : Fin n → Bool) :
    ∏ k ∈ Finset.range n, uS n s k = (-1) ^ n * 2 ^ pcount s := by
  classical
  rw [← Fin.prod_univ_eq_prod_range]
  have : ∀ k : Fin n, uS n s k = (-1) * (if s k then 2 else 1) := by
    intro k; simp only [uS, dif_pos k.isLt, Fin.eta]; cases s k <;> norm_num
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma prod_lS (n : ℕ) (s : Fin n → Bool) :
    ∏ k ∈ Finset.range n, lS n s k = (-1) ^ n * 2 ^ (n - pcount s) := by
  classical
  rw [← Fin.prod_univ_eq_prod_range]
  have : ∀ k : Fin n, lS n s k = (-1) * (if s k then 1 else 2) := by
    intro k; simp only [lS, dif_pos k.isLt, Fin.eta]; cases s k <;> norm_num
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul]
  congr 2
  have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun b : Fin n => s b = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  unfold pcount; omega

/-- **The Coxeter polynomial of an `n`-cycle at `2`**: `2^n + 1 − 2^p − 2^(n−p)`. -/
theorem chi2_cycQ {n : ℕ} (hn : 3 ≤ n) (s : Fin n → Bool) :
    chi2 (cycQ n s) = 2 ^ n + 1 - 2 ^ pcount s - 2 ^ (n - pcount s) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  rw [chi2, chi2Mat_cycQ, cycM_det N _ _ (uS_mul_lS _ s), prod_uS, prod_lS]
  have hneg : ((-1 : ℤ) ^ N) ^ 2 = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨N, by ring⟩
  linear_combination (-(2 ^ pcount s + 2 ^ (N + 3 - pcount s) : ℤ)) * hneg

/-- `2^p + 2^(n−p)` determines `{p, n − p}`. -/
lemma pow_sum_lt {n a b : ℕ} (hab : a < b) (hb : 2 * b ≤ n) :
    2 ^ b + 2 ^ (n - b) < 2 ^ a + 2 ^ (n - a) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c + 1 := ⟨b - a - 1, by omega⟩
  have e1 : 2 ^ (n - a) = 2 ^ (n - (a + c + 1)) * 2 ^ (c + 1) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (a + c + 1) = 2 ^ a * 2 ^ (c + 1) := by rw [← pow_add]; congr 1
  have h3 : 2 ^ a < 2 ^ (n - (a + c + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : 2 ≤ 2 ^ (c + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e1, e2]; nlinarith

lemma pq_of_pow_sum {n p p' : ℕ} (hp : p ≤ n) (hp' : p' ≤ n)
    (h : 2 ^ p + 2 ^ (n - p) = 2 ^ p' + 2 ^ (n - p')) : p' = p ∨ p' = n - p := by
  -- reduce to `min`
  have hsym : ∀ q, q ≤ n → 2 ^ q + 2 ^ (n - q) = 2 ^ (min q (n - q)) + 2 ^ (n - min q (n - q)) := by
    intro q hq
    rcases le_total q (n - q) with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, show n - (n - q) = q by omega, add_comm]
  rw [hsym p hp, hsym p' hp'] at h
  set a := min p (n - p)
  set b := min p' (n - p')
  have ha : 2 * a ≤ n := by omega
  have hb : 2 * b ≤ n := by omega
  have hab : a = b := by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have := pow_sum_lt h1 hb; omega
    · exact h1
    · have := pow_sum_lt h1 ha; omega
  omega

/-- The value of `chi2` on an acyclic cycle determines `{p, n − p}`. -/
theorem pq_of_chi2 {n : ℕ} (hn : 3 ≤ n) {s s' : Fin n → Bool} (h : chi2 (cycQ n s) = chi2 (cycQ n s')) :
    pcount s' = pcount s ∨ pcount s' = n - pcount s := by
  rw [chi2_cycQ hn, chi2_cycQ hn] at h
  have hp := pcount_le s
  have hp' := pcount_le s'
  refine pq_of_pow_sum hp hp' ?_
  have : ((2 ^ pcount s + 2 ^ (n - pcount s) : ℕ) : ℤ) = ((2 ^ pcount s' + 2 ^ (n - pcount s') : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

end CKFin

end QuiverMutation
