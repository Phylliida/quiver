import QuiverMutation.LinAlg.Adjugate

/-!
# Samuelson's formula and the Berkowitz algorithm

For `A : Matrix (Fin (n+1)) (Fin (n+1)) R` write `A = [[a, r], [c, M]]` with `a = A 0 0`,
`r j = A 0 j.succ`, `c i = A i.succ 0` and `M = A.submatrix succ succ`.

* `charpoly_succ` (Samuelson): `χ_A = (X - a) χ_M - ∑_{k,i} r_k · adj(X·I − M)_{k i} · c_i`.
* `charpoly_coeff_succ`: with `q = χ_M` and `s_l = r ⬝ᵥ (M^l *ᵥ c)`,
  `χ_A.coeff k = q.coeff (k-1) - a * q.coeff k - ∑_{l < n - k} q.coeff (l+k+1) * s_l`
  (`q.coeff (k-1)` is written `(X * q).coeff k`, which is `0` for `k = 0`).
* `berk n A : List ℤ` is the division-free Berkowitz algorithm built on this recurrence, and
  `berk_eq`: `berk n A = (List.range (n+1)).map A.charpoly.coeff`.
-/

namespace QuiverMutation.LinAlg

open Matrix Polynomial

variable {R : Type*} [CommRing R]

lemma charmatrix_submatrix {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (A : Matrix m m R) (e : l → m) (he : Function.Injective e) :
    charmatrix (A.submatrix e e) = (charmatrix A).submatrix e e := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h; simp
  · rw [charmatrix_apply_ne _ _ _ h, submatrix_apply, submatrix_apply,
      charmatrix_apply_ne _ _ _ (he.ne h)]

lemma samuelson_term {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (k : Fin (m + 1)) :
    (-1) ^ (k.succ : ℕ) * charmatrix A 0 k.succ *
        det ((charmatrix A).submatrix Fin.succ k.succ.succAbove) =
      -∑ i : Fin (m + 1), C (A 0 k.succ) *
        adjugate (charmatrix (A.submatrix Fin.succ Fin.succ)) k i * C (A i.succ 0) := by
  rw [det_succ_column_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjugate_fin_succ_eq_det_submatrix, charmatrix_submatrix _ _ (Fin.succ_injective _)]
  have e1 : ((charmatrix A).submatrix Fin.succ k.succ.succAbove).submatrix i.succAbove Fin.succ
      = ((charmatrix A).submatrix Fin.succ Fin.succ).submatrix i.succAbove k.succAbove := by
    refine Matrix.ext fun r l => ?_
    simp [Fin.succ_succAbove_succ]
  have e2 : (charmatrix A).submatrix Fin.succ k.succ.succAbove i 0 = -C (A i.succ 0) := by
    rw [submatrix_apply, Fin.succ_succAbove_zero, charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i)]
  have e3 : charmatrix A 0 k.succ = -C (A 0 k.succ) :=
    charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero k).symm
  rw [e1, e2, e3, Fin.val_succ]
  ring

variable {n : ℕ}

/-- **Samuelson's formula.** -/
theorem charpoly_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.charpoly = (X - C (A 0 0)) * (A.submatrix Fin.succ Fin.succ).charpoly -
      ∑ k : Fin n, ∑ i : Fin n, C (A 0 k.succ) *
        adjugate (charmatrix (A.submatrix Fin.succ Fin.succ)) k i * C (A i.succ 0) := by
  rw [charpoly, det_succ_row_zero, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero, charpoly,
      charmatrix_submatrix _ _ (Fin.succ_injective _)]
  · rcases n with _ | m
    · simp
    · exact Finset.sum_congr rfl fun k _ => samuelson_term A k

lemma dot_adj_sum {m : ℕ} (r c : Fin m → R) (M : Matrix (Fin m) (Fin m) R) (w : ℕ → R)
    (s : Finset ℕ) :
    ∑ k : Fin m, ∑ i : Fin m, r k * (∑ l ∈ s, w l • M ^ l) k i * c i =
      ∑ l ∈ s, w l * (r ⬝ᵥ (M ^ l *ᵥ c)) := by
  calc _ = ∑ k : Fin m, ∑ l ∈ s, ∑ i : Fin m, r k * (w l * (M ^ l) k i) * c i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ l ∈ s, ∑ k : Fin m, ∑ i : Fin m, r k * (w l * (M ^ l) k i) * c i := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          ring

/-- **The Berkowitz recurrence** for the coefficients of the characteristic polynomial. -/
theorem charpoly_coeff_succ [Nontrivial R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) :
    A.charpoly.coeff k = (X * (A.submatrix Fin.succ Fin.succ).charpoly).coeff k
      - A 0 0 * (A.submatrix Fin.succ Fin.succ).charpoly.coeff k
      - ∑ l ∈ Finset.range (n - k), (A.submatrix Fin.succ Fin.succ).charpoly.coeff (l + k + 1) *
          ((fun j => A 0 j.succ) ⬝ᵥ ((A.submatrix Fin.succ Fin.succ) ^ l *ᵥ fun i => A i.succ 0)) := by
  rw [charpoly_succ, coeff_sub, sub_mul, coeff_sub, coeff_C_mul]
  congr 1
  simp only [finset_sum_coeff, coeff_C_mul, coeff_mul_C, coeff_adjugate_charmatrix]
  rw [← dot_adj_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [adjCoeff, Fintype.card_fin]

/-! ### The algorithm -/

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma getD_range_map {α : Type*} (f : ℕ → α) (d : α) (N j : ℕ) (hj : j < N) :
    ((List.range N).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

lemma getD_range_map_of_vanish {M : Type*} [Zero M] (f : ℕ → M) (N j : ℕ)
    (hf : ∀ j, N ≤ j → f j = 0) : ((List.range N).map f).getD j 0 = f j := by
  by_cases hj : j < N
  · exact getD_range_map f 0 N j hj
  · rw [hf j (by omega)]
    simp [List.getD_eq_getElem?_getD, hj]

/-- The scalars `s_l = r ⬝ᵥ (M^l *ᵥ c)`, `l < n`. -/
def krylov (M : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n → ℤ) : List ℤ :=
  (List.range n).map fun l => r ⬝ᵥ (M ^ l *ᵥ c)

/-- One Berkowitz step: from the coefficients `q` of `χ_M` (`M` of size `n`), the scalars `s`
and the corner `a`, the coefficients of `χ_A` (`A` of size `n + 1`). -/
def berkStep (n : ℕ) (a : ℤ) (q s : List ℤ) : List ℤ :=
  (List.range (n + 2)).map fun k =>
    (0 :: q).getD k 0 - a * q.getD k 0 -
      ((List.range (n - k)).map fun l => q.getD (l + k + 1) 0 * s.getD l 0).sum

/-- **The Berkowitz algorithm**: the coefficient list `[p_0, …, p_n]` of `χ_A`. -/
def berk : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → List ℤ
  | 0, _ => [1]
  | n + 1, A =>
    berkStep n (A 0 0) (berk n (A.submatrix Fin.succ Fin.succ))
      (krylov (A.submatrix Fin.succ Fin.succ) (fun j => A 0 j.succ) (fun i => A i.succ 0))

lemma getD_charpoly_coeff (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) :
    ((List.range (n + 1)).map A.charpoly.coeff).getD j 0 = A.charpoly.coeff j :=
  getD_range_map_of_vanish _ _ _ fun j hj =>
    charpoly_coeff_eq_zero A (by simpa using hj)

lemma getD_cons_charpoly_coeff (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) :
    (0 :: (List.range (n + 1)).map A.charpoly.coeff).getD j 0 = (X * A.charpoly).coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [List.getD_cons_succ, getD_charpoly_coeff, coeff_X_mul]

/-- **Correctness of the Berkowitz algorithm.** -/
theorem berk_eq : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    berk n A = (List.range (n + 1)).map A.charpoly.coeff
  | 0, A => by simp [berk, charpoly_isEmpty]
  | n + 1, A => by
    rw [berk, berk_eq n, berkStep]
    refine List.map_congr_left fun k _ => ?_
    rw [charpoly_coeff_succ, list_sum_range, getD_cons_charpoly_coeff, getD_charpoly_coeff]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [getD_charpoly_coeff, krylov, getD_range_map _ _ _ _ (by simp at hl; omega)]

theorem berk_getD (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    (berk n A).getD k 0 = A.charpoly.coeff k := by
  rw [berk_eq, getD_charpoly_coeff]

theorem berk_length (A : Matrix (Fin n) (Fin n) ℤ) : (berk n A).length = n + 1 := by
  simp [berk_eq]

end QuiverMutation.LinAlg
