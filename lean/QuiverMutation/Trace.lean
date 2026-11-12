import QuiverMutation.Coxeter

/-!
# The trace bound (writeup Lemma `trace`)

For an upper labelled acyclic quiver `Q` with Coxeter matrix `Φ_Q`,
`Σ_{i<j} b_ij² ≤ n + tr Φ_Q`.

Proof (as in the writeup): write `U = 1 - N` with `N ≥ 0` strictly upper triangular. Then
`X = Σ_{k<n} N^k` is an entrywise nonnegative inverse of `U` with `X_ij ≥ b_ij` for `i < j`, and
`Φ = -X Uᵀ`, so `tr Φ = -Σ_ij X_ij U_ij = -n + Σ_{i<j} X_ij b_ij ≥ -n + Σ_{i<j} b_ij²`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `N = 1 - U(B, id)`: `b_ij` above the diagonal, `0` elsewhere. -/
def strictUpper (B : Mat n) : Mat n := fun i j => if i < j then B i j else 0

lemma companion_eq_one_sub (B : Mat n) : companion B = 1 - strictUpper B := by
  ext i j
  simp only [companion, strictUpper, sub_apply, one_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ne_of_lt h, h]
  · simp
  · simp [ne_of_gt h, not_lt_of_gt h]

lemma strictUpper_nonneg {B : Mat n} (hup : UpperLabelled B) (i j : Fin n) :
    0 ≤ strictUpper B i j := by
  unfold strictUpper; split_ifs with h
  · exact hup i j h
  · exact le_rfl

lemma strictUpper_pow_nonneg {B : Mat n} (hup : UpperLabelled B) (k : ℕ) (i j : Fin n) :
    0 ≤ (strictUpper B ^ k) i j := by
  induction k generalizing j with
  | zero => simp only [pow_zero, one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (strictUpper_nonneg hup l j)

lemma strictUpper_pow_eq_zero (B : Mat n) (k : ℕ) (i j : Fin n) (h : j.val < i.val + k) :
    (strictUpper B ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, one_apply]
    rw [if_neg]; intro e; subst e; omega
  | succ k ih =>
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < i.val + k
    · rw [ih l hl, zero_mul]
    · have : ¬ l < j := by rw [Fin.lt_def]; omega
      simp [strictUpper, this]

/-- The explicit inverse `X = Σ_{k<n} N^k` of `U(B, id)`. -/
def companionInv (B : Mat n) : Mat n := ∑ k ∈ Finset.range n, strictUpper B ^ k

lemma companionInv_mul (B : Mat n) : companionInv B * companion B = 1 := by
  rw [companion_eq_one_sub, companionInv, geom_sum_mul_neg]
  have : strictUpper B ^ n = 0 := by
    ext i j; exact strictUpper_pow_eq_zero B n i j (by omega)
  simp [this]

lemma companionInv_nonneg {B : Mat n} (hup : UpperLabelled B) (i j : Fin n) :
    0 ≤ companionInv B i j := by
  rw [companionInv, Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ => strictUpper_pow_nonneg hup k i j

lemma companionInv_diag (B : Mat n) (i : Fin n) : companionInv B i i = 1 := by
  have hn : 0 < n := Fin.pos i
  rw [companionInv, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; exact strictUpper_pow_eq_zero B k i i (by omega)
  · simp [hn]

lemma companionInv_ge {B : Mat n} (hup : UpperLabelled B) {i j : Fin n} (h : i < j) :
    B i j ≤ companionInv B i j := by
  have hn : 1 < n := by have := j.isLt; rw [Fin.lt_def] at h; omega
  rw [companionInv, Matrix.sum_apply]
  have := Finset.single_le_sum (f := fun k => (strictUpper B ^ k) i j)
    (fun k _ => strictUpper_pow_nonneg hup k i j) (Finset.mem_range.2 hn)
  simpa [strictUpper, h] using this

/-- **Writeup Lemma `trace`**: `Σ_{i<j} b_ij² ≤ n + tr Φ` for an upper labelled acyclic quiver. -/
theorem sum_sq_le_trace {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    ∑ i, ∑ j, (if i < j then B i j ^ 2 else 0) ≤ n + trace (coxeter B) := by
  set U := companion B
  set X := companionInv B
  have hΦ : coxeter B = -(X * Uᵀ) := by
    calc coxeter B = X * U * coxeter B := by rw [companionInv_mul, Matrix.one_mul]
      _ = -(X * Uᵀ) := by rw [Matrix.mul_assoc, companion_mul_coxeter hskew hup, Matrix.mul_neg]
  have htr : trace (coxeter B) = -∑ i, ∑ j, X i j * U i j := by
    rw [hΦ, trace_neg]; simp [trace, mul_apply]
  -- termwise: `X_ij U_ij ≤ [i = j] - [i < j] b_ij²`
  have hterm : ∀ i j, X i j * U i j ≤
      (if i = j then 1 else 0) - (if i < j then B i j ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have h1 := companionInv_ge hup h
      have h2 := hup i j h
      simp only [U, companion, if_neg (ne_of_lt h), if_pos h]
      nlinarith
    · simp [U, companion, X, companionInv_diag]
    · simp [U, companion, ne_of_gt h, not_lt_of_gt h]
  have hsum : ∑ i, ∑ j, X i j * U i j ≤
      ∑ i, ∑ j, ((if i = j then 1 else 0) - (if i < j then B i j ^ 2 else 0)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [htr]
  linarith

end QuiverMutation
