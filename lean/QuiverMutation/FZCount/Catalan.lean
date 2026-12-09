import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Algebra.BigOperators.Intervals

/-!
# FZCOUNT, Catalan identities behind the cluster recursions

* `catalan_rec`: `(n+2) C_{n+1} = 2(2n+1) C_n`;
* `catalan_conv`: `C_{N+1} = Σ_{j ≤ N} C_j C_{N-j}`;
* `typeA_identity`: `Σ_{i=0}^{m} (m+2-i) C_{i+1} C_{m+1-i} = (m+1) C_{m+2}` (the `A_n` recursion,
  [YGA, proof of Prop. 3.9]);
* `typeD_identity`: `Σ_{j=1}^{n-2} C_j (3(n-j)-2) C_{n-j-1} + 2 C_n = (3n-2) C_{n-1}` (the `D_n` recursion).
-/

open Finset

lemma catalan_rec (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * Nat.centralBinom (n + 1) := by rw [← h1]
      _ = 2 * (2 * n + 1) * Nat.centralBinom n := h3
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

lemma catalan_conv (N : ℕ) : catalan (N + 1) = ∑ j ∈ range (N + 1), catalan j * catalan (N - j) := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun j => catalan j * catalan (N - j))]

/-- The `A_n` identity. -/
theorem typeA_identity (m : ℕ) :
    ∑ i ∈ range (m + 1), (m + 2 - i) * catalan (i + 1) * catalan (m + 1 - i) = (m + 1) * catalan (m + 2) := by
  set a : ℕ → ℕ := fun i => catalan (i + 1) * catalan (m + 1 - i) with ha
  have hsym : ∀ i ∈ range (m + 1), a (m - i) = a i := by
    intro i hi; rw [mem_range] at hi
    simp only [ha]; rw [show m - i + 1 = m + 1 - i by omega, show m + 1 - (m - i) = i + 1 by omega, mul_comm]
  have hS1 : ∑ i ∈ range (m + 1), (m + 2 - i) * catalan (i + 1) * catalan (m + 1 - i) =
      ∑ i ∈ range (m + 1), (m + 2 - i) * a i := by
    refine sum_congr rfl fun i _ => ?_; simp only [ha]; ring
  have hrefl : ∑ i ∈ range (m + 1), (m + 2 - i) * a i = ∑ i ∈ range (m + 1), (i + 2) * a i := by
    rw [← sum_range_reflect (fun i => (i + 2) * a i) (m + 1)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [show m + 1 - 1 - i = m - i by omega]
    rw [hsym i (mem_range.2 hi)]
    congr 1; omega
  -- the sum `A`
  have hA : ∑ i ∈ range (m + 1), a i + 2 * catalan (m + 2) = catalan (m + 3) := by
    have h := catalan_conv (m + 2)
    rw [sum_range_succ, sum_range_succ'] at h
    simp only [Nat.sub_self, catalan_zero, mul_one, Nat.sub_zero, one_mul] at h
    rw [h, show ∑ i ∈ range (m + 1), catalan (i + 1) * catalan (m + 2 - (i + 1)) =
        ∑ i ∈ range (m + 1), a i from
      sum_congr rfl fun i _ => by simp only [ha]; rw [show m + 2 - (i + 1) = m + 1 - i by omega]]
    ring
  have hrec := catalan_rec (m + 2)
  have hsum : 2 * ∑ i ∈ range (m + 1), (m + 2 - i) * a i = (m + 4) * ∑ i ∈ range (m + 1), a i := by
    have e : ∑ i ∈ range (m + 1), (m + 2 - i) * a i + ∑ i ∈ range (m + 1), (i + 2) * a i =
        (m + 4) * ∑ i ∈ range (m + 1), a i := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [← add_mul]; congr 1; omega
    rw [← hrefl] at e; rw [← e]; ring
  rw [hS1]
  have key : 2 * ∑ i ∈ range (m + 1), (m + 2 - i) * a i = 2 * ((m + 1) * catalan (m + 2)) := by
    rw [hsum]
    zify at hA hrec ⊢
    nlinarith [hA, hrec]
  omega

/-- The `D_n` identity (`n ≥ 4`), in the form used by the recursion. -/
theorem typeD_identity (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ Ico 1 (n - 1), catalan j * ((3 * (n - j) - 2) * catalan (n - j - 1)) + 2 * catalan n =
      (3 * n - 2) * catalan (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  set c : ℕ → ℤ := fun j => (catalan j : ℤ) * catalan (k - j) with hc
  have hsym : ∀ j ∈ range (k + 1), c (k - j) = c j := by
    intro j hj; rw [mem_range] at hj
    simp only [hc]; rw [show k - (k - j) = j by omega, mul_comm]
  have hconv : ∑ j ∈ range (k + 1), c j = catalan (k + 1) := by
    rw [catalan_conv k]; push_cast; rfl
  have hweight : 2 * ∑ j ∈ range (k + 1), (j : ℤ) * c j = k * ∑ j ∈ range (k + 1), c j := by
    have hr : ∑ j ∈ range (k + 1), (j : ℤ) * c j = ∑ j ∈ range (k + 1), ((k : ℤ) - j) * c j := by
      rw [← sum_range_reflect (fun j => (j : ℤ) * c j) (k + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [show k + 1 - 1 - j = k - j by omega]
      rw [hsym j (mem_range.2 hj)]
      push_cast [show j ≤ k by omega]; ring
    have : ∑ j ∈ range (k + 1), (j : ℤ) * c j + ∑ j ∈ range (k + 1), ((k : ℤ) - j) * c j =
        k * ∑ j ∈ range (k + 1), c j := by
      rw [← sum_add_distrib, mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    linarith
  -- split the full weighted sum
  have hsplit : ∑ j ∈ range (k + 1), (3 * ((k : ℤ) + 1) - 2 - 3 * j) * c j =
      (3 * k + 1) * catalan k + ∑ j ∈ Ico 1 k, (3 * ((k : ℤ) + 1) - 2 - 3 * j) * c j + catalan k := by
    rw [sum_range_succ, ← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ k),
      Nat.Ico_succ_singleton, sum_singleton]
    simp only [hc, Nat.sub_zero, Nat.sub_self, catalan_zero, Nat.cast_one, mul_one, one_mul, Nat.cast_zero,
      mul_zero, sub_zero]
    ring
  have hL : ∑ j ∈ Ico 1 k, (catalan j : ℤ) * (((3 * (k + 1 - j) - 2 : ℕ) : ℤ) * (catalan (k + 1 - j - 1) : ℤ)) =
      ∑ j ∈ Ico 1 k, (3 * ((k : ℤ) + 1) - 2 - 3 * j) * c j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [show k + 1 - j - 1 = k - j by omega, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    simp only [hc]; push_cast; ring
  have e3 : ∑ j ∈ range (k + 1), (3 * ((k : ℤ) + 1) - 2 - 3 * j) * c j =
      (3 * ((k : ℤ) + 1) - 2) * ∑ j ∈ range (k + 1), c j - 3 * ∑ j ∈ range (k + 1), (j : ℤ) * c j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_; ring
  have hrec := catalan_rec k
  apply Nat.cast_injective (R := ℤ)
  push_cast [show 2 ≤ 3 * (k + 1) by omega]
  rw [hL]
  have hrec' : ((k : ℤ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by exact_mod_cast hrec
  rw [hconv] at hweight e3
  nlinarith [hweight, hrec', hsplit, e3]
