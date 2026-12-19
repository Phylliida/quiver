import QuiverMutation.Paper.TimeD.CostOps

/-!
# The fast-multiplication bill (Remark 8.4, last claim)

Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), Remark 8.4 (`rem:cost`), last sentence:
"Fast integer multiplication lowers the bound for the algorithm as stated to `Õ(n²³λ³)`."

* `fastBill a b = (a + b) · (⌊log₂(a + b)⌋ + 1)`: the cost model for multiplying (or dividing) an `a`-bit integer by a
  `b`-bit integer with fast integer multiplication, of the order `O(N log N)` (`N = a + b`) of
  D. Harvey and J. van der Hoeven, *Integer multiplication in time O(n log n)*, Ann. of Math. (2) 193 (2021),
  no. 2, 563–617 (division costs the same order by Newton iteration). It is a *definition* of the charge, used in
  place of the schoolbook charge `mulBill a b = a · b` of Theorem 8.3; all other charges (additions, comparisons,
  bookkeeping) are those of `Paper/TimeD/Defs.lean`.
* `monoBill_fastBill`: it is monotone in both arguments, so PAPG's general cost lemma `descentG_cost_le` applies.
* Elementary estimates for `⌊log₂⌋` (`Nat.log 2`) used for the bounds.
-/

namespace QuiverMutation.Paper

/-- **The fast-multiplication bill**: multiplying an `a`-bit by a `b`-bit integer is charged
`(a + b) · (⌊log₂(a + b)⌋ + 1)` bit operations: the order `O(N log N)`, `N = a + b`, of Harvey and van der Hoeven,
"Integer multiplication in time O(n log n)", Ann. of Math. 193 (2021). This is the cost model of the last claim of
Remark 8.4. -/
def fastBill (a b : ℕ) : ℕ := (a + b) * (Nat.log 2 (a + b) + 1)

/-- The fast bill is monotone in both arguments. -/
lemma monoBill_fastBill : MonoBill fastBill := by
  intro a a' b b' ha hb
  unfold fastBill
  have h1 : a + b ≤ a' + b' := by omega
  exact Nat.mul_le_mul h1 (Nat.succ_le_succ (Nat.log_mono_right h1))

/-! ### `⌊log₂⌋` estimates -/

lemma lt_two_pow_log (x : ℕ) : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x

lemma log_le_of_lt_two_pow {y k : ℕ} (h : y < 2 ^ (k + 1)) : Nat.log 2 y ≤ k := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (Nat.pos_iff_ne_zero.1 hy) h
    omega

lemma log_mono {a b : ℕ} (h : a ≤ b) : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right h

/-- `⌊log₂(ab)⌋ + 1 ≤ (⌊log₂ a⌋ + 1) + (⌊log₂ b⌋ + 1)`. -/
lemma log_mul_le (a b : ℕ) : Nat.log 2 (a * b) + 1 ≤ (Nat.log 2 a + 1) + (Nat.log 2 b + 1) := by
  have ha := lt_two_pow_log a
  have hb := lt_two_pow_log b
  have : a * b < 2 ^ ((Nat.log 2 a + Nat.log 2 b + 1) + 1) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ ((Nat.log 2 a + Nat.log 2 b + 1) + 1) := by rw [← pow_add]; ring_nf
  have := log_le_of_lt_two_pow this
  omega

/-- `⌊log₂(a + b)⌋ + 1 ≤ (⌊log₂ a⌋ + 1) + (⌊log₂ b⌋ + 1)`. -/
lemma log_add_le (a b : ℕ) : Nat.log 2 (a + b) + 1 ≤ (Nat.log 2 a + 1) + (Nat.log 2 b + 1) := by
  have ha := lt_two_pow_log a
  have hb := lt_two_pow_log b
  set la := Nat.log 2 a
  set lb := Nat.log 2 b
  have h1 : 2 ^ (la + 1) ≤ 2 ^ (la + lb + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (lb + 1) ≤ 2 ^ (la + lb + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : a + b < 2 ^ ((la + lb + 1) + 1) := by rw [pow_succ]; omega
  have := log_le_of_lt_two_pow this
  omega

/-- `⌊log₂(x^k)⌋ + 1 ≤ k(⌊log₂ x⌋ + 1)` for `k ≥ 1`. -/
lemma log_pow_le (x : ℕ) {k : ℕ} (hk : 1 ≤ k) : Nat.log 2 (x ^ k) + 1 ≤ k * (Nat.log 2 x + 1) := by
  have hx := lt_two_pow_log x
  have h1 : 1 ≤ k * (Nat.log 2 x + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hlt : x ^ k < 2 ^ ((k * (Nat.log 2 x + 1) - 1) + 1) := by
    have e : k * (Nat.log 2 x + 1) - 1 + 1 = (Nat.log 2 x + 1) * k := by
      rw [Nat.sub_add_cancel h1, mul_comm]
    rw [e, pow_mul]
    exact Nat.pow_lt_pow_left hx (by omega)
  have h2 := log_le_of_lt_two_pow hlt
  omega

/-- `x ↦ x(⌊log₂ x⌋ + 1)` is subadditive up to the factor `3`. -/
lemma xlog_add_le (a b : ℕ) :
    (a + b) * (Nat.log 2 (a + b) + 1) ≤ 3 * (a * (Nat.log 2 a + 1) + b * (Nat.log 2 b + 1)) := by
  have h := log_add_le a b
  set la := Nat.log 2 a
  set lb := Nat.log 2 b
  have h1 : (a + b) * (Nat.log 2 (a + b) + 1) ≤ (a + b) * ((la + 1) + (lb + 1)) := Nat.mul_le_mul_left _ h
  have e : (a + b) * ((la + 1) + (lb + 1)) =
      a * (la + 1) + a * (lb + 1) + b * (la + 1) + b * (lb + 1) := by ring
  rcases le_total a b with hab | hab
  · have hl : la ≤ lb := log_mono hab
    have h2 : a * (lb + 1) ≤ b * (lb + 1) := Nat.mul_le_mul_right _ hab
    have h3 : b * (la + 1) ≤ b * (lb + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hl : lb ≤ la := log_mono hab
    have h2 : b * (la + 1) ≤ a * (la + 1) := Nat.mul_le_mul_right _ hab
    have h3 : a * (lb + 1) ≤ a * (la + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Comparison with the schoolbook bill: `fastBill a b ≤ 2ab(⌊log₂(a + b)⌋ + 1)` for `a, b ≥ 1`. -/
lemma fastBill_le_mulBill {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    fastBill a b ≤ 2 * mulBill a b * (Nat.log 2 (a + b) + 1) := by
  unfold fastBill mulBill
  have : a + b ≤ 2 * (a * b) := by nlinarith
  calc (a + b) * (Nat.log 2 (a + b) + 1) ≤ 2 * (a * b) * (Nat.log 2 (a + b) + 1) := Nat.mul_le_mul_right _ this
    _ = 2 * (a * b) * (Nat.log 2 (a + b) + 1) := rfl

end QuiverMutation.Paper
