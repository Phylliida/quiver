import Mathlib

/-!
# A fast, verified decimal printer for big integers

`Nat.repr` (`toString`) is quadratic in the number of digits (one bignum division by `10` per digit), which
made JSON rendering the bottleneck of `lake exe collatzquiver` for entries with thousands of digits.
Here the digits are produced by divide and conquer (`n = q · 10^k + r` with `k ≈ half the digits`), and
proven equal to the standard ones:

* `padDigits k r`: the last `k` digits of `r` (leading zeros included);
* `toDigits_mul_pow_add : toDigits 10 (q * 10^k + r) = toDigits 10 q ++ padDigits k r` (`0 < q`, `r < 10^k`);
* `padDigits_add : padDigits (a + b) r = padDigits a (r / 10^b) ++ padDigits b (r % 10^b)`;
* `padFast`, `digitsFast` with **`digitsFast_eq : digitsFast n = Nat.toDigits 10 n`**;
* **`natReprFast_eq : natReprFast n = toString n`**, **`intReprFast_eq : intReprFast z = toString z`**.
-/

namespace Collatz.Decimal

/-- The last `k` decimal digits of `r`, with leading zeros. -/
def padDigits : ℕ → ℕ → List Char
  | 0, _ => []
  | k + 1, r => padDigits k (r / 10) ++ [Nat.digitChar (r % 10)]

theorem toDigits_mul_pow_add (k : ℕ) : ∀ q r : ℕ, 0 < q → r < 10 ^ k →
    Nat.toDigits 10 (q * 10 ^ k + r) = Nat.toDigits 10 q ++ padDigits k r := by
  induction k with
  | zero =>
    intro q r _ hr
    have : r = 0 := by simpa using hr
    subst this
    simp [padDigits]
  | succ k ih =>
    intro q r hq hr
    have h1 : q * 10 ^ (k + 1) + r = 10 * (q * 10 ^ k + r / 10) + r % 10 := by
      conv_lhs => rw [← Nat.div_add_mod r 10]
      ring
    have hpos : 0 < q * 10 ^ k + r / 10 := by positivity
    have hr' : r / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rwa [pow_succ] at hr
    rw [h1, ← Nat.toDigits_append_toDigits (by norm_num) hpos (Nat.mod_lt _ (by norm_num)),
      ih q (r / 10) hq hr', Nat.toDigits_of_lt_base (Nat.mod_lt _ (by norm_num)), padDigits,
      List.append_assoc]

theorem padDigits_add (b : ℕ) : ∀ a r : ℕ,
    padDigits (a + b) r = padDigits a (r / 10 ^ b) ++ padDigits b (r % 10 ^ b) := by
  induction b with
  | zero => intro a r; simp [padDigits]
  | succ b ih =>
    intro a r
    rw [← Nat.add_assoc, padDigits, ih, padDigits, List.append_assoc, Nat.div_div_eq_div_mul,
      pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ← pow_succ']

/-- `padDigits k r` by halving `k`. -/
def padFast (k r : ℕ) : List Char :=
  if k ≤ 32 then padDigits k r
  else padFast (k - k / 2) (r / 10 ^ (k / 2)) ++ padFast (k / 2) (r % 10 ^ (k / 2))
termination_by k
decreasing_by all_goals omega

theorem padFast_eq (k r : ℕ) : padFast k r = padDigits k r := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
  rw [padFast]
  split_ifs with h
  · rfl
  · rw [ih _ (by omega), ih _ (by omega), ← padDigits_add, Nat.sub_add_cancel (by omega)]

/-- `Nat.toDigits 10 n` by splitting off the low half of the digits. -/
def digitsFast (n : ℕ) : List Char :=
  if n < 10 ^ 32 then Nat.toDigits 10 n
  else if _h : 0 < Nat.log2 n * 3 / 20 ∧ 0 < n / 10 ^ (Nat.log2 n * 3 / 20) then
    digitsFast (n / 10 ^ (Nat.log2 n * 3 / 20)) ++
      padFast (Nat.log2 n * 3 / 20) (n % 10 ^ (Nat.log2 n * 3 / 20))
  else Nat.toDigits 10 n
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by norm_num))

theorem digitsFast_eq (n : ℕ) : digitsFast n = Nat.toDigits 10 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [digitsFast]
  split_ifs with h1 h2
  · rfl
  · have hlt : n / 10 ^ (Nat.log2 n * 3 / 20) < n :=
      Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by norm_num))
    rw [ih _ hlt, padFast_eq, ← toDigits_mul_pow_add _ _ _ h2.2 (Nat.mod_lt _ (by positivity)),
      Nat.div_add_mod']
  · rfl

/-- `toString n`, fast. -/
def natReprFast (n : ℕ) : String := String.ofList (digitsFast n)

theorem natReprFast_eq (n : ℕ) : natReprFast n = toString n := by
  rw [natReprFast, digitsFast_eq]
  rfl

/-- `toString z`, fast. -/
def intReprFast : ℤ → String
  | Int.ofNat m => natReprFast m
  | Int.negSucc m => "-" ++ natReprFast (m + 1)

theorem intReprFast_eq (z : ℤ) : intReprFast z = toString z := by
  cases z with
  | ofNat m => rw [intReprFast, natReprFast_eq]; rfl
  | negSucc m => rw [intReprFast, natReprFast_eq]; rfl

end Collatz.Decimal

/- Checks: `(true, true, 4301)`. -/
#eval (Collatz.Decimal.intReprFast (-(3 ^ 9000 + 17)) == toString (-(3 ^ 9000 + 17 : ℤ)),
  Collatz.Decimal.natReprFast (10 ^ 4300) == toString (10 ^ 4300),
  (Collatz.Decimal.natReprFast (10 ^ 4300)).length)

/-
Axiom check (`lean/scratch-CZ/Axioms3.lean`, 2026-11-30): `intReprFast_eq` depend on
[propext, Classical.choice, Quot.sound].
-/
