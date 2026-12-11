import QuiverMutation.SpecBounds.Endpoint

/-!
# The certificate exponent from the endpoint bound (R15.3, "Exponent")

With `H = n!(2(β+1))ⁿ` (`Hb n β`) and `b = ⌈log₂ H⌉` (`bH n β`), the endpoint threshold `H^{3n} < ρ^{2m}`
(`Endpoint.endpoint_ratio` bounds every endpoint `|λ₋(e_k)/λ₊(e_k)|` by `H^{3n−2}`) is met by

* `m = ⌈13 n b / 2⌉` once `ρ ≥ 1.1762` (Lehmer's number `λ_L ≈ 1.17628`, McMullen): `least_ethr_le_lehmer`;
* `m = 241 n b` once `ρ ≥ 1 + 1/231` (the classification-free gap): `least_ethr_le_gap`. This uses
  `(232/231)^{482} > 8`, not Bernoulli.

`bH_le`: `b ≤ n (size n + size β + 1)`, so the exponent is `≤ 7 n² (size n + size β + 1)` (`least_ethr_le_poly`).
-/

namespace QuiverMutation

namespace Endpoint

/-- `b = ⌈log₂ H⌉`. -/
def bH (n β : ℕ) : ℕ := Nat.clog 2 (Hb n β)

lemma Hb_le_two_pow (n β : ℕ) : Hb n β ≤ 2 ^ bH n β := Nat.le_pow_clog (by norm_num) _

lemma two_le_Hb {n : ℕ} (hn : 1 ≤ n) (β : ℕ) : 2 ≤ Hb n β := by
  unfold Hb
  have h1 : 1 ≤ n.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : 2 ≤ (2 * (β + 1)) ^ n :=
    calc 2 ≤ 2 * (β + 1) := by omega
      _ = (2 * (β + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (β + 1)) ^ n := Nat.pow_le_pow_right (by omega) hn
  nlinarith

lemma one_le_bH {n : ℕ} (hn : 1 ≤ n) (β : ℕ) : 1 ≤ bH n β :=
  Nat.clog_pos (by norm_num) (by have := two_le_Hb hn β; omega)

/-- `⌈log₂ H⌉ ≤ n (size n + size β + 1)`. -/
theorem bH_le (n β : ℕ) : bH n β ≤ n * (Nat.size n + Nat.size β + 1) := by
  apply Nat.clog_le_of_le_pow
  unfold Hb
  have h1 : n.factorial ≤ (2 ^ Nat.size n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_size_self n).le n)
  have h2 : 2 * (β + 1) ≤ 2 ^ (Nat.size β + 1) := by
    rw [pow_succ]; have := Nat.lt_size_self β; omega
  calc n.factorial * (2 * (β + 1)) ^ n ≤ (2 ^ Nat.size n) ^ n * (2 ^ (Nat.size β + 1)) ^ n :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 n)
    _ = 2 ^ (n * (Nat.size n + Nat.size β + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

/-- **The endpoint threshold from a power bound**: `8 < ρ^a` and `a n b ≤ 2m` give `H^{3n} < ρ^{2m}`. -/
theorem thr_of_pow {ρ : ℝ} (hρ : 1 ≤ ρ) {a : ℕ} (h8 : (8 : ℝ) < ρ ^ a) {n β m : ℕ} (hn : 1 ≤ n)
    (hm : a * (n * bH n β) ≤ 2 * m) : (Hb n β : ℝ) ^ (3 * n) < ρ ^ (2 * m) := by
  have hH : (Hb n β : ℝ) ≤ 2 ^ bH n β := by exact_mod_cast Hb_le_two_pow n β
  have hk : n * bH n β ≠ 0 := Nat.mul_ne_zero (by omega) (by have := one_le_bH hn β; omega)
  calc (Hb n β : ℝ) ^ (3 * n) ≤ ((2 : ℝ) ^ bH n β) ^ (3 * n) := pow_le_pow_left₀ (by positivity) hH _
    _ = (8 : ℝ) ^ (n * bH n β) := by
        rw [← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; congr 1; ring
    _ < (ρ ^ a) ^ (n * bH n β) := pow_lt_pow_left₀ h8 (by norm_num) hk
    _ = ρ ^ (a * (n * bH n β)) := by rw [← pow_mul]
    _ ≤ ρ ^ (2 * m) := pow_le_pow_right₀ hρ hm

lemma eight_lt_lehmer_pow {ρ : ℝ} (hρ : 1.1762 < ρ) : (8 : ℝ) < ρ ^ 13 :=
  calc (8 : ℝ) < 1.1762 ^ 13 := by norm_num
    _ ≤ ρ ^ 13 := pow_le_pow_left₀ (by norm_num) hρ.le 13

lemma eight_lt_gap_pow {ρ : ℝ} (hρ : 1 + 1 / 231 ≤ ρ) : (8 : ℝ) < ρ ^ 482 :=
  calc (8 : ℝ) < (1 + 1 / 231) ^ 482 := by
        rw [show (1 : ℝ) + 1 / 231 = 232 / 231 by norm_num, div_pow, lt_div_iff₀ (by positivity)]
        have h : (8 * 231 ^ 482 : ℕ) < 232 ^ 482 := by decide
        exact_mod_cast h
    _ ≤ ρ ^ 482 := pow_le_pow_left₀ (by norm_num) hρ 482

/-- **Least endpoint exponent, Lehmer gap**: for `ρ > 1.1762` the least `m` with `H^{3n} < ρ^{2m}` is
`≤ ⌈13 n ⌈log₂ H⌉ / 2⌉`. -/
theorem least_ethr_le_lehmer {n β : ℕ} {ρ : ℝ} (hρ : 1.1762 < ρ) (hn : 1 ≤ n) :
    ∃ hex : ∃ m, (Hb n β : ℝ) ^ (3 * n) < ρ ^ (2 * m), Nat.find hex ≤ (13 * (n * bH n β) + 1) / 2 := by
  classical
  have h := thr_of_pow (by linarith) (eight_lt_lehmer_pow hρ) (β := β) (m := (13 * (n * bH n β) + 1) / 2)
    hn (by omega)
  exact ⟨⟨_, h⟩, Nat.find_min' _ h⟩

/-- **Least endpoint exponent, `1/231` gap** (the paper's constant, without the `+1`): for `ρ ≥ 1 + 1/231`
the least `m` with `H^{3n} < ρ^{2m}` is `≤ 241 n ⌈log₂ H⌉`. -/
theorem least_ethr_le_gap {n β : ℕ} {ρ : ℝ} (hρ : 1 + 1 / 231 ≤ ρ) (hn : 1 ≤ n) :
    ∃ hex : ∃ m, (Hb n β : ℝ) ^ (3 * n) < ρ ^ (2 * m), Nat.find hex ≤ 241 * n * bH n β := by
  classical
  have h := thr_of_pow (by linarith) (eight_lt_gap_pow hρ) (β := β) (m := 241 * n * bH n β) hn
    (by rw [Nat.mul_assoc 241]; omega)
  exact ⟨⟨_, h⟩, Nat.find_min' _ h⟩

/-- **Polynomial form**: for `ρ > 1.1762` the least `m` with `H^{3n} < ρ^{2m}` is `≤ 7 n ⌈log₂ H⌉ ≤
7 n² (size n + size β + 1)`. -/
theorem least_ethr_le_poly {n β : ℕ} {ρ : ℝ} (hρ : 1.1762 < ρ) (hn : 1 ≤ n) :
    ∃ hex : ∃ m, (Hb n β : ℝ) ^ (3 * n) < ρ ^ (2 * m),
      Nat.find hex ≤ 7 * n * bH n β ∧ 7 * n * bH n β ≤ 7 * n ^ 2 * (Nat.size n + Nat.size β + 1) := by
  obtain ⟨hex, hle⟩ := least_ethr_le_lehmer (β := β) hρ hn
  have e : 7 * n * bH n β = 7 * (n * bH n β) := Nat.mul_assoc _ _ _
  refine ⟨hex, by omega, ?_⟩
  have := bH_le n β
  calc 7 * n * bH n β ≤ 7 * n * (n * (Nat.size n + Nat.size β + 1)) := Nat.mul_le_mul_left _ this
    _ = 7 * n ^ 2 * (Nat.size n + Nat.size β + 1) := by ring

end Endpoint

end QuiverMutation
