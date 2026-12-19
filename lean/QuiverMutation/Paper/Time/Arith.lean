import QuiverMutation.Paper.Time.CostRun2

/-!
# Arithmetic for Theorem 8.3: `λ`, the parameter bounds, monomial bounds

* `lam n β = size(n(β + 2))` is the `λ = log₂(n(β + 2))` of Theorem 8.3 (as a bit size);
* `size_beta_le_lam` (`s ≤ λ`), `Zrow_le` (`Z ≤ 29n⁴λ`, the bound of the trial rows used for step 6);
* `MB n L x c a b`: `x ≤ c·nᵃ·Lᵇ`, with closure lemmas.
-/

namespace QuiverMutation.Paper

/-- **`λ` of Theorem 8.3** (paper: `λ = log₂(n(β + 2))`), as a bit size. -/
def lam (n β : ℕ) : ℕ := Nat.size (n * (β + 2))

/-! ### Monomial bounds -/

/-- `x ≤ c·nᵃ·Lᵇ`. -/
def MB (n L x c a b : ℕ) : Prop := x ≤ c * n ^ a * L ^ b

namespace MB

variable {n L x y c c' c1 c2 a a' a1 a2 b b' b1 b2 : ℕ}

lemma le (hxy : x ≤ y) (h : MB n L y c a b) : MB n L x c a b := hxy.trans h

lemma mono (hn : 1 ≤ n) (hL : 1 ≤ L) (h : MB n L x c a b) (hc : c ≤ c') (ha : a ≤ a') (hb : b ≤ b') :
    MB n L x c' a' b' := by
  unfold MB at *
  refine h.trans ?_
  have h1 : n ^ a ≤ n ^ a' := Nat.pow_le_pow_right hn ha
  have h2 : L ^ b ≤ L ^ b' := Nat.pow_le_pow_right hL hb
  exact Nat.mul_le_mul (Nat.mul_le_mul hc h1) h2

lemma add (h1 : MB n L x c1 a b) (h2 : MB n L y c2 a b) : MB n L (x + y) (c1 + c2) a b := by
  unfold MB at *; rw [add_mul, add_mul]; omega

lemma mul (h1 : MB n L x c1 a1 b1) (h2 : MB n L y c2 a2 b2) : MB n L (x * y) (c1 * c2) (a1 + a2) (b1 + b2) := by
  unfold MB at *
  calc x * y ≤ (c1 * n ^ a1 * L ^ b1) * (c2 * n ^ a2 * L ^ b2) := Nat.mul_le_mul h1 h2
    _ = c1 * c2 * n ^ (a1 + a2) * L ^ (b1 + b2) := by rw [pow_add, pow_add]; ring

lemma pow (h : MB n L x c a b) (k : ℕ) : MB n L (x ^ k) (c ^ k) (a * k) (b * k) := by
  unfold MB at *
  calc x ^ k ≤ (c * n ^ a * L ^ b) ^ k := Nat.pow_le_pow_left h k
    _ = c ^ k * n ^ (a * k) * L ^ (b * k) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]

lemma const (k : ℕ) : MB n L k k 0 0 := by unfold MB; simp

lemma nn : MB n L n 1 1 0 := by unfold MB; simp

lemma LL : MB n L L 1 0 1 := by unfold MB; simp

lemma one_le (hn : 1 ≤ n) (hL : 1 ≤ L) : 1 ≤ n ^ a * L ^ b :=
  Nat.mul_le_mul (Nat.one_le_pow _ _ hn) (Nat.one_le_pow _ _ hL)

/-- Add a constant. -/
lemma add_const (hn : 1 ≤ n) (hL : 1 ≤ L) (h : MB n L x c a b) (k : ℕ) : MB n L (x + k) (c + k) a b := by
  unfold MB at *
  have := one_le (a := a) (b := b) hn hL
  have : k ≤ k * (n ^ a * L ^ b) := Nat.le_mul_of_pos_right _ (by omega)
  calc x + k ≤ c * n ^ a * L ^ b + k * (n ^ a * L ^ b) := by omega
    _ = (c + k) * n ^ a * L ^ b := by ring

end MB

/-! ### `λ` -/

lemma lt_two_pow_lam (n β : ℕ) : n * (β + 2) < 2 ^ lam n β := Nat.lt_size_self _

lemma size_le_lam {n β x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n * (β + 2)) : Nat.size x ≤ lam n β := Nat.size_le_size hx

lemma size_beta_le_lam {n β : ℕ} (hn : 1 ≤ n) : Nat.size β ≤ lam n β :=
  size_le_lam hn (by nlinarith)

lemma size_n_le_lam {n β : ℕ} : Nat.size n ≤ lam n β := Nat.size_le_size (by nlinarith)

lemma two_le_lam {n β : ℕ} (hn : 2 ≤ n) : 2 ≤ lam n β := by
  have : 2 ^ 2 ≤ n * (β + 2) := by nlinarith
  have h := lt_two_pow_lam n β
  by_contra hc; push Not at hc
  have : 2 ^ lam n β ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `size(xᵏ) ≤ k·size x` for `k ≥ 1`. -/
lemma size_pow_le' {x k : ℕ} (hk : 1 ≤ k) : Nat.size (x ^ k) ≤ k * Nat.size x := by
  rw [Nat.size_le, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self x) (by omega)

lemma size_mul_le2 (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := LinAlg.size_mul_le a b

lemma size_two_mul_le (y : ℕ) : Nat.size (2 * y) ≤ Nat.size y + 1 := by
  rw [Nat.size_le, pow_succ]; have := Nat.lt_size_self y; omega

/-! ### The parameters of the run in terms of `λ` (`n ≥ 2`) -/

section Params

variable {n β : ℕ}

lemma pow_lt_two_pow_lam (n β : ℕ) (hn : 1 ≤ n) : (n * (β + 2)) ^ n < 2 ^ (n * lam n β) := by
  rw [mul_comm n (lam n β), pow_mul]
  exact Nat.pow_lt_pow_left (lt_two_pow_lam n β) (by omega)

lemma size_Dn_le (hn : 2 ≤ n) : Nat.size (Dn n β) ≤ n * lam n β + 1 := by
  rw [Nat.size_le]
  have h1 : n.factorial * (β + 2) ^ n ≤ (n * (β + 2)) ^ n := by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
  have h2 := pow_lt_two_pow_lam n β (by omega)
  rw [pow_succ]; unfold Dn; omega

lemma size_nDn_le (hn : 2 ≤ n) : Nat.size (n * Dn n β) ≤ (n + 2) * lam n β := by
  have h1 := size_mul_le2 n (Dn n β)
  have h2 := size_Dn_le (β := β) hn
  have h3 : Nat.size n ≤ lam n β := size_n_le_lam
  have h4 := two_le_lam (β := β) hn
  have : (n + 2) * lam n β = n * lam n β + 2 * lam n β := by ring
  omega

lemma one_le_n4L (hn : 2 ≤ n) : 1 ≤ n ^ 4 * lam n β := by
  have h1 := Nat.one_le_pow 4 n (by omega)
  have h2 := two_le_lam (β := β) hn
  nlinarith

/-- `log₂ 𝓗 ≤ 4n³λ` (paper: `log₂𝓗 = 2n² log₂(nD) ≤ 2n²(n+2)λ ≤ 4n³λ`). -/
lemma size_Hn_le (hn : 2 ≤ n) : Nat.size (Hn n β) ≤ 4 * (n ^ 3 * lam n β) := by
  unfold Hn
  refine (size_pow_le' (by nlinarith)).trans ?_
  have := Nat.mul_le_mul_left (2 * n ^ 2) (size_nDn_le (β := β) hn)
  have h2 : 2 * n ^ 2 * ((n + 2) * lam n β) ≤ 4 * (n ^ 3 * lam n β) := by
    have : n + 2 ≤ 2 * n := by omega
    calc 2 * n ^ 2 * ((n + 2) * lam n β) ≤ 2 * n ^ 2 * ((2 * n) * lam n β) := by gcongr
      _ = 4 * (n ^ 3 * lam n β) := by ring
  omega

lemma SPB_le (hn : 2 ≤ n) : SPB n β ≤ 32 * (n ^ 4 * lam n β) := by
  unfold SPB
  refine (size_pow_le' (by omega)).trans ?_
  have := Nat.mul_le_mul_left (4 * n + 8) (size_Hn_le (β := β) hn)
  have h2 : (4 * n + 8) * (4 * (n ^ 3 * lam n β)) ≤ 32 * (n ^ 4 * lam n β) := by
    have : 4 * n + 8 ≤ 8 * n := by omega
    calc (4 * n + 8) * (4 * (n ^ 3 * lam n β)) ≤ (8 * n) * (4 * (n ^ 3 * lam n β)) := by gcongr
      _ = 32 * (n ^ 4 * lam n β) := by ring
  omega

lemma precP_le_SPB (n β : ℕ) : precP n β ≤ SPB n β :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

lemma gridP_le (hn : 2 ≤ n) : gridP n β ≤ 33 * (n ^ 4 * lam n β) := by
  have h1 := precP_le_SPB n β
  have h2 := SPB_le (β := β) hn
  have h3 := one_le_n4L (β := β) hn
  unfold gridP; omega

/-- **The rows of step 6 have at most `29n⁴λ` bits** (paper: `Z = 2 + (4n+6)log₂𝓗 ≤ 29n⁴λ`). -/
theorem Zrow_le (hn : 2 ≤ n) : Zrow n β ≤ 29 * (n ^ 4 * lam n β) := by
  unfold Zrow
  have h1 := size_two_mul_le (Hn n β ^ (4 * n + 6))
  have h2 := size_pow_le' (x := Hn n β) (k := 4 * n + 6) (by omega)
  have h3 := Nat.mul_le_mul_left (4 * n + 6) (size_Hn_le (β := β) hn)
  have h5 := one_le_n4L (β := β) hn
  have h4 : (4 * n + 6) * (4 * (n ^ 3 * lam n β)) ≤ 28 * (n ^ 4 * lam n β) := by
    have : 4 * n + 6 ≤ 7 * n := by omega
    calc (4 * n + 6) * (4 * (n ^ 3 * lam n β)) ≤ (7 * n) * (4 * (n ^ 3 * lam n β)) := by gcongr
      _ = 28 * (n ^ 4 * lam n β) := by ring
  omega

lemma size_FB_le (hn : 2 ≤ n) : Nat.size (FB n β) ≤ 4 * (n * lam n β) := by
  unfold FB
  have hL := two_le_lam (β := β) hn
  have hsn : Nat.size n ≤ lam n β := size_n_le_lam
  have h1 : n.factorial * ((β + 1) * (2 * n + 2)) ^ n ≤ (n * ((β + 1) * (2 * n + 2))) ^ n := by
    rw [mul_pow (n : ℕ)]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
  refine (Nat.size_le_size h1).trans ((size_pow_le' (by omega)).trans ?_)
  have h2 : n * ((β + 1) * (2 * n + 2)) ≤ (n * (β + 2)) * (4 * n) := by
    have : β + 1 ≤ β + 2 := by omega
    have : 2 * n + 2 ≤ 4 * n := by omega
    calc n * ((β + 1) * (2 * n + 2)) ≤ n * ((β + 2) * (4 * n)) := by gcongr
      _ = (n * (β + 2)) * (4 * n) := by ring
  have h3 : Nat.size (4 * n) ≤ Nat.size n + 2 := by
    rw [show 4 * n = 2 * (2 * n) by ring]
    have := size_two_mul_le (2 * n); have := size_two_mul_le n; omega
  have h4 := (Nat.size_le_size h2).trans (size_mul_le2 _ _)
  have h5 : Nat.size (n * ((β + 1) * (2 * n + 2))) ≤ 2 * lam n β + 2 := by
    have : Nat.size (n * (β + 2)) = lam n β := rfl
    omega
  have := Nat.mul_le_mul_left n h5
  have e : n * (2 * lam n β + 2) ≤ 4 * (n * lam n β) := by nlinarith
  omega

end Params

end QuiverMutation.Paper
