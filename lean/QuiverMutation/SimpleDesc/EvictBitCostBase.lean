import QuiverMutation.SimpleDesc.PhaseBitCostDefs
import QuiverMutation.SimpleDesc.EvictBitsLam

/-!
# Local eviction with bit costs: the operand bound `VbE` and magnitude lemmas

The bit-cost model is BCOST's (`PhaseBitCostDefs.lean`: monad `BC`, `btick k X`, `opX b = 64 (b+1)^4`,
`uBill B = 32 (B+1)^2`, `bitCost x = x.cost * uBill (size x.mx)`). For local eviction the operand bound is
`VbE s n Z = 2^(65536·(size s + n²Z²)) = lamE^65536` (LBITS' unit `lamE = 2^(size s + n²Z²)`,
`EvictBitsLam.lean`): every integer tick has `X = opX b` with `b ≤ lamE^16000` (`opX_le_VbE`); the values of a run
are `≤ bitV = lamE^2000` (LBITS), the step-5 oracle's `≤ bitVO = lamE^6000` (LBITS).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- **The operand bound of local eviction** `2^(65536·(size s + n²Z²))`. -/
def VbE (s n Z : ℕ) : ℕ := 2 ^ (65536 * bitE s n Z)

/-! ### `BC` bounds -/

section BCB

variable {α β : Type}

lemma mx_bind_le {x : BC α} {f : α → BC β} {V : ℕ} (h1 : x.mx ≤ V) (h2 : (f x.val).mx ≤ V) :
    (x >>= f).mx ≤ V := max_le h1 h2

lemma mx_pure_le (a : α) (V : ℕ) : (pure a : BC α).mx ≤ V := Nat.zero_le _

lemma mx_btick_le {k X V : ℕ} (h : X ≤ V) : (btick k X).mx ≤ V := h

lemma mx_tick_bind_le {k X V : ℕ} {f : Unit → BC β} (h1 : X ≤ V) (h2 : (f ()).mx ≤ V) :
    (btick k X >>= f).mx ≤ V := max_le h1 h2

end BCB

section Mag

variable {s Z : ℕ}

lemma VbE_cast : (VbE s n Z : ℤ) = lamE s n Z ^ 65536 := by
  rw [lam_pow]; simp [VbE]

lemma lamE_pos (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 0 < lamE s n Z := by
  have := lam_two (s := s) hn hZ; linarith

lemma le_VbE_pow (hn : 1 ≤ n) (hZ : 1 ≤ Z) {X k : ℕ} (hk : k ≤ 65536) (hX : (X : ℤ) ≤ lamE s n Z ^ k) :
    X ≤ VbE s n Z := by
  have : (X : ℤ) ≤ VbE s n Z := by rw [VbE_cast]; exact le_trans hX (lam_pow_mono hn hZ hk)
  exact_mod_cast this

/-- Two quantities below `lamE^a` add to at most `lamE^(a+1)`. -/
lemma add_le_L (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x y : ℤ} {a : ℕ} (hx : x ≤ lamE s n Z ^ a) (hy : y ≤ lamE s n Z ^ a) :
    x + y ≤ lamE s n Z ^ (a + 1) := by
  have hL := lam_two (s := s) hn hZ
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ a := le_of_lt (pow_pos (lamE_pos hn hZ) _)
  rw [pow_succ]; nlinarith

lemma le_L_mono (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x : ℤ} {a b : ℕ} (hx : x ≤ lamE s n Z ^ a) (hab : a ≤ b) :
    x ≤ lamE s n Z ^ b := le_trans hx (lam_pow_mono hn hZ hab)

/-- An integer tick: `opX b ≤ VbE` for `b ≤ lamE^16000`. -/
lemma opX_le_VbE (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b : ℕ} (hb : (b : ℤ) ≤ lamE s n Z ^ 16000) : opX b ≤ VbE s n Z := by
  refine le_VbE_pow hn hZ (k := 64010) (by norm_num) ?_
  have hL := lam_two (s := s) hn hZ
  have h1 : (1 : ℤ) ≤ lamE s n Z ^ 16000 := one_le_pow₀ (by linarith)
  have h64 : (64 : ℤ) ≤ lamE s n Z ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hL 6; norm_num at this; linarith
  have h2 : (b : ℤ) + 1 ≤ lamE s n Z ^ 16001 := by
    exact add_le_L hn hZ hb h1
  unfold opX; push_cast
  have hb0 : (0 : ℤ) ≤ (b : ℤ) + 1 := by positivity
  calc (64 : ℤ) * ((b : ℤ) + 1) ^ 4 ≤ lamE s n Z ^ 6 * (lamE s n Z ^ 16001) ^ 4 := by gcongr
    _ = lamE s n Z ^ 64010 := by ring

/-- An integer tick plus a rational part. -/
lemma opX_add_le_VbE (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b X : ℕ} (hb : (b : ℤ) ≤ lamE s n Z ^ 16000)
    (hX : (X : ℤ) ≤ lamE s n Z ^ 16000) : opX b + X ≤ VbE s n Z := by
  have hL := lam_two (s := s) hn hZ
  refine le_VbE_pow hn hZ (k := 64011) (by norm_num) ?_
  have h1 : (opX b : ℤ) ≤ lamE s n Z ^ 64010 := by
    have h1 : (1 : ℤ) ≤ lamE s n Z ^ 16000 := one_le_pow₀ (by linarith)
    have h64 : (64 : ℤ) ≤ lamE s n Z ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num) hL 6; norm_num at this; linarith
    have h2 : (b : ℤ) + 1 ≤ lamE s n Z ^ 16001 := by
      exact add_le_L hn hZ hb h1
    unfold opX; push_cast
    have hb0 : (0 : ℤ) ≤ (b : ℤ) + 1 := by positivity
    calc (64 : ℤ) * ((b : ℤ) + 1) ^ 4 ≤ lamE s n Z ^ 6 * (lamE s n Z ^ 16001) ^ 4 := by gcongr
      _ = lamE s n Z ^ 64010 := by ring
  have h2 : (X : ℤ) ≤ lamE s n Z ^ 64010 := le_L_mono hn hZ hX (by norm_num)
  push_cast; exact add_le_L hn hZ h1 h2

lemma nrmZ_le {v : Vec n} {B : ℤ} (h : ∀ i, |v i| ≤ B) : (nrmZ v : ℤ) ≤ n * B := by
  unfold nrmZ; push_cast
  calc ∑ i, |v i| ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ => h i
    _ = n * B := by simp

lemma nrmM_le {M : Mat n} {B : ℤ} (h : ∀ i j, |M i j| ≤ B) : (nrmM M : ℤ) ≤ n * (n * B) := by
  unfold nrmM; push_cast
  calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, B :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = n * (n * B) := by simp

/-- `n ≤ lamE^2004`. -/
lemma n_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (n : ℤ) ≤ lamE s n Z ^ 2004 := by
  have := n_le_lam (s := s) (n := n) hZ
  have h1 : lamE s n Z ^ 1 ≤ lamE s n Z ^ 2004 := lam_pow_mono hn hZ (by norm_num)
  simp only [pow_one] at h1; linarith

/-- ℓ¹ magnitude of a vector with entries `≤ bitV`. -/
lemma nrmZ_le_V (hn : 1 ≤ n) (hZ : 1 ≤ Z) {v : Vec n} (h : ∀ i, |v i| ≤ bitV s n Z) :
    (nrmZ v : ℤ) ≤ lamE s n Z ^ 2004 := by
  have h1 := nrmZ_le h
  rw [bitV_eq] at h1
  have hnl := n_le_lam (s := s) (n := n) hZ
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 2000 := le_of_lt (pow_pos (lamE_pos hn hZ) _)
  calc (nrmZ v : ℤ) ≤ n * lamE s n Z ^ 2000 := h1
    _ ≤ lamE s n Z * lamE s n Z ^ 2000 := by gcongr
    _ = lamE s n Z ^ 2001 := by ring
    _ ≤ lamE s n Z ^ 2004 := lam_pow_mono hn hZ (by norm_num)

/-- ℓ¹ magnitude of a matrix with entries `≤ bitV`. -/
lemma nrmM_le_V (hn : 1 ≤ n) (hZ : 1 ≤ Z) {M : Mat n} (h : ∀ i j, |M i j| ≤ bitV s n Z) :
    (nrmM M : ℤ) ≤ lamE s n Z ^ 2004 := by
  have h1 := nrmM_le h
  rw [bitV_eq] at h1
  have hnl := n_le_lam (s := s) (n := n) hZ
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 2000 := le_of_lt (pow_pos (lamE_pos hn hZ) _)
  calc (nrmM M : ℤ) ≤ n * (n * lamE s n Z ^ 2000) := h1
    _ ≤ lamE s n Z * (lamE s n Z * lamE s n Z ^ 2000) :=
        mul_le_mul hnl (mul_le_mul_of_nonneg_right hnl h0) (by positivity) (le_trans hn0 hnl)
    _ = lamE s n Z ^ 2002 := by ring
    _ ≤ lamE s n Z ^ 2004 := lam_pow_mono hn hZ (by norm_num)

lemma natAbs_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x : ℤ} (h : |x| ≤ bitV s n Z) :
    ((x.natAbs : ℕ) : ℤ) ≤ lamE s n Z ^ 2004 := by
  rw [Int.natCast_natAbs]
  rw [bitV_eq] at h; exact le_trans h (lam_pow_mono hn hZ (by norm_num))

/-- A natural number `≤ lamE^k`. -/
lemma natCast_le_of {m : ℕ} {k : ℕ} {B : ℕ} (hm : m ≤ B) (hB : (B : ℤ) ≤ lamE s n Z ^ k) :
    (m : ℤ) ≤ lamE s n Z ^ k := le_trans (by exact_mod_cast hm) hB

end Mag

/-! ### The charge per operation and the headline arithmetic -/

/-- The charge per operation at operand bound `VbE`: `uBill (size VbE) ≤ 2^38 · (size s + n²Z²)²`. -/
lemma uBill_VbE_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {m : ℕ} (hm : m ≤ VbE s n Z) :
    uBill (Nat.size m) ≤ 2 ^ 38 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  have h1 : Nat.size m ≤ 65536 * bitE s n Z + 1 := by
    calc Nat.size m ≤ Nat.size (VbE s n Z) := Nat.size_le_size hm
      _ = 65536 * bitE s n Z + 1 := Nat.size_pow
  have hE1 : 1 ≤ bitE s n Z := by unfold bitE; have := one_le_nZ hn hZ; omega
  have h2 : Nat.size m + 1 ≤ 65538 * bitE s n Z := by omega
  unfold uBill
  have h3 : (Nat.size m + 1) ^ 2 ≤ (65538 * bitE s n Z) ^ 2 := Nat.pow_le_pow_left h2 2
  unfold bitE at h3
  nlinarith

/-- **Headline arithmetic**: `cost ≤ 2^52 n⁴ Z` and `mx ≤ VbE` give `bitCost ≤ 2^90 n⁴ Z (size s + n²Z²)²`. -/
lemma bitCost_le_of {α : Type} {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x : BC α} (hc : x.cost ≤ 2 ^ 52 * n ^ 4 * Z)
    (hm : x.mx ≤ VbE s n Z) : bitCost x ≤ 2 ^ 90 * n ^ 4 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  unfold bitCost
  have hb := uBill_VbE_le hn hZ hm
  calc _ ≤ (2 ^ 52 * n ^ 4 * Z) * (2 ^ 38 * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2) := Nat.mul_le_mul hc hb
    _ = 2 ^ 90 * n ^ 4 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by ring

end QuiverMutation.SimpleDesc.Evict
