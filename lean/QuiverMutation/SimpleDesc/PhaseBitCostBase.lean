import QuiverMutation.SimpleDesc.PhaseBitCostVal
import QuiverMutation.SimpleDesc.PhaseBits
import QuiverMutation.SimpleDesc.PhaseBitsSolve

/-!
# PHASE with bit costs: magnitudes and the operand bound `Vb`

`Vb s n Z = 2^(8100·(size s + n²Z²)) = lam^8100` (PBITS's unit `lam = 2^(size s + n²Z²)`). Every operand bound
`X` of a tick will be shown to be at most `Vb`: integer ticks have `X = opX b` with `b ≤ 64·lam^2004`
(`opX_le_Vb`), rational ticks a sum of sizes `≤ 64·lam^2004` (`le_Vb`). The entries of the read data are at most
`bitV = lam^2000` (PBITS), so ℓ¹ magnitudes of vectors are `≤ n·lam^2000 ≤ lam^2001` and of matrices `≤ lam^2002`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-- **The operand bound** `2^(8100·(size s + n²Z²))`. -/
def Vb (s n Z : ℕ) : ℕ := 2 ^ (8100 * bitE s n Z)

section Mag

variable {s Z : ℕ}

lemma Vb_cast : (Vb s n Z : ℤ) = lam s n Z ^ 8100 := by
  rw [lam_pow]; simp [Vb]

lemma le_Vb_pow (hn : 1 ≤ n) (hZ : 1 ≤ Z) {X k : ℕ} (hk : k ≤ 8100) (hX : (X : ℤ) ≤ lam s n Z ^ k) :
    X ≤ Vb s n Z := by
  have : (X : ℤ) ≤ Vb s n Z := by rw [Vb_cast]; exact le_trans hX (lam_pow_mono hn hZ hk)
  exact_mod_cast this

lemma lam_pos (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 0 < lam s n Z := by have := lam_two (s := s) hn hZ; linarith

lemma pow_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) {k : ℕ} (hk : k ≤ 2004) : lam s n Z ^ k ≤ lam s n Z ^ 2004 :=
  lam_pow_mono hn hZ hk

lemma c64_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (64 : ℤ) ≤ lam s n Z ^ 6 := by
  have := pow_le_pow_left₀ (by norm_num) (lam_two (s := s) hn hZ) 6; norm_num at this; linarith

/-- A rational tick: a sum of sizes `≤ 64·lam^2004` is at most `Vb`. -/
lemma le_Vb (hn : 1 ≤ n) (hZ : 1 ≤ Z) {X : ℕ} (hX : (X : ℤ) ≤ 64 * lam s n Z ^ 2004) : X ≤ Vb s n Z := by
  refine le_Vb_pow hn hZ (k := 2010) (by norm_num) (le_trans hX ?_)
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  calc (64 : ℤ) * lam s n Z ^ 2004 ≤ lam s n Z ^ 6 * lam s n Z ^ 2004 := by
        gcongr; exact c64_le hn hZ
    _ = lam s n Z ^ 2010 := by ring

/-- `opX b ≤ lam^8064` for `b ≤ 64·lam^2004`. -/
lemma opX_le_pow (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b : ℕ} (hb : (b : ℤ) ≤ 64 * lam s n Z ^ 2004) :
    (opX b : ℤ) ≤ lam s n Z ^ 8064 := by
  have hL := lam_two (s := s) hn hZ
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  have h1 : (1 : ℤ) ≤ lam s n Z ^ 2004 := one_le_pow₀ (by linarith)
  have h64 := c64_le (s := s) hn hZ
  have h2 : ((b : ℤ) + 1) ≤ lam s n Z ^ 6 * lam s n Z ^ 2004 + lam s n Z ^ 6 * lam s n Z ^ 2004 := by
    nlinarith
  have h3 : ((b : ℤ) + 1) ≤ lam s n Z ^ 2011 := by
    have e : lam s n Z ^ 2011 = lam s n Z * (lam s n Z ^ 6 * lam s n Z ^ 2004) := by ring
    have h6 : (0 : ℤ) ≤ lam s n Z ^ 6 * lam s n Z ^ 2004 := by positivity
    rw [e]; nlinarith
  unfold opX; push_cast
  have hb0 : (0 : ℤ) ≤ (b : ℤ) + 1 := by positivity
  calc (64 : ℤ) * ((b : ℤ) + 1) ^ 4 ≤ lam s n Z ^ 6 * (lam s n Z ^ 2011) ^ 4 := by
        gcongr
    _ = lam s n Z ^ 8050 := by ring
    _ ≤ lam s n Z ^ 8064 := lam_pow_mono hn hZ (by norm_num)

/-- An integer tick: `opX b ≤ Vb` for `b ≤ 64·lam^2004`. -/
lemma opX_le_Vb (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b : ℕ} (hb : (b : ℤ) ≤ 64 * lam s n Z ^ 2004) : opX b ≤ Vb s n Z :=
  le_Vb_pow hn hZ (k := 8064) (by norm_num) (opX_le_pow hn hZ hb)

/-- An integer tick plus a rational part. -/
lemma opX_add_le_Vb (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b X : ℕ} (hb : (b : ℤ) ≤ 64 * lam s n Z ^ 2004)
    (hX : (X : ℤ) ≤ 64 * lam s n Z ^ 2004) : opX b + X ≤ Vb s n Z := by
  refine le_Vb_pow hn hZ (k := 8065) (by norm_num) ?_
  have h1 := opX_le_pow hn hZ hb
  have h2 : 64 * lam s n Z ^ 2004 ≤ lam s n Z ^ 8064 := by
    have := c64_le (s := s) hn hZ
    have h0 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ) _)
    calc 64 * lam s n Z ^ 2004 ≤ lam s n Z ^ 6 * lam s n Z ^ 2004 := mul_le_mul_of_nonneg_right this h0
      _ = lam s n Z ^ 2010 := by ring
      _ ≤ lam s n Z ^ 8064 := lam_pow_mono hn hZ (by norm_num)
  have hL := lam_two (s := s) hn hZ
  have e : lam s n Z ^ 8065 = lam s n Z * lam s n Z ^ 8064 := by ring
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 8064 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  push_cast; rw [e]; nlinarith

lemma nrmZ_le {v : Vec n} {B : ℤ} (h : ∀ i, |v i| ≤ B) : (nrmZ v : ℤ) ≤ n * B := by
  unfold nrmZ; push_cast
  calc ∑ i, |v i| ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ => h i
    _ = n * B := by simp

lemma nrmM_le {M : Mat n} {B : ℤ} (h : ∀ i j, |M i j| ≤ B) : (nrmM M : ℤ) ≤ n * (n * B) := by
  unfold nrmM; push_cast
  calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, B :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = n * (n * B) := by simp

lemma nrmL_le {v : Vec n} {B : ℤ} (hB : 0 ≤ B) :
    ∀ (l : List (Fin n)), (∀ m ∈ l, |v m| ≤ B) → (nrmL l v : ℤ) ≤ l.length * B
  | [], _ => by simp [nrmL]
  | m :: l, h => by
    have ih := nrmL_le hB l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hm := h m (List.mem_cons_self ..)
    have e : nrmL (m :: l) v = (v m).natAbs + nrmL l v := by simp [nrmL]
    rw [e, List.length_cons]; push_cast
    linarith

lemma length_jList_le (J : Finset (Fin n)) : (jList J).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

lemma hq_le {q : ℚ} {B : ℤ} (h : RatB q B) : (hq q : ℤ) ≤ 2 * B := by
  unfold hq; push_cast
  linarith [h.1, h.2]

lemma hq_le_V {q : ℚ} (h : RatB q (bitV s n Z)) :
    (hq q : ℤ) ≤ 2 * lam s n Z ^ 2000 := by
  rw [← bitV_eq]; exact hq_le h

/-- ℓ¹ magnitude of a vector with entries `≤ bitV`. -/
lemma nrmZ_le_V (hn : 1 ≤ n) (hZ : 1 ≤ Z) {v : Vec n} (h : ∀ i, |v i| ≤ bitV s n Z) :
    (nrmZ v : ℤ) ≤ lam s n Z ^ 2004 := by
  have h1 := nrmZ_le h
  rw [bitV_eq] at h1
  have hnl := n_le_lam (s := s) (n := n) hZ
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 2000 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  calc (nrmZ v : ℤ) ≤ n * lam s n Z ^ 2000 := h1
    _ ≤ lam s n Z * lam s n Z ^ 2000 := by gcongr
    _ = lam s n Z ^ 2001 := by ring
    _ ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ (by norm_num)

/-- ℓ¹ magnitude of a matrix with entries `≤ bitV`. -/
lemma nrmM_le_V (hn : 1 ≤ n) (hZ : 1 ≤ Z) {M : Mat n} (h : ∀ i j, |M i j| ≤ bitV s n Z) :
    (nrmM M : ℤ) ≤ lam s n Z ^ 2004 := by
  have h1 := nrmM_le h
  rw [bitV_eq] at h1
  have hnl := n_le_lam (s := s) (n := n) hZ
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 2000 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  calc (nrmM M : ℤ) ≤ n * (n * lam s n Z ^ 2000) := h1
    _ ≤ lam s n Z * (lam s n Z * lam s n Z ^ 2000) :=
        mul_le_mul hnl (mul_le_mul_of_nonneg_right hnl h0) (by positivity) (le_trans hn0 hnl)
    _ = lam s n Z ^ 2002 := by ring
    _ ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ (by norm_num)

/-- `n ≤ lam^2004`. -/
lemma n_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (n : ℤ) ≤ lam s n Z ^ 2004 := by
  have := n_le_lam (s := s) (n := n) hZ
  have h1 : lam s n Z ^ 1 ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ (by norm_num)
  simp only [pow_one] at h1; linarith

/-- An entry `≤ bitV` is `≤ lam^2004`. -/
lemma V_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x : ℤ} (h : x ≤ bitV s n Z) : x ≤ lam s n Z ^ 2004 := by
  rw [bitV_eq] at h; exact le_trans h (pow_le_L4 hn hZ (by norm_num))

lemma natAbs_le_L4 (hn : 1 ≤ n) (hZ : 1 ≤ Z) {x : ℤ} (h : |x| ≤ bitV s n Z) :
    ((x.natAbs : ℕ) : ℤ) ≤ lam s n Z ^ 2004 := by
  rw [Int.natCast_natAbs]; exact V_le_L4 hn hZ h

end Mag

/-! ### Bounds of a call context -/

/-- The data of a call context are bounded: the pairing matrix and the heights. -/
structure CB (s Z : ℕ) (c : Ctx n) : Prop where
  n1 : 1 ≤ n
  Z1 : 1 ≤ Z
  G : ∀ a b, |c.G a b| ≤ bitV s n Z
  h : ∀ j, |c.h j| ≤ bitV s n Z

section CBs

variable {s Z : ℕ} {c : Ctx n}

lemma CB.nG (hc : CB s Z c) : (nrmM c.G : ℤ) ≤ lam s n Z ^ 2004 := nrmM_le_V hc.n1 hc.Z1 hc.G

lemma CB.cmag (hc : CB s Z c) : (c.cmag : ℤ) ≤ 3 * lam s n Z ^ 2004 := by
  have h1 := hc.nG
  have h2 := nrmZ_le_V hc.n1 hc.Z1 hc.h
  have h3 := n_le_L4 (s := s) hc.n1 hc.Z1
  unfold Ctx.cmag; push_cast; linarith

/-- A vector with entries `≤ bitV`. -/
lemma CB.vec (hc : CB s Z c) {v : Vec n} (h : ∀ i, |v i| ≤ bitV s n Z) : (nrmZ v : ℤ) ≤ lam s n Z ^ 2004 :=
  nrmZ_le_V hc.n1 hc.Z1 h

/-- A marks vector (entries in `[0, 6]`). -/
lemma CB.range (hc : CB s Z c) {b : Vec n} (hb : Range6 b) : (nrmZ b : ℤ) ≤ lam s n Z ^ 2004 := by
  have h1 : (nrmZ b : ℤ) ≤ n * 6 := nrmZ_le fun i => by
    rw [abs_of_nonneg (hb i).1]; exact (hb i).2
  have h6 : (6 : ℤ) ≤ lam s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) (lam_two (s := s) hc.n1 hc.Z1) 3; norm_num at this; linarith
  have hnl := n_le_lam (s := s) (n := n) hc.Z1
  have hn0 : (0 : ℤ) ≤ n := by positivity
  calc (nrmZ b : ℤ) ≤ n * 6 := h1
    _ ≤ lam s n Z * lam s n Z ^ 3 := mul_le_mul hnl h6 (by norm_num) (le_trans hn0 hnl)
    _ = lam s n Z ^ 4 := by ring
    _ ≤ lam s n Z ^ 2004 := pow_le_L4 hc.n1 hc.Z1 (by norm_num)

end CBs

end QuiverMutation.SimpleDesc.Phase
