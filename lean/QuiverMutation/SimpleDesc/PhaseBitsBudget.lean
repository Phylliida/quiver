import QuiverMutation.SimpleDesc.PhaseBitsCorr

/-!
# PHASE bit sizes, part 5: the budget `2^(2000·(size s + n²Z²))`

`lam s n Z = 2^(size s + n²Z²)` (`Nat.size s = ⌊log₂ s⌋ + 1` for `s ≥ 1`) is the unit; for `1 ≤ n`, `1 ≤ Z`:
`s, n, 2^Z ≤ lam`, `2^(n²) ≤ lam`, the reachable context parameter `ctxKval s n Z ≤ lam^183`,
`n!·12^n ≤ lam^5`, `n·n!·12^n ≤ lam^6`, `13^(96n²+1) ≤ lam^388`, `fB ≤ lam^373`, `mB ≤ lam^1308`, and
`bitV s n Z = lam^2000`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

/-- The bit unit `size s + n²Z²`. -/
def bitE (s n Z : ℕ) : ℕ := Nat.size s + n ^ 2 * Z ^ 2

/-- `2^(size s + n²Z²)`. -/
def lam (s n Z : ℕ) : ℤ := 2 ^ bitE s n Z

/-- **The bit budget** `2^(2000·(size s + n²Z²))`: every value of a run is bounded by it in absolute value. -/
def bitV (s n Z : ℕ) : ℤ := 2 ^ (2000 * bitE s n Z)

/-- The size parameter of the reachable call contexts (`ReachPh.ctxK`). -/
def ctxKval (s n Z : ℕ) : ℤ := 2 ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))

section Budget

variable {s n Z : ℕ}

lemma two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

lemma lam_pow (k : ℕ) : lam s n Z ^ k = 2 ^ (k * bitE s n Z) := by
  rw [lam, ← pow_mul, mul_comm]

lemma bitV_eq : bitV s n Z = lam s n Z ^ 2000 := by rw [lam_pow]; rfl

lemma one_le_nZ (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 1 ≤ n ^ 2 * Z ^ 2 :=
  Nat.mul_le_mul (Nat.one_le_pow _ _ hn) (Nat.one_le_pow _ _ hZ)

lemma lam_two (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 2 ≤ lam s n Z := by
  have : 1 ≤ bitE s n Z := by unfold bitE; have := one_le_nZ hn hZ; omega
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ lam s n Z := two_pow_le_two_pow this

lemma lam_one (_hn : 1 ≤ n) (_hZ : 1 ≤ Z) : 1 ≤ lam s n Z := one_le_pow₀ (by norm_num)

lemma lam_pow_mono (hn : 1 ≤ n) (hZ : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : lam s n Z ^ a ≤ lam s n Z ^ b :=
  pow_le_pow_right₀ (lam_one hn hZ) h

lemma le_bitV (hn : 1 ≤ n) (hZ : 1 ≤ Z) {k : ℕ} (hk : k ≤ 2000) {x : ℤ} (hx : x ≤ lam s n Z ^ k) :
    x ≤ bitV s n Z := by
  rw [bitV_eq]; exact le_trans hx (lam_pow_mono hn hZ hk)

lemma s_le_lam : (s : ℤ) ≤ lam s n Z := by
  have h1 : s < 2 ^ Nat.size s := Nat.lt_size_self s
  have h2 : (s : ℤ) < 2 ^ Nat.size s := by exact_mod_cast h1
  exact le_trans h2.le (two_pow_le_two_pow (by unfold bitE; omega))

lemma pow_nZ_le : (2 : ℤ) ^ (n ^ 2 * Z ^ 2) ≤ lam s n Z := two_pow_le_two_pow (by unfold bitE; omega)

lemma twoZ_le_lam (hn : 1 ≤ n) : (2 : ℤ) ^ Z ≤ lam s n Z := by
  refine le_trans (two_pow_le_two_pow ?_) pow_nZ_le
  have h1 : Z ≤ Z ^ 2 := by nlinarith
  have h2 : Z ^ 2 ≤ n ^ 2 * Z ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma pow_n2_le (hZ : 1 ≤ Z) : (2 : ℤ) ^ (n ^ 2) ≤ lam s n Z :=
  le_trans (two_pow_le_two_pow (Nat.le_mul_of_pos_right _ (by positivity))) pow_nZ_le

lemma two_pow_n_le (hZ : 1 ≤ Z) : (2 : ℤ) ^ n ≤ lam s n Z := by
  refine le_trans (two_pow_le_two_pow ?_) (pow_n2_le (s := s) hZ)
  nlinarith

lemma n_le_lam (hZ : 1 ≤ Z) : (n : ℤ) ≤ lam s n Z := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n : ℤ) < 2 ^ n := by exact_mod_cast h1
  exact le_trans h2.le (two_pow_n_le hZ)

lemma detB_le (hZ : 1 ≤ Z) : detB n ≤ lam s n Z ^ 5 := by
  unfold detB
  have h1 : (n.factorial : ℤ) ≤ (n : ℤ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have h2 : (n : ℤ) ^ n ≤ ((2 : ℤ) ^ n) ^ n := by
    have : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact pow_le_pow_left₀ (by positivity) this n
  have h3 : ((2 : ℤ) ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
  have h4 : (n.factorial : ℤ) ≤ lam s n Z := by
    rw [h3] at h2; exact le_trans h1 (le_trans h2 (pow_n2_le hZ))
  have h5 : (12 : ℤ) ^ n ≤ lam s n Z ^ 4 := by
    calc (12 : ℤ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = (2 ^ n) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ lam s n Z ^ 4 := pow_le_pow_left₀ (by positivity) (two_pow_n_le hZ) 4
  calc (n.factorial : ℤ) * 12 ^ n ≤ lam s n Z * lam s n Z ^ 4 :=
        mul_le_mul h4 h5 (by positivity) (by linarith [h4, (Nat.factorial_pos n : 0 < n.factorial)])
    _ = lam s n Z ^ 5 := by ring

lemma dn_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : dn n ≤ lam s n Z ^ 6 := by
  rw [dn_eq]
  calc (n : ℤ) * detB n ≤ lam s n Z * lam s n Z ^ 5 :=
        mul_le_mul (n_le_lam hZ) (detB_le hZ) (detB_pos n).le (lam_one hn hZ |>.trans' (by norm_num))
    _ = lam s n Z ^ 6 := by ring

lemma c13_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (13 : ℤ) ^ (96 * n ^ 2 + 1) ≤ lam s n Z ^ 388 := by
  calc (13 : ℤ) ^ (96 * n ^ 2 + 1) ≤ 16 ^ (96 * n ^ 2 + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 2 ^ (4 * (96 * n ^ 2 + 1)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (n ^ 2 * 388) := two_pow_le_two_pow (by nlinarith)
    _ = (2 ^ (n ^ 2)) ^ 388 := by rw [pow_mul]
    _ ≤ lam s n Z ^ 388 := pow_le_pow_left₀ (by positivity) (pow_n2_le hZ) 388

lemma exp_K_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) :
    2 * ((Z + 1) * (22 * n * (n + 1) * Z + n)) ≤ 180 * (n ^ 2 * Z ^ 2) := by
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : Z ≤ Z ^ 2 := by nlinarith
  have h3 : n * Z ≤ n ^ 2 * Z ^ 2 := Nat.mul_le_mul h1 h2
  have h4 : n ≤ n * Z := Nat.le_mul_of_pos_right _ hZ
  have h5 : n ^ 2 * Z ≤ n ^ 2 * Z ^ 2 := Nat.mul_le_mul_left _ h2
  have h6 : n * Z ^ 2 ≤ n ^ 2 * Z ^ 2 := Nat.mul_le_mul_right _ h1
  have e : 2 * ((Z + 1) * (22 * n * (n + 1) * Z + n)) =
      44 * (n ^ 2 * Z ^ 2) + 44 * (n * Z ^ 2) + 2 * (n * Z) + 44 * (n ^ 2 * Z) + 44 * (n * Z) + 2 * n := by ring
  omega

/-- **The reachable context parameter** is `≤ lam^183`. -/
lemma ctxKval_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : ctxKval s n Z ≤ lam s n Z ^ 183 := by
  unfold ctxKval
  have hL := lam_one (s := s) hn hZ
  have h1 : (2 : ℤ) ^ (Z + 1) ≤ lam s n Z ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul (twoZ_le_lam hn) (lam_two hn hZ) (by norm_num) (by linarith)
  have h2 : (4 : ℤ) ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) ≤ lam s n Z ^ 180 := by
    calc (4 : ℤ) ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) = 2 ^ (2 * ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (n ^ 2 * Z ^ 2 * 180) := two_pow_le_two_pow (by have := exp_K_le hn hZ; linarith)
      _ = (2 ^ (n ^ 2 * Z ^ 2)) ^ 180 := by rw [pow_mul]
      _ ≤ lam s n Z ^ 180 := pow_le_pow_left₀ (by positivity) pow_nZ_le 180
  calc (2 : ℤ) ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))
      ≤ lam s n Z ^ 2 * lam s n Z * lam s n Z ^ 180 :=
        mul_le_mul (mul_le_mul h1 s_le_lam (by positivity) (by positivity)) h2 (by positivity) (by positivity)
    _ = lam s n Z ^ 183 := by ring

lemma fB_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) {K : ℤ} (hK0 : 0 ≤ K) (hK : K ≤ lam s n Z ^ 183) :
    fB n K ≤ lam s n Z ^ 373 := by
  unfold fB
  have hL := lam_two (s := s) hn hZ
  have h1 : K ^ 2 ≤ lam s n Z ^ 366 := by
    calc K ^ 2 ≤ (lam s n Z ^ 183) ^ 2 := pow_le_pow_left₀ hK0 hK 2
      _ = lam s n Z ^ 366 := by rw [← pow_mul]
  have h2 : dn n * K ^ 2 ≤ lam s n Z ^ 6 * lam s n Z ^ 366 :=
    mul_le_mul (dn_le hn hZ) h1 (by positivity) (by positivity)
  have h3 : (1 : ℤ) ≤ lam s n Z ^ 372 := one_le_pow₀ (by linarith)
  calc dn n * K ^ 2 + 1 ≤ lam s n Z ^ 372 + lam s n Z ^ 372 := by
        have : lam s n Z ^ 6 * lam s n Z ^ 366 = lam s n Z ^ 372 := by ring
        linarith
    _ ≤ lam s n Z * lam s n Z ^ 372 := by nlinarith
    _ = lam s n Z ^ 373 := by ring

lemma mB_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) {K : ℤ} (hK0 : 0 ≤ K) (hK : K ≤ lam s n Z ^ 183) :
    mB n K ≤ lam s n Z ^ 1308 := by
  unfold mB
  have hL := lam_two (s := s) hn hZ
  have h445 : (445 : ℤ) ≤ lam s n Z ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 9)
  have hn4 : (n : ℤ) ^ 4 ≤ lam s n Z ^ 4 := pow_le_pow_left₀ (by positivity) (n_le_lam hZ) 4
  have hK3 : K ^ 3 ≤ lam s n Z ^ 549 := by
    calc K ^ 3 ≤ (lam s n Z ^ 183) ^ 3 := pow_le_pow_left₀ hK0 hK 3
      _ = lam s n Z ^ 549 := by rw [← pow_mul]
  have hf2 : fB n K ^ 2 ≤ lam s n Z ^ 746 := by
    calc fB n K ^ 2 ≤ (lam s n Z ^ 373) ^ 2 :=
          pow_le_pow_left₀ (by linarith [fB_one n K]) (fB_le hn hZ hK0 hK) 2
      _ = lam s n Z ^ 746 := by rw [← pow_mul]
  calc 445 * (n : ℤ) ^ 4 * K ^ 3 * fB n K ^ 2
      ≤ lam s n Z ^ 9 * lam s n Z ^ 4 * lam s n Z ^ 549 * lam s n Z ^ 746 := by
        apply mul_le_mul _ hf2 (by positivity) (by positivity)
        apply mul_le_mul _ hK3 (pow_nonneg hK0 3) (by positivity)
        exact mul_le_mul h445 hn4 (by positivity) (by positivity)
    _ = lam s n Z ^ 1308 := by ring

end Budget

end QuiverMutation.SimpleDesc.Phase
