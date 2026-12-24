import QuiverMutation.SimpleDesc.PhaseBitsSolveStep
import QuiverMutation.SimpleDesc.PhaseBitsCorr

/-!
# LEVICT bit sizes: the budget `bitV` (copy of `PhaseBitsBudget.lean`)

PBITS' budget file `PhaseBitsBudget.lean` cannot be imported together with the LEVICT files: its `Phase.lam`
clashes with `Phase.lam` of `PhaseLinRatio.lean` (imported by the LEVICT rule files). This file repeats its
definitions verbatim in the namespace `Evict` (`lam` renamed `lamE`): `bitE s n Z = size s + n²Z²`,
`lamE s n Z = 2^bitE`, **`bitV s n Z = 2^(2000·bitE)`** (the same value as `Phase.bitV`), `ctxKval` (PBITS' size
parameter `K`), and the budget lemmas of `PhaseBitsBudget.lean`, of `PhaseBits.lean` (`pow_Z1_le`, `bud_*`) and of
`PhaseBitsSolve.lean` (`solve_gB_le`). Proofs unchanged.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase


open Matrix Finset

/-- The bit unit `size s + n²Z²`. -/
def bitE (s n Z : ℕ) : ℕ := Nat.size s + n ^ 2 * Z ^ 2

/-- `2^(size s + n²Z²)`. -/
def lamE (s n Z : ℕ) : ℤ := 2 ^ bitE s n Z

/-- **The bit budget** `2^(2000·(size s + n²Z²))`: every value of a run is bounded by it in absolute value. -/
def bitV (s n Z : ℕ) : ℤ := 2 ^ (2000 * bitE s n Z)

/-- The size parameter of the reachable call contexts (`ReachPh.ctxK`). -/
def ctxKval (s n Z : ℕ) : ℤ := 2 ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))

section Budget

variable {s n Z : ℕ}

lemma two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

lemma lam_pow (k : ℕ) : lamE s n Z ^ k = 2 ^ (k * bitE s n Z) := by
  rw [lamE, ← pow_mul, mul_comm]

lemma bitV_eq : bitV s n Z = lamE s n Z ^ 2000 := by rw [lam_pow]; rfl

lemma one_le_nZ (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 1 ≤ n ^ 2 * Z ^ 2 :=
  Nat.mul_le_mul (Nat.one_le_pow _ _ hn) (Nat.one_le_pow _ _ hZ)

lemma lam_two (hn : 1 ≤ n) (hZ : 1 ≤ Z) : 2 ≤ lamE s n Z := by
  have : 1 ≤ bitE s n Z := by unfold bitE; have := one_le_nZ hn hZ; omega
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ lamE s n Z := two_pow_le_two_pow this

lemma lam_one (_hn : 1 ≤ n) (_hZ : 1 ≤ Z) : 1 ≤ lamE s n Z := one_le_pow₀ (by norm_num)

lemma lam_pow_mono (hn : 1 ≤ n) (hZ : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : lamE s n Z ^ a ≤ lamE s n Z ^ b :=
  pow_le_pow_right₀ (lam_one hn hZ) h

lemma le_bitV (hn : 1 ≤ n) (hZ : 1 ≤ Z) {k : ℕ} (hk : k ≤ 2000) {x : ℤ} (hx : x ≤ lamE s n Z ^ k) :
    x ≤ bitV s n Z := by
  rw [bitV_eq]; exact le_trans hx (lam_pow_mono hn hZ hk)

lemma s_le_lam : (s : ℤ) ≤ lamE s n Z := by
  have h1 : s < 2 ^ Nat.size s := Nat.lt_size_self s
  have h2 : (s : ℤ) < 2 ^ Nat.size s := by exact_mod_cast h1
  exact le_trans h2.le (two_pow_le_two_pow (by unfold bitE; omega))

lemma pow_nZ_le : (2 : ℤ) ^ (n ^ 2 * Z ^ 2) ≤ lamE s n Z := two_pow_le_two_pow (by unfold bitE; omega)

lemma twoZ_le_lam (hn : 1 ≤ n) : (2 : ℤ) ^ Z ≤ lamE s n Z := by
  refine le_trans (two_pow_le_two_pow ?_) pow_nZ_le
  have h1 : Z ≤ Z ^ 2 := by nlinarith
  have h2 : Z ^ 2 ≤ n ^ 2 * Z ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma pow_n2_le (hZ : 1 ≤ Z) : (2 : ℤ) ^ (n ^ 2) ≤ lamE s n Z :=
  le_trans (two_pow_le_two_pow (Nat.le_mul_of_pos_right _ (by positivity))) pow_nZ_le

lemma two_pow_n_le (hZ : 1 ≤ Z) : (2 : ℤ) ^ n ≤ lamE s n Z := by
  refine le_trans (two_pow_le_two_pow ?_) (pow_n2_le (s := s) hZ)
  nlinarith

lemma n_le_lam (hZ : 1 ≤ Z) : (n : ℤ) ≤ lamE s n Z := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n : ℤ) < 2 ^ n := by exact_mod_cast h1
  exact le_trans h2.le (two_pow_n_le hZ)

lemma detB_le (hZ : 1 ≤ Z) : detB n ≤ lamE s n Z ^ 5 := by
  unfold detB
  have h1 : (n.factorial : ℤ) ≤ (n : ℤ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have h2 : (n : ℤ) ^ n ≤ ((2 : ℤ) ^ n) ^ n := by
    have : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact pow_le_pow_left₀ (by positivity) this n
  have h3 : ((2 : ℤ) ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
  have h4 : (n.factorial : ℤ) ≤ lamE s n Z := by
    rw [h3] at h2; exact le_trans h1 (le_trans h2 (pow_n2_le hZ))
  have h5 : (12 : ℤ) ^ n ≤ lamE s n Z ^ 4 := by
    calc (12 : ℤ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = (2 ^ n) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ lamE s n Z ^ 4 := pow_le_pow_left₀ (by positivity) (two_pow_n_le hZ) 4
  calc (n.factorial : ℤ) * 12 ^ n ≤ lamE s n Z * lamE s n Z ^ 4 :=
        mul_le_mul h4 h5 (by positivity) (by linarith [h4, (Nat.factorial_pos n : 0 < n.factorial)])
    _ = lamE s n Z ^ 5 := by ring

lemma dn_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : dn n ≤ lamE s n Z ^ 6 := by
  rw [dn_eq]
  calc (n : ℤ) * detB n ≤ lamE s n Z * lamE s n Z ^ 5 :=
        mul_le_mul (n_le_lam hZ) (detB_le hZ) (detB_pos n).le (lam_one hn hZ |>.trans' (by norm_num))
    _ = lamE s n Z ^ 6 := by ring

lemma c13_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (13 : ℤ) ^ (96 * n ^ 2 + 1) ≤ lamE s n Z ^ 388 := by
  calc (13 : ℤ) ^ (96 * n ^ 2 + 1) ≤ 16 ^ (96 * n ^ 2 + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 2 ^ (4 * (96 * n ^ 2 + 1)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (n ^ 2 * 388) := two_pow_le_two_pow (by nlinarith)
    _ = (2 ^ (n ^ 2)) ^ 388 := by rw [pow_mul]
    _ ≤ lamE s n Z ^ 388 := pow_le_pow_left₀ (by positivity) (pow_n2_le hZ) 388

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

/-- **The reachable context parameter** is `≤ lamE^183`. -/
lemma ctxKval_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) : ctxKval s n Z ≤ lamE s n Z ^ 183 := by
  unfold ctxKval
  have hL := lam_one (s := s) hn hZ
  have h1 : (2 : ℤ) ^ (Z + 1) ≤ lamE s n Z ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul (twoZ_le_lam hn) (lam_two hn hZ) (by norm_num) (by linarith)
  have h2 : (4 : ℤ) ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) ≤ lamE s n Z ^ 180 := by
    calc (4 : ℤ) ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) = 2 ^ (2 * ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (n ^ 2 * Z ^ 2 * 180) := two_pow_le_two_pow (by have := exp_K_le hn hZ; linarith)
      _ = (2 ^ (n ^ 2 * Z ^ 2)) ^ 180 := by rw [pow_mul]
      _ ≤ lamE s n Z ^ 180 := pow_le_pow_left₀ (by positivity) pow_nZ_le 180
  calc (2 : ℤ) ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))
      ≤ lamE s n Z ^ 2 * lamE s n Z * lamE s n Z ^ 180 :=
        mul_le_mul (mul_le_mul h1 s_le_lam (by positivity) (by positivity)) h2 (by positivity) (by positivity)
    _ = lamE s n Z ^ 183 := by ring

lemma fB_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) {K : ℤ} (hK0 : 0 ≤ K) (hK : K ≤ lamE s n Z ^ 183) :
    fB n K ≤ lamE s n Z ^ 373 := by
  unfold fB
  have hL := lam_two (s := s) hn hZ
  have h1 : K ^ 2 ≤ lamE s n Z ^ 366 := by
    calc K ^ 2 ≤ (lamE s n Z ^ 183) ^ 2 := pow_le_pow_left₀ hK0 hK 2
      _ = lamE s n Z ^ 366 := by rw [← pow_mul]
  have h2 : dn n * K ^ 2 ≤ lamE s n Z ^ 6 * lamE s n Z ^ 366 :=
    mul_le_mul (dn_le hn hZ) h1 (by positivity) (by positivity)
  have h3 : (1 : ℤ) ≤ lamE s n Z ^ 372 := one_le_pow₀ (by linarith)
  calc dn n * K ^ 2 + 1 ≤ lamE s n Z ^ 372 + lamE s n Z ^ 372 := by
        have : lamE s n Z ^ 6 * lamE s n Z ^ 366 = lamE s n Z ^ 372 := by ring
        linarith
    _ ≤ lamE s n Z * lamE s n Z ^ 372 := by nlinarith
    _ = lamE s n Z ^ 373 := by ring

lemma mB_le (hn : 1 ≤ n) (hZ : 1 ≤ Z) {K : ℤ} (hK0 : 0 ≤ K) (hK : K ≤ lamE s n Z ^ 183) :
    mB n K ≤ lamE s n Z ^ 1308 := by
  unfold mB
  have hL := lam_two (s := s) hn hZ
  have h445 : (445 : ℤ) ≤ lamE s n Z ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 9)
  have hn4 : (n : ℤ) ^ 4 ≤ lamE s n Z ^ 4 := pow_le_pow_left₀ (by positivity) (n_le_lam hZ) 4
  have hK3 : K ^ 3 ≤ lamE s n Z ^ 549 := by
    calc K ^ 3 ≤ (lamE s n Z ^ 183) ^ 3 := pow_le_pow_left₀ hK0 hK 3
      _ = lamE s n Z ^ 549 := by rw [← pow_mul]
  have hf2 : fB n K ^ 2 ≤ lamE s n Z ^ 746 := by
    calc fB n K ^ 2 ≤ (lamE s n Z ^ 373) ^ 2 :=
          pow_le_pow_left₀ (by linarith [fB_one n K]) (fB_le hn hZ hK0 hK) 2
      _ = lamE s n Z ^ 746 := by rw [← pow_mul]
  calc 445 * (n : ℤ) ^ 4 * K ^ 3 * fB n K ^ 2
      ≤ lamE s n Z ^ 9 * lamE s n Z ^ 4 * lamE s n Z ^ 549 * lamE s n Z ^ 746 := by
        apply mul_le_mul _ hf2 (by positivity) (by positivity)
        apply mul_le_mul _ hK3 (pow_nonneg hK0 3) (by positivity)
        exact mul_le_mul h445 hn4 (by positivity) (by positivity)
    _ = lamE s n Z ^ 1308 := by ring

end Budget


/-! ### From `PhaseBits.lean` and `PhaseBitsSolve.lean` -/

variable {n : ℕ}

lemma pow_Z1_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (2 : ℤ) ^ (Z + 1) ≤ lamE s n Z ^ 2 := by
  have := lam_two (s := s) hn hZ
  rw [pow_succ, sq]
  exact mul_le_mul (twoZ_le_lam hn) this (by norm_num) (by linarith)

lemma ctxKval_eq (s n Z : ℕ) :
    ctxKval s n Z = 2 ^ (Z + 1) * ((s : ℤ) * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
  unfold ctxKval; ring

lemma ctxKval_nonneg (s n Z : ℕ) : 0 ≤ ctxKval s n Z := by unfold ctxKval; positivity

/-! ### Arithmetic of the budget (generic in the unit `Lm ≥ 2`) -/

section Bud

variable {Lm K : ℤ} (hL2 : 2 ≤ Lm)
include hL2

lemma cst_le (k : ℕ) {q : ℤ} (hq : q ≤ 2 ^ k) : q ≤ Lm ^ k := le_trans hq (pow_le_pow_left₀ (by norm_num) hL2 k)

lemma bud_solve (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) (hdetB : detB n ≤ Lm ^ 5)
    (hdn : dn n ≤ Lm ^ 6) {X : ℤ} (hX0 : 0 ≤ X) (hX : X ≤ 6 * n * K ^ 2) :
    6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 370 ∧ dn n * K ^ 2 ≤ Lm ^ 372 ∧ detB n * X ≤ Lm ^ 375 ∧
      2 * detB n * X ≤ Lm ^ 376 ∧ 2 * (dn n * K ^ 2) + detB n * X ≤ Lm ^ 376 := by
  have h6 : (6 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
  have hdetB0 : 0 ≤ detB n := (detB_pos n).le
  have hdn0 : 0 ≤ dn n := dn_nonneg n
  have hLm0 : 0 ≤ Lm := by linarith
  have b1 : 6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 370 := by
    calc 6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 3 * Lm * (Lm ^ 183) ^ 2 := by gcongr
      _ = Lm ^ 370 := by ring
  have hXl : X ≤ Lm ^ 370 := le_trans hX b1
  have b2 : dn n * K ^ 2 ≤ Lm ^ 372 := by
    calc dn n * K ^ 2 ≤ Lm ^ 6 * (Lm ^ 183) ^ 2 := by gcongr
      _ = Lm ^ 372 := by ring
  have b3 : detB n * X ≤ Lm ^ 375 := by
    calc detB n * X ≤ Lm ^ 5 * Lm ^ 370 := by gcongr
      _ = Lm ^ 375 := by ring
  have b4 : 2 * detB n * X ≤ Lm ^ 376 := by
    calc 2 * detB n * X ≤ Lm * Lm ^ 5 * Lm ^ 370 := by gcongr
      _ = Lm ^ 376 := by ring
  have p1 : (0 : ℤ) ≤ Lm ^ 372 := pow_nonneg hLm0 _
  have b5 : 2 * (dn n * K ^ 2) ≤ Lm ^ 375 := by
    calc 2 * (dn n * K ^ 2) ≤ Lm ^ 3 * Lm ^ 372 := by
          have : (2 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
          gcongr
      _ = Lm ^ 375 := by ring
  have p2 : (0 : ℤ) ≤ Lm ^ 375 := pow_nonneg hLm0 _
  refine ⟨b1, b2, b3, b4, ?_⟩
  calc 2 * (dn n * K ^ 2) + detB n * X ≤ Lm ^ 375 + Lm ^ 375 := by linarith
    _ = 2 * Lm ^ 375 := by ring
    _ ≤ Lm * Lm ^ 375 := by gcongr
    _ = Lm ^ 376 := by ring

lemma bud_t (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) (hfB : fB n K ≤ Lm ^ 373) :
    (n : ℤ) * K ^ 2 * fB n K ≤ Lm ^ 740 ∧ 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 752 ∧
      73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1122 ∧
      444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1124 ∧
      445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1125 := by
  have hfB0 : 0 ≤ fB n K := by linarith [fB_one n K]
  have h12 : (12 : ℤ) ≤ Lm ^ 4 := cst_le hL2 4 (by norm_num)
  have h73 : (73 : ℤ) ≤ Lm ^ 7 := cst_le hL2 7 (by norm_num)
  have h445 : (445 : ℤ) ≤ Lm ^ 9 := cst_le hL2 9 (by norm_num)
  have b1 : (n : ℤ) * K ^ 2 * fB n K ≤ Lm ^ 740 := by
    calc (n : ℤ) * K ^ 2 * fB n K ≤ Lm * (Lm ^ 183) ^ 2 * Lm ^ 373 := by gcongr
      _ = Lm ^ 740 := by ring
  have b2 : 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 752 := by
    calc 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 4 * Lm ^ 2 * (Lm ^ 373) ^ 2 := by gcongr
      _ = Lm ^ 752 := by ring
  have hY : (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1115 := by
    calc (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 3 * (Lm ^ 183) ^ 2 * (Lm ^ 373) ^ 2 := by gcongr
      _ = Lm ^ 1115 := by ring
  have hY0 : (0 : ℤ) ≤ (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 := by positivity
  have b3 : 73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1122 := by
    calc 73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 = 73 * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 7 * Lm ^ 1115 := by gcongr
      _ = Lm ^ 1122 := by ring
  have b4 : 444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1124 := by
    calc 444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 = 444 * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 9 * Lm ^ 1115 := by gcongr; exact cst_le hL2 9 (by norm_num)
      _ = Lm ^ 1124 := by ring
  have b5 : 445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1125 := by
    calc 445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 = 445 * (n : ℤ) * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 9 * Lm * Lm ^ 1115 := by gcongr
      _ = Lm ^ 1125 := by ring
  exact ⟨b1, b2, b3, b4, b5⟩

lemma bud_corr (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) {M T : ℤ} (hM0 : 0 ≤ M) (hM : M ≤ Lm ^ 1308)
    (hT0 : 0 ≤ T) (hT : T ≤ Lm ^ 388) :
    2 * T * M ≤ Lm ^ 1697 ∧ 2 * K * T * M ≤ Lm ^ 1880 := by
  constructor
  · calc 2 * T * M ≤ Lm * Lm ^ 388 * Lm ^ 1308 := by gcongr
      _ = Lm ^ 1697 := by ring
  · calc 2 * K * T * M ≤ Lm * Lm ^ 183 * Lm ^ 388 * Lm ^ 1308 := by gcongr
      _ = Lm ^ 1880 := by ring

lemma bud_fallback (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) :
    6 * (n : ℤ) * K ≤ Lm ^ 187 ∧ 3 * K ≤ Lm ^ 185 ∧ 19 * (n : ℤ) * K ≤ Lm ^ 189 ∧
      19 * (n : ℤ) * K ^ 3 ≤ Lm ^ 555 ∧ 362 * (n : ℤ) ^ 2 * K ^ 4 ≤ Lm ^ 743 ∧
      362 * (n : ℤ) ^ 2 * K ^ 5 ≤ Lm ^ 926 := by
  have h3 : (3 : ℤ) ≤ Lm ^ 2 := cst_le hL2 2 (by norm_num)
  have h6 : (6 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
  have h19 : (19 : ℤ) ≤ Lm ^ 5 := cst_le hL2 5 (by norm_num)
  have h362 : (362 : ℤ) ≤ Lm ^ 9 := cst_le hL2 9 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 6 * (n : ℤ) * K ≤ Lm ^ 3 * Lm * Lm ^ 183 := by gcongr
      _ = Lm ^ 187 := by ring
  · calc 3 * K ≤ Lm ^ 2 * Lm ^ 183 := by gcongr
      _ = Lm ^ 185 := by ring
  · calc 19 * (n : ℤ) * K ≤ Lm ^ 5 * Lm * Lm ^ 183 := by gcongr
      _ = Lm ^ 189 := by ring
  · calc 19 * (n : ℤ) * K ^ 3 ≤ Lm ^ 5 * Lm * (Lm ^ 183) ^ 3 := by gcongr
      _ = Lm ^ 555 := by ring
  · calc 362 * (n : ℤ) ^ 2 * K ^ 4 ≤ Lm ^ 9 * Lm ^ 2 * (Lm ^ 183) ^ 4 := by gcongr
      _ = Lm ^ 743 := by ring
  · calc 362 * (n : ℤ) ^ 2 * K ^ 5 ≤ Lm ^ 9 * Lm ^ 2 * (Lm ^ 183) ^ 5 := by gcongr
      _ = Lm ^ 926 := by ring

end Bud

/-- The solver bound at a reachable context: `(k+1)·(k!·12^k·max(K²,1))² ≤ lamE^743` for `k ≤ n`, `0 ≤ K ≤ lamE^183`. -/
lemma solve_gB_le {s Z k : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hk : k ≤ n) {K : ℤ} (hK0 : 0 ≤ K)
    (hK : K ≤ lamE s n Z ^ 183) : gB k 12 (K ^ 2) ≤ lamE s n Z ^ 743 := by
  have hL1 := lam_one (s := s) hn hZ
  have hL0 : 0 ≤ lamE s n Z := by linarith
  have hdB : (k.factorial : ℤ) * 12 ^ k ≤ lamE s n Z ^ 5 := by
    refine le_trans ?_ (detB_le (n := n) (s := s) hZ)
    unfold detB
    have h1 : (k.factorial : ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
    have h2 : (12 : ℤ) ^ k ≤ 12 ^ n := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmax : max (K ^ 2) 1 ≤ lamE s n Z ^ 366 := by
    refine max_le ?_ (one_le_pow₀ hL1)
    calc K ^ 2 ≤ (lamE s n Z ^ 183) ^ 2 := by gcongr
      _ = lamE s n Z ^ 366 := by ring
  have hg0 : 0 ≤ gbeta k 12 (K ^ 2) := by
    unfold gbeta; have : (0 : ℤ) ≤ max (K ^ 2) 1 := le_trans zero_le_one (le_max_right _ _); positivity
  have hg : gbeta k 12 (K ^ 2) ≤ lamE s n Z ^ 371 := by
    unfold gbeta
    calc (k.factorial : ℤ) * 12 ^ k * max (K ^ 2) 1 ≤ lamE s n Z ^ 5 * lamE s n Z ^ 366 :=
          mul_le_mul hdB hmax (le_trans zero_le_one (le_max_right _ _)) (pow_nonneg hL0 _)
      _ = lamE s n Z ^ 371 := by ring
  have hk1 : (k : ℤ) + 1 ≤ lamE s n Z := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : (2 : ℤ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
    have h3 : (k : ℤ) < 2 ^ k := by exact_mod_cast h1
    linarith [two_pow_n_le (n := n) (s := s) hZ]
  unfold gB
  calc ((k : ℤ) + 1) * gbeta k 12 (K ^ 2) ^ 2 ≤ lamE s n Z * (lamE s n Z ^ 371) ^ 2 := by gcongr
    _ = lamE s n Z ^ 743 := by ring

end QuiverMutation.SimpleDesc.Evict
