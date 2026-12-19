import QuiverMutation.Paper.TimeFast.Bill
import QuiverMutation.Paper.TimeD.Step6

/-!
# One run of Algorithm 5.2 under fast multiplication (Remark 8.4, last claim; Theorem 8.3, step 6)

`descentCB fastBill U w` is the costed Algorithm 5.2 of `Paper/TimeD/` (PAPG) with every multiplication and
division charged by `fastBill` (Harvey–van der Hoeven order). PAPG's general lemma `descentG_cost_le` gives, on
every input, the bound `runBill fastBill none n Ω Z s K` = `initBill + (Ω + 1)(stepBill n Z K + n · moveBill …)`,
where `K` bounds the bit lengths of vector entries and contacts (Theorem 5.8: `K ≤ s + 1 + 40n⁴Z²`) and
`Ω + 1 ≤ 5n³Z`. With `Y = s + 1 + 50n⁴Z²` one round costs at most `108 n² Y (⌊log₂ Y⌋ + 1)`:

* `descentFast_cost_Y`: `cost ≤ initBill fastBill none n Z s + 540 n⁵ Z Y (⌊log₂ Y⌋ + 1)`;
* `descentFast_cost`: `cost ≤ 900000 n⁹ Z³ (⌊log₂(nZ)⌋ + 1) + 1700 n⁵ Z (s + 1)(⌊log₂(s + 1)⌋ + 1)`
  (`Z = bl(h̄)`, `s = bl(ū)`): the paper's per-run count `O(n⁹Z⁴)` with one factor `Z` (the coefficient
  length in a schoolbook product) replaced by a logarithm; the second term (the size `s` of the entries of `U`)
  is of lower order whenever `s ≤ Z`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-- The bound of `descentFast_cost`. -/
def fastDescentBound (n Z s : ℕ) : ℕ :=
  900000 * n ^ 9 * Z ^ 3 * (Nat.log 2 (n * Z) + 1) + 1700 * n ^ 5 * Z * (s + 1) * (Nat.log 2 (s + 1) + 1)

/-! ### Arithmetic -/

/-- One round (step 2 and a sweep of at most `n` moves) under the fast bill, if `Y` dominates the bit lengths. -/
lemma fast_round_le {n Z K Y : ℕ} (hn : 1 ≤ n) (hY : K + 2 * Z + 2 * Nat.size n + 6 ≤ Y) :
    stepBill n Z K + n * moveBill fastBill none n Z K ≤ 108 * (n * (n * (Y * (Nat.log 2 Y + 1)))) := by
  set P := Y * (Nat.log 2 Y + 1) with hPdef
  have hYP : Y ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  have hPQ : P ≤ n * P := Nat.le_mul_of_pos_left _ hn
  have hM : fastBill (Z + 2) (K + Z + 3) ≤ P := by
    unfold fastBill
    have h1 : Z + 2 + (K + Z + 3) ≤ Y := by omega
    exact Nat.mul_le_mul h1 (Nat.succ_le_succ (log_mono h1))
  have hnM : n * fastBill (Z + 2) (K + Z + 3) ≤ n * P := Nat.mul_le_mul_left _ hM
  have hnY : n * Y ≤ n * P := Nat.mul_le_mul_left _ hYP
  have hnK : n * (K + Z + 3) ≤ n * Y := Nat.mul_le_mul_left _ (by omega)
  have hnZ : n * (6 * Z + 6) ≤ n * (6 * Y) := Nat.mul_le_mul_left _ (by omega)
  have e6 : n * (6 * Y) = 6 * (n * Y) := by ring
  have hn6 : n ≤ n * Y := Nat.le_mul_of_pos_right _ (by omega)
  have hsn : Nat.size n ≤ n := LinAlg.size_le_self n
  have hc0 : capBill none n Z K = 0 := rfl
  have hmove : moveBill fastBill none n Z K ≤ 101 * (n * P) := by
    unfold moveBill crossBill
    rw [hc0]
    have e : n * (12 * fastBill (Z + 2) (K + Z + 3) + 20 * (K + Z + 3) + 6) =
      12 * (n * fastBill (Z + 2) (K + Z + 3)) + 20 * (n * (K + Z + 3)) + 6 * n := by ring
    rw [e]
    omega
  have hstep : stepBill n Z K ≤ 7 * (n * (n * P)) := by
    unfold stepBill
    have h1 : n * (n * (K + 2 * Z + 2 * Nat.size n + 3)) ≤ n * (n * P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h2 : n * (4 * Z + 2) ≤ n * (4 * P) := Nat.mul_le_mul_left _ (by omega)
    have e2 : n * (4 * P) = 4 * (n * P) := by ring
    have h3 : n * P ≤ n * (n * P) := Nat.le_mul_of_pos_left _ hn
    omega
  have h4 : n * moveBill fastBill none n Z K ≤ n * (101 * (n * P)) := Nat.mul_le_mul_left _ hmove
  have e4 : n * (101 * (n * P)) = 101 * (n * (n * P)) := by ring
  omega

lemma log_four_le : Nat.log 2 4 ≤ 2 := log_le_of_lt_two_pow (by norm_num)

lemma log_add_three_le (s : ℕ) : Nat.log 2 (s + 4) ≤ Nat.log 2 (s + 1) + 2 := by
  apply log_le_of_lt_two_pow
  have := lt_two_pow_log (s + 1)
  rw [pow_succ] at this
  rw [pow_succ, pow_succ, pow_succ]
  omega

/-- The set-up of the contacts under the fast bill. -/
lemma fast_initBill_le (n Z s : ℕ) :
    initBill fastBill none n Z s ≤ 2 * n * (Z + 1) + 27 * (n * (n * ((s + 1) * (Nat.log 2 (s + 1) + 1)))) := by
  unfold initBill
  have hc0 : capInitBill none n s = 0 := rfl
  rw [hc0, add_zero]
  set La := Nat.log 2 (s + 1) + 1
  have h22 : fastBill 2 2 ≤ 12 := by
    unfold fastBill
    have h4 : Nat.log 2 (2 + 2) + 1 ≤ 3 := Nat.succ_le_succ log_four_le
    calc (2 + 2) * (Nat.log 2 (2 + 2) + 1) ≤ 4 * 3 := Nat.mul_le_mul (by norm_num) h4
      _ = 12 := by norm_num
  have h2s : fastBill 2 (s + 2) ≤ 12 * ((s + 1) * La) := by
    unfold fastBill
    have e : 2 + (s + 2) = s + 4 := by ring
    rw [e]
    have hl := log_add_three_le s
    calc (s + 4) * (Nat.log 2 (s + 4) + 1) ≤ (4 * (s + 1)) * (3 * La) := Nat.mul_le_mul (by omega) (by omega)
      _ = 12 * ((s + 1) * La) := by ring
  have hsa : 2 * s + 1 + 12 ≤ 15 * ((s + 1) * La) := by
    have : s + 1 ≤ (s + 1) * La := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hin : 2 * s + 1 + fastBill 2 2 + fastBill 2 (s + 2) ≤ 27 * ((s + 1) * La) := by omega
  have : n * (n * (2 * s + 1 + fastBill 2 2 + fastBill 2 (s + 2))) ≤ n * (n * (27 * ((s + 1) * La))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hin)
  have e : n * (n * (27 * ((s + 1) * La))) = 27 * (n * (n * ((s + 1) * La))) := by ring
  omega

/-- What PAPG's general lemma gives under the fast bill: `runBill ≤ initBill + 540 n⁵ Z Y (⌊log₂ Y⌋ + 1)`,
`Y = s + 1 + 50 n⁴ Z²`. -/
lemma fast_runBill_le_Y {n Z s Ω K : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hΩ : Ω + 1 ≤ 5 * (n * (n * (n * Z))))
    (hK : K ≤ s + 1 + 40 * n ^ 4 * Z ^ 2) :
    runBill fastBill none n Ω Z s K ≤ initBill fastBill none n Z s +
      540 * (n ^ 5 * Z) * ((s + 1 + 50 * n ^ 4 * Z ^ 2) * (Nat.log 2 (s + 1 + 50 * n ^ 4 * Z ^ 2) + 1)) := by
  unfold runBill
  set N4 := n ^ 4 * Z ^ 2 with hN4
  have hN1 : 1 ≤ N4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNn : n ≤ N4 := by
    have : n ≤ n ^ 4 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hNZ : Z ≤ N4 := by
    have : Z ≤ Z ^ 2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hsn : Nat.size n ≤ n := LinAlg.size_le_self n
  have e40 : 40 * n ^ 4 * Z ^ 2 = 40 * N4 := by rw [hN4]; ring
  have e50 : 50 * n ^ 4 * Z ^ 2 = 50 * N4 := by rw [hN4]; ring
  rw [e50]
  set Y := s + 1 + 50 * N4
  have hY : K + 2 * Z + 2 * Nat.size n + 6 ≤ Y := by omega
  have hround := fast_round_le hn hY
  set P := Y * (Nat.log 2 Y + 1)
  have h1 : (Ω + 1) * (stepBill n Z K + n * moveBill fastBill none n Z K) ≤
      (5 * (n * (n * (n * Z)))) * (108 * (n * (n * P))) := Nat.mul_le_mul hΩ hround
  have e : (5 * (n * (n * (n * Z)))) * (108 * (n * (n * P))) = 540 * (n ^ 5 * Z) * P := by ring
  omega

/-- `⌊log₂(50 n⁴Z²)⌋ + 1 ≤ 11(⌊log₂(nZ)⌋ + 1)`. -/
lemma log_fifty_le {n Z : ℕ} (hZ : 1 ≤ Z) :
    Nat.log 2 (50 * (n ^ 4 * Z ^ 2)) + 1 ≤ 11 * (Nat.log 2 (n * Z) + 1) := by
  have h1 : 50 * (n ^ 4 * Z ^ 2) ≤ 64 * (n * Z) ^ 4 := by
    have : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
    have : n ^ 4 * Z ^ 2 ≤ n ^ 4 * Z ^ 4 := Nat.mul_le_mul_left _ this
    have e : (n * Z) ^ 4 = n ^ 4 * Z ^ 4 := by ring
    omega
  have h2 := log_mul_le 64 ((n * Z) ^ 4)
  have h3 := log_pow_le (n * Z) (k := 4) (by norm_num)
  have h4 : Nat.log 2 64 ≤ 6 := log_le_of_lt_two_pow (by norm_num)
  have h5 := log_mono h1
  omega

/-- The final arithmetic: `runBill ≤ fastDescentBound`. -/
lemma fast_runBill_le {n Z s Ω K : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hΩ : Ω + 1 ≤ 5 * (n * (n * (n * Z))))
    (hK : K ≤ s + 1 + 40 * n ^ 4 * Z ^ 2) :
    runBill fastBill none n Ω Z s K ≤ fastDescentBound n Z s := by
  have hR := fast_runBill_le_Y hn hZ hΩ hK
  have hI := fast_initBill_le n Z s
  have e50 : 50 * n ^ 4 * Z ^ 2 = 50 * (n ^ 4 * Z ^ 2) := by ring
  rw [e50] at hR
  have hX := xlog_add_le (s + 1) (50 * (n ^ 4 * Z ^ 2))
  have hl := log_fifty_le (n := n) hZ
  set La := Nat.log 2 (s + 1) + 1
  set Lz := Nat.log 2 (n * Z) + 1
  have hb : 50 * (n ^ 4 * Z ^ 2) * (Nat.log 2 (50 * (n ^ 4 * Z ^ 2)) + 1) ≤ 50 * (n ^ 4 * Z ^ 2) * (11 * Lz) :=
    Nat.mul_le_mul_left _ hl
  set P := (s + 1 + 50 * (n ^ 4 * Z ^ 2)) * (Nat.log 2 (s + 1 + 50 * (n ^ 4 * Z ^ 2)) + 1)
  have hP : P ≤ 3 * ((s + 1) * La) + 1650 * (n ^ 4 * Z ^ 2 * Lz) := by
    have e : 50 * (n ^ 4 * Z ^ 2) * (11 * Lz) = 550 * (n ^ 4 * Z ^ 2 * Lz) := by ring
    omega
  have h1 : 540 * (n ^ 5 * Z) * P ≤ 540 * (n ^ 5 * Z) * (3 * ((s + 1) * La) + 1650 * (n ^ 4 * Z ^ 2 * Lz)) :=
    Nat.mul_le_mul_left _ hP
  have e1 : 540 * (n ^ 5 * Z) * (3 * ((s + 1) * La) + 1650 * (n ^ 4 * Z ^ 2 * Lz)) =
      1620 * (n ^ 5 * Z * (s + 1) * La) + 891000 * (n ^ 9 * Z ^ 3 * Lz) := by ring
  -- the set-up
  have hLz : 1 ≤ Lz := by omega
  have hi1 : 2 * n * (Z + 1) ≤ 4 * (n ^ 9 * Z ^ 3 * Lz) := by
    have : n * Z ≤ n ^ 9 * Z ^ 3 * Lz := by
      have : 1 ≤ n ^ 8 * Z ^ 2 * Lz := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc n * Z = n * Z * 1 := (mul_one _).symm
        _ ≤ n * Z * (n ^ 8 * Z ^ 2 * Lz) := Nat.mul_le_mul_left _ this
        _ = n ^ 9 * Z ^ 3 * Lz := by ring
    have : 2 * n * (Z + 1) ≤ 4 * (n * Z) := by nlinarith
    omega
  have hi2 : n * (n * ((s + 1) * La)) ≤ n ^ 5 * Z * (s + 1) * La := by
    have : 1 ≤ n ^ 3 * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * (n * ((s + 1) * La)) = n * (n * ((s + 1) * La)) * 1 := (mul_one _).symm
      _ ≤ n * (n * ((s + 1) * La)) * (n ^ 3 * Z) := Nat.mul_le_mul_left _ this
      _ = n ^ 5 * Z * (s + 1) * La := by ring
  unfold fastDescentBound
  have e2 : 900000 * n ^ 9 * Z ^ 3 * Lz = 900000 * (n ^ 9 * Z ^ 3 * Lz) := by ring
  have e3 : 1700 * n ^ 5 * Z * (s + 1) * La = 1700 * (n ^ 5 * Z * (s + 1) * La) := by ring
  rw [e2, e3]
  omega

/-! ### One run -/

lemma cost_descentCB_eq (mb : ℕ → ℕ → ℕ) (U : Mat n) (w : Vec n) :
    (descentCB mb U w).cost = (descentG mb none U w).cost := by
  simp [descentCB]

/-- The bit lengths of vector entries and contacts on every reached state (Theorem 5.8), as in `descentC_cost`. -/
lemma bitsBound_thm58 (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    BitsBound U w none (Nat.size (2 * ub * n ^ 2) + (2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) + 1)) := by
  have hT := thm_5_8 hU hw ub hUb
  intro c st hc hst _
  refine ⟨fun ℓ i => ?_, fun ℓ ℓ' => hT.2.2.2.2.2.2 c hc st hst ℓ ℓ'⟩
  have h1 := hT.2.2.2.2.2.1 c hc st hst ℓ i
  have h2 : (n - 1) * Omega w * Nat.size (2 * hbar w + 3) ≤ 2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  exact h1.trans (by omega)

/-- **One run of Algorithm 5.2 under fast multiplication: what the general lemma gives.** On every input (`U`
upper unitriangular with entries at most `ū`, `w` without zero entry), with `Z = bl(h̄)`, `s = bl(ū)` and
`Y = s + 1 + 50 n⁴ Z²` (a bound for the bit lengths of vector entries and contacts, Theorem 5.8):
`cost ≤ initBill fastBill none n Z s + 540 n⁵ Z · Y(⌊log₂ Y⌋ + 1)` (at most `5n⁴Z` moves, each `O(n)` fast products
and additions of `O(Y)`-bit numbers; step 2 compares `O(n²)` numbers of `O(Y)` bits per round). -/
theorem descentFast_cost_Y (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentCB fastBill U w).cost ≤ initBill fastBill none n (Nat.size (hbar w)) (Nat.size ub) +
      540 * (n ^ 5 * Nat.size (hbar w)) *
        ((Nat.size ub + 1 + 50 * n ^ 4 * Nat.size (hbar w) ^ 2) *
          (Nat.log 2 (Nat.size ub + 1 + 50 * n ^ 4 * Nat.size (hbar w) ^ 2) + 1)) := by
  have hG := descentG_cost_le hU hw monoBill_fastBill none (bitsBound_thm58 hU hw hUb) hUb
  rw [cost_descentCB_eq]
  refine hG.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [runBill, initBill, stepBill, capInitBill]
  have hT := thm_5_8 hU hw ub hUb
  have hZ : 1 ≤ Nat.size (hbar w) := one_le_size_hbar hw ⟨0, hn⟩
  exact fast_runBill_le_Y hn hZ (omega_succ_le hT.2.2.2.2.1 hn hZ) (contactBits_le hU hw hUb hn)

/-- **Theorem 8.3, step 6, under fast multiplication (Remark 8.4, last claim): one run of Algorithm 5.2.**
On every input (`U` upper unitriangular with entries at most `ū` in absolute value, `w` an integer row with no
zero entry), the costed descent with every multiplication and division charged by `fastBill`
(Harvey–van der Hoeven) uses at most
`900000 n⁹ Z³ (⌊log₂(nZ)⌋ + 1) + 1700 n⁵ Z (s + 1)(⌊log₂(s + 1)⌋ + 1)` bit operations, `Z = bl(h̄)` the largest bit
length of an entry of `w`, `s = bl(ū)`. -/
theorem descentFast_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentCB fastBill U w).cost ≤ fastDescentBound n (Nat.size (hbar w)) (Nat.size ub) := by
  have hG := descentG_cost_le hU hw monoBill_fastBill none (bitsBound_thm58 hU hw hUb) hUb
  rw [cost_descentCB_eq]
  refine hG.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [runBill, initBill, stepBill, capInitBill, fastDescentBound]
  have hT := thm_5_8 hU hw ub hUb
  have hZ : 1 ≤ Nat.size (hbar w) := one_le_size_hbar hw ⟨0, hn⟩
  exact fast_runBill_le hn hZ (omega_succ_le hT.2.2.2.2.1 hn hZ) (contactBits_le hU hw hUb hn)

end QuiverMutation.Paper
