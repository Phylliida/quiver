import QuiverMutation.Paper.TimeFast.Descent

/-!
# Step 6 of Algorithm 8.1 under fast multiplication (Remark 8.4, last claim)

* `descentVCB mb`, `runCheckCB mb`: PAPG's `descentVC` / `runCheckC` (descent, then the check on `V = WᵀUW` read off
  the contacts) with the multiplication bill `mb` as a parameter (`runCheckCB mulBill = runCheckC`, by `rfl`).
* `runCheckCB_val`: for every bill, it answers yes iff Algorithm 5.2 outputs some `W` with `GoodV (WᵀUW)`.
* `runCheckFast_cost`: under `fastBill`, on every input it costs at most
  `fastDescentBound n Z s + checkBound n (s + 1 + 40 n⁴ Z²)`.
* `step6Fast_cost`: the `n + 1` trial rows (each run only when the row has no zero entry) cost at most
  `(n + 1)(fastDescentBound n Z s + checkBound n (s + 1 + 40 n⁴ Z²))` if every row has entries of at most `Z` bits.
* `step6Fast_lam`: if moreover `Z ≤ 29 n⁴ λ` and `s ≤ λ` (§8.3: `Z ≤ 29n⁴λ`; `λ ≥ 1` a natural number), this is
  at most `5·10¹¹ · n²² λ³ (⌊log₂(nλ)⌋ + 1)`: step 6 is `Õ(n²²λ³)`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### Step 6 for one row, any bill -/

/-- Algorithm 5.2 with bill `mb`, returning `W` and `V = WᵀUW` (read off the contacts, at no cost). -/
def descentVCB (mb : ℕ → ℕ → ℕ) (U : Mat n) (w : Vec n) : Costed (Option (Mat n × Mat n)) := do
  let r ← descentG mb none U w
  pure (r.map fun T => (outW T.st, vOfT T))

/-- Step 6 of Algorithm 8.1 for one trial row `w`, with bill `mb`: the descent, then the check on `V = WᵀUW`. -/
def runCheckCB (mb : ℕ → ℕ → ℕ) (U : Mat n) (w : Vec n) : Costed Bool := do
  let r ← descentVCB mb U w
  match r with
  | none => pure false
  | some p => checkC p.2

lemma descentVCB_mulBill (U : Mat n) (w : Vec n) : descentVCB mulBill U w = descentVC U w := rfl

lemma runCheckCB_mulBill (U : Mat n) (w : Vec n) : runCheckCB mulBill U w = runCheckC U w := rfl

theorem descentVCB_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) :
    (descentVCB mb U w).val = (descentCB mb U w).val.map (fun W => (W, Wᵀ * U * W)) ∧
      (descentVCB mb U w).cost = (descentCB mb U w).cost := by
  refine ⟨?_, by simp [descentVCB, descentCB]⟩
  simp only [descentVCB, descentCB, Costed.val_bind, Costed.val_pure]
  rcases descentG_sim hU hw mb none with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
  · rw [hv]
    simp only [Option.map_some]
    rw [vOfT_eq hU hw hr]
    rfl
  · rw [hv]; rfl

/-- **Value of step 6 for one row, any bill.** -/
theorem runCheckCB_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) :
    (runCheckCB mb U w).val = true ↔
      ∃ W, Outputs U w W ∧ IsConnected ((Wᵀ * U * W)ᵀ - Wᵀ * U * W) ∧ Indefinite (Wᵀ * U * W + (Wᵀ * U * W)ᵀ) := by
  have hval := descentCB_val hU hw mb
  simp only [runCheckCB, Costed.val_bind, (descentVCB_val hU hw mb).1]
  rcases hd : (descentCB mb U w).val with _ | W
  · simp only [Option.map_none, Costed.val_pure, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro W hW
    have := (hval.1 W).2 hW
    rw [hd] at this; cases this
  · simp only [Option.map_some]
    have hW : Outputs U w W := (hval.1 W).1 hd
    rw [checkC_val_output hU hw hW]
    constructor
    · intro h; exact ⟨W, hW, h⟩
    · rintro ⟨W', hW', h⟩
      rw [outputs_unique hW hW']; exact h

/-- **Cost of step 6 for one row under fast multiplication**, on every input. -/
theorem runCheckFast_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (runCheckCB fastBill U w).cost ≤ fastDescentBound n (Nat.size (hbar w)) (Nat.size ub) +
      checkBound n (Nat.size ub + 1 + 40 * n ^ 4 * Nat.size (hbar w) ^ 2) := by
  have hd := descentFast_cost hU hw hUb
  have hT := thm_5_8 hU hw ub hUb
  simp only [runCheckCB, Costed.cost_bind, (descentVCB_val hU hw fastBill).2]
  have hVC : (descentVCB fastBill U w).val =
      (descentG fastBill none U w).val.map fun T => (outW T.st, vOfT T) := by
    simp [descentVCB]
  rw [hVC]
  rcases descentG_sim hU hw fastBill none with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
  · rw [hv]
    simp only [Option.map_some]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have : (checkC (vOfT (liftT U w st'))).cost ≤ checkBound 0 (Nat.size ub + 1 + 40 * 0 ^ 4 *
          Nat.size (hbar w) ^ 2) := checkC_cost _ (fun i => i.elim0)
      omega
    have hK : ∀ a b, Nat.size ((vOfT (liftT U w st')) a b).natAbs ≤
        Nat.size (2 * ub * n ^ 2) + (2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) + 1) := by
      intro a b
      simp only [vOfT, liftT, Matrix.of_apply]
      split_ifs
      · exact hT.2.2.2.2.2.2 _ hr st' rfl _ _
      · simp only [Int.natAbs_one, Nat.size_one]; omega
      · simp only [Int.natAbs_zero, Nat.size_zero]; omega
    have hc := checkC_cost _ hK
    have := checkBound_mono n (contactBits_le hU hw hUb hn)
    omega
  · rw [hv]
    simp only [Option.map_none, Costed.cost_pure]
    omega

/-! ### The `n + 1` trial rows -/

lemma fastDescentBound_mono (n : ℕ) {Z Z' s s' : ℕ} (hZ : Z ≤ Z') (hs : s ≤ s') :
    fastDescentBound n Z s ≤ fastDescentBound n Z' s' := by
  unfold fastDescentBound
  have h1 : Nat.log 2 (n * Z) ≤ Nat.log 2 (n * Z') := log_mono (Nat.mul_le_mul_left _ hZ)
  have h2 : Nat.log 2 (s + 1) ≤ Nat.log 2 (s' + 1) := log_mono (by omega)
  gcongr

/-- **Step 6 under fast multiplication**: the runs on the `n + 1` trial rows `w j` (only rows without zero entry
are run), each with entries of at most `Z` bits, cost at most `(n + 1)(fastDescentBound n Z s + checkBound …)`. -/
theorem step6Fast_cost (hU : IsUnitri U) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) (w : Fin (n + 1) → Vec n) {Z : ℕ}
    (hZ : ∀ j, Nat.size (hbar (w j)) ≤ Z) :
    ∑ j, (if ∀ i, w j i ≠ 0 then (runCheckCB fastBill U (w j)).cost else 0) ≤
      (n + 1) * (fastDescentBound n Z (Nat.size ub) + checkBound n (Nat.size ub + 1 + 40 * n ^ 4 * Z ^ 2)) := by
  calc ∑ j, (if ∀ i, w j i ≠ 0 then (runCheckCB fastBill U (w j)).cost else 0)
      ≤ ∑ _j : Fin (n + 1), (fastDescentBound n Z (Nat.size ub) +
          checkBound n (Nat.size ub + 1 + 40 * n ^ 4 * Z ^ 2)) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · refine (runCheckFast_cost hU h hUb).trans ?_
          have h1 := fastDescentBound_mono n (hZ j) (le_refl (Nat.size ub))
          have h2 : Nat.size ub + 1 + 40 * n ^ 4 * Nat.size (hbar (w j)) ^ 2 ≤
              Nat.size ub + 1 + 40 * n ^ 4 * Z ^ 2 := by
            have : Nat.size (hbar (w j)) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (hZ j) 2
            have : 40 * n ^ 4 * Nat.size (hbar (w j)) ^ 2 ≤ 40 * n ^ 4 * Z ^ 2 := Nat.mul_le_mul_left _ this
            omega
          have h3 := checkBound_mono n h2
          omega
        · exact Nat.zero_le _
    _ = _ := by simp

/-! ### In terms of `λ` -/

/-- `fastDescentBound n Z s ≤ 241500000000 n²¹ λ³ (⌊log₂(nλ)⌋ + 1)` when `Z ≤ 29 n⁴ λ`, `s ≤ λ`. -/
lemma fastDescentBound_lam {n Z s lam : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ lam) (hZ : Z ≤ 29 * n ^ 4 * lam)
    (hs : s ≤ lam) :
    fastDescentBound n Z s ≤ 241500000000 * (n ^ 21 * lam ^ 3 * (Nat.log 2 (n * lam) + 1)) := by
  refine (fastDescentBound_mono n hZ hs).trans ?_
  unfold fastDescentBound
  set L := Nat.log 2 (n * lam) + 1 with hL
  -- the logarithms
  have hA : Nat.log 2 (n * (29 * n ^ 4 * lam)) + 1 ≤ 11 * L := by
    have h1 : n * (29 * n ^ 4 * lam) ≤ 32 * (n * lam) ^ 5 := by
      have : lam ≤ lam ^ 5 := by
        calc lam = lam ^ 1 := (pow_one lam).symm
          _ ≤ lam ^ 5 := Nat.pow_le_pow_right hl (by norm_num)
      have e1 : n * (29 * n ^ 4 * lam) = 29 * (n ^ 5 * lam) := by ring
      have e2 : 32 * (n * lam) ^ 5 = 32 * (n ^ 5 * lam ^ 5) := by ring
      rw [e1, e2]
      have : n ^ 5 * lam ≤ n ^ 5 * lam ^ 5 := Nat.mul_le_mul_left _ this
      omega
    have h2 := log_mul_le 32 ((n * lam) ^ 5)
    have h3 := log_pow_le (n * lam) (k := 5) (by norm_num)
    have h4 : Nat.log 2 32 ≤ 5 := log_le_of_lt_two_pow (by norm_num)
    have h5 := log_mono h1
    omega
  have hB : Nat.log 2 (lam + 1) + 1 ≤ 3 * L := by
    have h1 : lam + 1 ≤ 2 * (n * lam) := by nlinarith
    have h2 := log_mul_le 2 (n * lam)
    have h4 : Nat.log 2 2 ≤ 1 := log_le_of_lt_two_pow (by norm_num)
    have h5 := log_mono h1
    omega
  have hL1 : 1 ≤ L := by omega
  -- first term
  have t1 : 900000 * n ^ 9 * (29 * n ^ 4 * lam) ^ 3 * (Nat.log 2 (n * (29 * n ^ 4 * lam)) + 1) ≤
      241451100000 * (n ^ 21 * lam ^ 3 * L) := by
    have e : 900000 * n ^ 9 * (29 * n ^ 4 * lam) ^ 3 = 21950100000 * (n ^ 21 * lam ^ 3) := by ring
    rw [e]
    calc 21950100000 * (n ^ 21 * lam ^ 3) * (Nat.log 2 (n * (29 * n ^ 4 * lam)) + 1)
        ≤ 21950100000 * (n ^ 21 * lam ^ 3) * (11 * L) := Nat.mul_le_mul_left _ hA
      _ = 241451100000 * (n ^ 21 * lam ^ 3 * L) := by ring
  -- second term
  have t2 : 1700 * n ^ 5 * (29 * n ^ 4 * lam) * (lam + 1) * (Nat.log 2 (lam + 1) + 1) ≤
      295800 * (n ^ 21 * lam ^ 3 * L) := by
    have e : 1700 * n ^ 5 * (29 * n ^ 4 * lam) * (lam + 1) = 49300 * (n ^ 9 * lam * (lam + 1)) := by ring
    rw [e]
    have h1 : n ^ 9 * lam * (lam + 1) ≤ 2 * (n ^ 21 * lam ^ 3) := by
      have a1 : lam + 1 ≤ 2 * lam := by omega
      have a2 : n ^ 9 ≤ n ^ 21 := Nat.pow_le_pow_right hn (by norm_num)
      have a3 : lam ^ 2 ≤ lam ^ 3 := Nat.pow_le_pow_right hl (by norm_num)
      calc n ^ 9 * lam * (lam + 1) ≤ n ^ 9 * lam * (2 * lam) := Nat.mul_le_mul_left _ a1
        _ = 2 * (n ^ 9 * lam ^ 2) := by ring
        _ ≤ 2 * (n ^ 21 * lam ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a2 a3)
    calc 49300 * (n ^ 9 * lam * (lam + 1)) * (Nat.log 2 (lam + 1) + 1)
        ≤ 49300 * (2 * (n ^ 21 * lam ^ 3)) * (3 * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hB
      _ = 295800 * (n ^ 21 * lam ^ 3 * L) := by ring
  omega

/-- `checkBound n K ≤ 5700000000 n²¹ λ³ (⌊log₂(nλ)⌋ + 1)` for the contacts' bit length
`K = s + 1 + 40n⁴Z²`, when `Z ≤ 29 n⁴ λ`, `s ≤ λ`. -/
lemma checkBound_lam {n Z s lam : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ lam) (hZ : Z ≤ 29 * n ^ 4 * lam) (hs : s ≤ lam) :
    checkBound n (s + 1 + 40 * n ^ 4 * Z ^ 2) ≤ 5700000000 * (n ^ 21 * lam ^ 3 * (Nat.log 2 (n * lam) + 1)) := by
  set L := Nat.log 2 (n * lam) + 1 with hL
  have hL1 : 1 ≤ L := by omega
  set X := n ^ 21 * lam ^ 3 * L with hX
  -- the contacts' bit length
  have hK : s + 1 + 40 * n ^ 4 * Z ^ 2 ≤ 33642 * (n ^ 12 * lam ^ 2) := by
    have h1 : Z ^ 2 ≤ (29 * n ^ 4 * lam) ^ 2 := Nat.pow_le_pow_left hZ 2
    have h2 : 40 * n ^ 4 * Z ^ 2 ≤ 40 * n ^ 4 * (29 * n ^ 4 * lam) ^ 2 := Nat.mul_le_mul_left _ h1
    have e : 40 * n ^ 4 * (29 * n ^ 4 * lam) ^ 2 = 33640 * (n ^ 12 * lam ^ 2) := by ring
    have h3 : lam + 1 ≤ 2 * (n ^ 12 * lam ^ 2) := by
      have : lam ≤ n ^ 12 * lam ^ 2 := by
        have : 1 ≤ n ^ 12 * lam := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc lam = lam * 1 := (mul_one _).symm
          _ ≤ lam * (n ^ 12 * lam) := Nat.mul_le_mul_left _ this
          _ = n ^ 12 * lam ^ 2 := by ring
      omega
    omega
  refine (checkBound_mono n hK).trans ?_
  unfold checkBound Plane.Bit.pivotBill Plane.Bit.ratW Plane.Bit.detW
  set K := 33642 * (n ^ 12 * lam ^ 2) with hKdef
  -- n²(4K + 11) ≤ 15 n² K
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have c1 : n * (n * (2 * K + 1)) + n * (n * (K + 2)) + n * (n * (K + 3)) + n * (n * 5) ≤
      15 * (n * (n * K)) := by
    have : n * (n * (2 * K + 1)) + n * (n * (K + 2)) + n * (n * (K + 3)) + n * (n * 5) =
        n * (n * (4 * K + 11)) := by ring
    rw [this]
    have : n * (n * (4 * K + 11)) ≤ n * (n * (15 * K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have e : n * (n * (15 * K)) = 15 * (n * (n * K)) := by ring
    omega
  have c2 : n * (n * K) ≤ 33642 * X := by
    have e : n * (n * K) = 33642 * (n ^ 14 * lam ^ 2) := by rw [hKdef]; ring
    rw [e]
    apply Nat.mul_le_mul_left
    have a2 : n ^ 14 ≤ n ^ 21 := Nat.pow_le_pow_right hn (by norm_num)
    have a3 : lam ^ 2 ≤ lam ^ 3 := Nat.pow_le_pow_right hl (by norm_num)
    calc n ^ 14 * lam ^ 2 ≤ n ^ 21 * lam ^ 3 := Nat.mul_le_mul a2 a3
      _ = n ^ 21 * lam ^ 3 * 1 := (mul_one _).symm
      _ ≤ X := Nat.mul_le_mul_left _ hL1
  have hXn : n ^ 11 ≤ X := by
    have a2 : n ^ 11 ≤ n ^ 21 := Nat.pow_le_pow_right hn (by norm_num)
    have a3 : 1 ≤ lam ^ 3 * L := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n ^ 11 ≤ n ^ 21 := a2
      _ = n ^ 21 * 1 := (mul_one _).symm
      _ ≤ n ^ 21 * (lam ^ 3 * L) := Nat.mul_le_mul_left _ a3
      _ = X := by rw [hX]; ring
  have c3 : n ^ 3 * (Nat.size n + 1) ≤ 2 * X := by
    have : Nat.size n + 1 ≤ 2 * n := by have := LinAlg.size_le_self n; omega
    have h : n ^ 3 * (Nat.size n + 1) ≤ n ^ 3 * (2 * n) := Nat.mul_le_mul_left _ this
    have e : n ^ 3 * (2 * n) = 2 * n ^ 4 := by ring
    have : n ^ 4 ≤ n ^ 11 := Nat.pow_le_pow_right hn (by norm_num)
    omega
  have c4 : n * (256 * (n + 2) ^ 4 * (4 * (2 * (n + 2 + (n * n + 2 * n) + 1) + 2) + n) ^ 3) ≤
      5694624000 * X := by
    have a1 : (n + 2) ^ 4 ≤ (3 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : (4 * (2 * (n + 2 + (n * n + 2 * n) + 1) + 2) + n) ^ 3 ≤ (65 * n ^ 2) ^ 3 :=
      Nat.pow_le_pow_left (by nlinarith) 3
    have a3 : n * (256 * (n + 2) ^ 4 * (4 * (2 * (n + 2 + (n * n + 2 * n) + 1) + 2) + n) ^ 3) ≤
        n * (256 * (3 * n) ^ 4 * (65 * n ^ 2) ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) a2)
    have e : n * (256 * (3 * n) ^ 4 * (65 * n ^ 2) ^ 3) = 5694624000 * n ^ 11 := by ring
    have : 5694624000 * n ^ 11 ≤ 5694624000 * X := Nat.mul_le_mul_left _ hXn
    omega
  omega

/-- **Step 6 under fast multiplication, in terms of `λ`** (proof of Theorem 8.3, *Step 6*, with Remark 8.4's fast
multiplication): if the trial rows have entries of at most `Z ≤ 29 n⁴ λ` bits (§8.3) and the entries of `U` have
at most `λ` bits, the `n + 1` runs of step 6 cost at most `5·10¹¹ · n²² λ³ (⌊log₂(nλ)⌋ + 1)` bit operations. -/
theorem step6Fast_lam (hU : IsUnitri U) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) (w : Fin (n + 1) → Vec n)
    {Z lam : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ lam) (hZ : ∀ j, Nat.size (hbar (w j)) ≤ Z) (hZl : Z ≤ 29 * n ^ 4 * lam)
    (hs : Nat.size ub ≤ lam) :
    ∑ j, (if ∀ i, w j i ≠ 0 then (runCheckCB fastBill U (w j)).cost else 0) ≤
      500000000000 * (n ^ 22 * lam ^ 3 * (Nat.log 2 (n * lam) + 1)) := by
  refine (step6Fast_cost hU hUb w hZ).trans ?_
  have h1 := fastDescentBound_lam hn hl hZl hs
  have h2 := checkBound_lam hn hl hZl hs
  set X := n ^ 21 * lam ^ 3 * (Nat.log 2 (n * lam) + 1)
  have h3 : (n + 1) * (fastDescentBound n Z (Nat.size ub) + checkBound n (Nat.size ub + 1 + 40 * n ^ 4 * Z ^ 2)) ≤
      (2 * n) * (247200000000 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : (2 * n) * (247200000000 * X) = 494400000000 * (n ^ 22 * lam ^ 3 * (Nat.log 2 (n * lam) + 1)) := by
    simp only [X]; ring
  omega

end QuiverMutation.Paper
