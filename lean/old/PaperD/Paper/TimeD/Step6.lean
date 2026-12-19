import QuiverMutation.Paper.TimeD.Rem84Cost

/-!
# Algorithm 8.1, step 6, for one trial row: descent and check

`runCheckC U w`: run Algorithm 5.2 on `(U, w)` (`descentVC`, which also returns `V = WᵀUW` read off the contact
matrix) and, if it outputs `W`, perform the check of step 6 on `V` (`checkC`).

* `runCheckC_val`: it answers yes iff Algorithm 5.2 outputs some `W` with `GoodV (WᵀUW)` (the acyclic quiver of
  `V = WᵀUW` connected and `G_V` indefinite).
* `runCheckC_cost`: on every input it costs at most
  `descentBound n Z s + checkBound n (s + 1 + 40 n⁴ Z²)` (`Z = bl(h̄)`, `s = bl(ū)`): the entries of `V` are
  contacts of the final basis, bounded by Theorem 5.8.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-- **Step 6 of Algorithm 8.1 for one trial row `w`**: the descent, then the check on `V = WᵀUW`. -/
def runCheckC (U : Mat n) (w : Vec n) : Costed Bool := do
  let r ← descentVC U w
  match r with
  | none => pure false
  | some p => checkC p.2

/-- **Value of step 6 for one row.** -/
theorem runCheckC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    (runCheckC U w).val = true ↔
      ∃ W, Outputs U w W ∧ IsConnected ((Wᵀ * U * W)ᵀ - Wᵀ * U * W) ∧ Indefinite (Wᵀ * U * W + (Wᵀ * U * W)ᵀ) := by
  have hval := descentC_val hU hw
  simp only [runCheckC, Costed.val_bind, (descentVC_val hU hw).1]
  rcases hd : (descentC U w).val with _ | W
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

lemma checkBound_mono (n : ℕ) {K K' : ℕ} (h : K ≤ K') : checkBound n K ≤ checkBound n K' := by
  unfold checkBound
  have h1 : n * (n * (2 * K + 1)) ≤ n * (n * (2 * K' + 1)) := by gcongr
  have h2 : n * (n * (K + 2)) ≤ n * (n * (K' + 2)) := by gcongr
  have h3 : n * (n * (K + 3)) ≤ n * (n * (K' + 3)) := by gcongr
  omega

/-- The bit length of the contacts of Theorem 5.8, in the form `s + 1 + 40 n⁴ Z²`. -/
lemma contactBits_le (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) (hn : 1 ≤ n) :
    Nat.size (2 * ub * n ^ 2) + (2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) + 1) ≤
      Nat.size ub + 1 + 40 * n ^ 4 * Nat.size (hbar w) ^ 2 := by
  have hT := thm_5_8 hU hw ub hUb
  set Z := Nat.size (hbar w)
  have hZ : 1 ≤ Z := one_le_size_hbar hw ⟨0, hn⟩
  have hΩ1 := omega_succ_le hT.2.2.2.2.1 hn hZ
  have hs2 := size_two_mul_sq_le ub n
  have hs3 := size_two_mul_add_three_le (hbar w)
  have hA : (n - 1) * Omega w ≤ n * (5 * (n * (n * (n * Z)))) := Nat.mul_le_mul (by omega) (by omega)
  have hB : 2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) ≤
      2 * (n * (5 * (n * (n * (n * Z))))) * (3 * Z) := Nat.mul_le_mul (by omega) (by omega)
  have e : 2 * (n * (5 * (n * (n * (n * Z))))) * (3 * Z) = 30 * (n ^ 4 * Z ^ 2) := by ring
  have hn4 : 2 * n + 2 ≤ 10 * (n ^ 4 * Z ^ 2) := by
    have : n ≤ n ^ 4 * Z ^ 2 := by
      have : 1 ≤ n ^ 3 * Z ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * (n ^ 3 * Z ^ 2) := Nat.mul_le_mul_left _ this
        _ = n ^ 4 * Z ^ 2 := by ring
    omega
  have e2 : 40 * n ^ 4 * Z ^ 2 = 40 * (n ^ 4 * Z ^ 2) := by ring
  omega

/-- **Cost of step 6 for one row**, on every input. -/
theorem runCheckC_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (runCheckC U w).cost ≤ descentBound n (Nat.size (hbar w)) (Nat.size ub) +
      checkBound n (Nat.size ub + 1 + 40 * n ^ 4 * Nat.size (hbar w) ^ 2) := by
  have hd := descentC_cost hU hw hUb
  have hT := thm_5_8 hU hw ub hUb
  simp only [runCheckC, Costed.cost_bind, (descentVC_val hU hw).2]
  have hVC : (descentVC U w).val = (descentG mulBill none U w).val.map fun T => (outW T.st, vOfT T) := by
    simp [descentVC]
  rw [hVC]
  rcases descentG_sim hU hw mulBill none with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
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

end QuiverMutation.Paper
