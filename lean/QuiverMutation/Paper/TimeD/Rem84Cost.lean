import QuiverMutation.Paper.TimeD.Bounds
import QuiverMutation.Paper.TimeD.Check
import QuiverMutation.Paper.Remark84.Rem84

/-!
# Remark 8.4: the good run costs `O(n⁵ Z³)`; the check on an output

Paper, Remark 8.4 (`rem:cost`): "In the run guaranteed by Theorem 6.3, … the entries of `v` are at most
`3n𝓗^{4n+6}`, so they and the contacts have `O(Z)` bits. That run alone costs `O(n⁵Z³) = O(n¹⁷λ³)`. So abandoning
every run whose numbers exceed this bound would give …"

* `rem_8_4_cost`: in the setting of Theorem 6.3 (the hypotheses of `rem_8_4`), some trial row `w_j`,
  `1 ≤ j ≤ n + 1`, has no zero entry, Algorithm 5.2 outputs some `W` on `(U, w_j)`, the costed run costs at most
  `goodBound n Z = 17000 n⁵ Z³` bit operations (`Z = Z63 n β`, the bit bound of Theorem 6.3), and the abandoning
  variant with the cap `2^{2Z}` gives the same output (it does not abandon the good run).
* `checkC_val_output`: the check of step 6 on `V = WᵀUW` for an output `W` decides `GoodV`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits)

variable {n : ℕ}

/-- The bound of `rem_8_4_cost`: `17000 n⁵ Z³`. -/
def goodBound (n Z : ℕ) : ℕ := 17000 * n ^ 5 * Z ^ 3

lemma runBill_le_goodBound {n Z s Ω Y : ℕ} (hn : 1 ≤ n) (hΩ : Ω + 1 ≤ 5 * (n * (n * (n * Z))))
    (hZY : Z ≤ 2 * Y) (hsY : s ≤ Y) (hnY : Nat.size n + 3 ≤ Y) :
    runBill mulBill none n Ω Z s (2 * Y) ≤ goodBound n Y := by
  have hround := round_le n Z (2 * Y) 0 hn none (by simp [capBill])
  unfold runBill goodBound
  have hinit : initBill mulBill none n Z s ≤ 2 * n * (Z + 1) + n * (n * (4 * s + 9)) := by
    unfold initBill capInitBill mulBill; simp only [add_zero]
    have : n * (n * (2 * s + 1 + 2 * 2 + 2 * (s + 2))) = n * (n * (4 * s + 9)) := by ring
    omega
  have hX : 2 * Y + Z + Nat.size n + 3 ≤ 5 * Y := by omega
  have hZ2 : Z + 2 ≤ 3 * Y := by omega
  have h1 : (Ω + 1) * (stepBill n Z (2 * Y) + n * moveBill mulBill none n Z (2 * Y)) ≤
      (5 * (n * (n * (n * (2 * Y))))) * ((111 + 0) * (n * (n * ((3 * Y) * (5 * Y))))) := by
    apply Nat.mul_le_mul
    · calc Ω + 1 ≤ 5 * (n * (n * (n * Z))) := hΩ
        _ ≤ 5 * (n * (n * (n * (2 * Y)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZY)))
    · exact hround.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul hZ2 hX))))
  have e1 : (5 * (n * (n * (n * (2 * Y))))) * ((111 + 0) * (n * (n * ((3 * Y) * (5 * Y))))) =
      16650 * n ^ 5 * Y ^ 3 := by ring
  have hY1 : 1 ≤ Y := by omega
  have h2 : 2 * n * (Z + 1) + n * (n * (4 * s + 9)) ≤ 12 * (n * n * Y) := by
    have a1 : 2 * n * (Z + 1) ≤ 2 * (n * n) * (2 * Y + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_mul_self n)) (by omega)
    have a2 : n * (n * (4 * s + 9)) ≤ n * n * (4 * Y + 9) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have a3 : 2 * (n * n) * (2 * Y + 1) + n * n * (4 * Y + 9) = n * n * (8 * Y + 11) := by ring
    have a4 : n * n * (8 * Y + 11) ≤ n * n * (12 * Y) := Nat.mul_le_mul_left _ (by omega)
    have a5 : n * n * (12 * Y) = 12 * (n * n * Y) := by ring
    omega
  have h3 : n * n * Y ≤ n ^ 5 * Y ^ 3 := by
    have : 1 ≤ n ^ 3 * Y ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * n * Y = n * n * Y * 1 := (mul_one _).symm
      _ ≤ n * n * Y * (n ^ 3 * Y ^ 2) := Nat.mul_le_mul_left _ this
      _ = n ^ 5 * Y ^ 3 := by ring
  have e2 : 17000 * n ^ 5 * Y ^ 3 = 16650 * n ^ 5 * Y ^ 3 + 350 * (n ^ 5 * Y ^ 3) := by ring
  omega

lemma size_succ_le' (b : ℕ) : Nat.size (b + 1) ≤ Nat.size b + 1 := by
  apply Nat.size_le.2
  have := Nat.lt_size_self b
  rw [pow_succ]; omega

/-- **Remark 8.4, the cost of the good run.** In the setting of Theorem 6.3 (the hypotheses of `rem_8_4`), there
is a trial row `w_j`, `1 ≤ j ≤ n + 1`, with no zero entry, on which Algorithm 5.2 outputs some `W`; its costed run
(schoolbook) uses at most `17000 n⁵ Z³` bit operations, `Z = Z63 n β` the bit bound of Theorem 6.3 (`O(n⁵Z³)`), and
the abandoning variant with the cap `2^{2Z}` (all numbers of the good run have at most `2Z` bits, `rem_8_4`) gives
the same output. -/
theorem rem_8_4_cost [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
    (w : ℕ → Vec n)
    (hw : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      |(w j i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ (∀ i, w j i ≠ 0) ∧ (∃ W, Outputs U (w j) W) ∧
      (descentC U (w j)).cost ≤ goodBound n (Z63 n β) ∧
      (descentCapC U (w j) (2 ^ (2 * Z63 n β))).val = (descentC U (w j)).val := by
  obtain ⟨j, hj1, hj2, E', L', ψ, hfr, hψ, hwψ, -, hbarle, hrun, -⟩ :=
    rem_8_4 h6 hβ hρ hρh hρh' w hw
  have hn2 := h6.stand.two_le
  have hn : 1 ≤ n := by omega
  have hU := h6.unitri
  have hH0 : 0 < Hn n β := by have := D_add_one_le_Hn (β := β) hn2; omega
  have hψ0 := rem84_psi_pos hH0 hψ
  have hw0 : ∀ i, w j i ≠ 0 := w_ne_zero hfr hψ0 hwψ
  have hH : HypH U (w j) := ⟨E', L', ψ, hfr, hψ0, Or.inl hwψ⟩
  obtain ⟨-, W, hW, -⟩ := thm_5_11 hU hH
  set Y := Z63 n β
  -- the size hypothesis of the general lemma, from Remark 8.4
  have hK : BitsBound U (w j) none (2 * Y) := by
    intro c st hc hst _
    obtain ⟨-, -, -, hv, hC⟩ := hrun c hc st hst
    exact ⟨hv, hC⟩
  -- the entries of `U`
  have hUb : ∀ a b, |U a b| ≤ ((β + 1 : ℕ) : ℤ) := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [hU.diag a]; simp
    · have := hβ a b hab; push_cast; omega
  have hG := descentG_cost_le hU hw0 monoBill_mulBill none hK hUb
  -- sizes
  have hKdef : Y = 2 + (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := rfl
  have hle1 : Nat.size n + Nat.size β + 2 ≤ (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2))) := by
    have : 1 ≤ (4 * n + 6) * (2 * n ^ 2 * (n + 1)) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc Nat.size n + Nat.size β + 2 = 1 * (Nat.size n + Nat.size β + 2) := (one_mul _).symm
      _ ≤ (4 * n + 6) * (2 * n ^ 2 * (n + 1)) * (Nat.size n + Nat.size β + 2) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have hnY : Nat.size n + 3 ≤ Y := by omega
  have hsY : Nat.size (β + 1) ≤ Y := by have := size_succ_le' β; omega
  have hZY : Nat.size (hbar (w j)) ≤ 2 * Y := by
    have key : |((hbar (w j) : ℕ) : ℤ)| ≤ 3 * n * (Hn n β : ℤ) ^ (4 * n + 6) := by
      have h1 : (hbar (w j) : ℤ) ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := by exact_mod_cast hbarle
      have h2 : (3 : ℤ) * (Hn n β : ℤ) ^ (4 * n + 6) ≤ 3 * n * (Hn n β : ℤ) ^ (4 * n + 6) := by
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn
        have : (0 : ℤ) ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := by positivity
        nlinarith
      rw [Nat.abs_cast]; exact h1.trans h2
    have := rem84_size_entry (by omega) key
    simpa using this
  have hZ1 : 1 ≤ Nat.size (hbar (w j)) := one_le_size_hbar hw0 ⟨0, by omega⟩
  have hΩ := omega_succ_le (thm_5_8 hU hw0 (β + 1) hUb).2.2.2.2.1 hn hZ1
  refine ⟨j, hj1, hj2, hw0, ⟨W, hW⟩, ?_, ?_⟩
  · rw [cost_descentC_eq]
    exact hG.trans (runBill_le_goodBound hn hΩ hZY hsY hnY)
  · apply descentCapC_val hU hw0
    intro c hc st hst
    obtain ⟨-, -, -, hv, hC⟩ := hrun c hc st hst
    have hlt : ∀ x : ℤ, Nat.size x.natAbs ≤ 2 * Y → |x| ≤ ((2 ^ (2 * Y) : ℕ) : ℤ) := by
      intro x hx
      have h1 : x.natAbs < 2 ^ (2 * Y) := lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hx)
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1.le
    exact ⟨fun ℓ i => hlt _ (hv ℓ i), fun ℓ ℓ' => hlt _ (hC ℓ ℓ')⟩

/-- **The check of step 6 on an output of Algorithm 5.2** decides `GoodV (WᵀUW)` (Proposition 5.4: `WᵀUW` is upper
unitriangular). -/
theorem checkC_val_output {U : Mat n} (hU : IsUnitri U) {w : Vec n} (hw : ∀ ℓ, w ℓ ≠ 0) {W : Mat n}
    (h : Outputs U w W) :
    (checkC (Wᵀ * U * W)).val = true ↔
      IsConnected ((Wᵀ * U * W)ᵀ - Wᵀ * U * W) ∧ Indefinite (Wᵀ * U * W + (Wᵀ * U * W)ᵀ) :=
  checkC_val (prop_5_4 hU hw h).2.1.1

end QuiverMutation.Paper
