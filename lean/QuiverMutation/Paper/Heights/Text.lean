import QuiverMutation.Paper.Heights.Trial

/-!
# Paper §6.2–6.3: the remarks on exact signs and on rounding

* `Paper.text_6_2_sign` (§6.2 after Lemma 6.2): Part (b) gives exact sign computations: to find the sign of such a
  `γ`, or to decide that `γ = 0`, it suffices to approximate it to within `𝓗^{1-n}/3`.
* `Paper.text_6_3_round` (§6.3, before Theorem 6.3): an integer row `w_j` with (6.3) is obtained by rounding a
  sufficiently good rational approximation of `𝓜(x - t_j y)` (within `1/2`, rounding to the nearest integer).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-- **Paper §6.2, after Lemma 6.2.** Let `γ = P(ρ)` with `|P(ρ')| ≤ 𝓗` at every root `ρ'` of `f` (the hypothesis of
Lemma 6.2(b)). If `γ̃` approximates `γ` to within `𝓗^{1-n}/3`, then `γ = 0` if and only if `|γ̃| ≤ 𝓗^{1-n}/3`, and if
`γ ≠ 0` then `γ̃` has the sign of `γ`. -/
theorem text_6_2_sign {U : Mat n} (hU : IsUnitri U) {ρ : ℝ} (hρ : (realP (fU U)).IsRoot ρ) {β : ℕ} {γ : ℝ}
    (hs : IsSmallExpr (fU U) (Hn n β) ρ γ) {γ' : ℝ}
    (happ : |γ' - γ| ≤ (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 3) :
    (γ = 0 ↔ |γ'| ≤ (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 3) ∧ (γ ≠ 0 → SignType.sign γ' = SignType.sign γ) := by
  set c := (Hn n β : ℝ) ^ (1 - (n : ℤ))
  have hc : 0 < c := zpow_pos (Hn_pos n β) _
  have hlow : γ ≠ 0 → c ≤ |γ| := fun h => lemma_6_2_b hU hρ h hs
  refine ⟨⟨fun h => by rw [h, sub_zero] at happ; exact happ, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hne
    have := hlow hne
    have h2 : |γ| ≤ |γ'| + |γ' - γ| := by
      calc |γ| = |γ' - (γ' - γ)| := by ring_nf
        _ ≤ |γ'| + |γ' - γ| := abs_sub _ _
    linarith
  · have h1 := hlow h
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have : γ' < 0 := by
        rw [abs_of_neg hneg] at h1
        have := (abs_le.1 happ).2
        linarith
      rw [sign_neg this, sign_neg hneg]
    · have : 0 < γ' := by
        rw [abs_of_pos hpos] at h1
        have := (abs_le.1 happ).1
        linarith
      rw [sign_pos this, sign_pos hpos]

/-- **Paper §6.3, (6.3).** Rounding a rational approximation `v'` of `𝓜(x - t_j y)` with `|v' - 𝓜(x - t_j y)| ≤ 1/2`
entrywise to the nearest integers gives an integer row `w_j` with `|w_j - 𝓜(x - t_j y)| ≤ 1` entrywise. -/
theorem text_6_3_round (v : Fin n → ℝ) (v' : Fin n → ℚ) (hv : ∀ i, |(v' i : ℝ) - v i| ≤ 1 / 2) :
    ∀ i, |((round (v' i) : ℤ) : ℝ) - v i| ≤ 1 := by
  intro i
  have h1 : |((round (v' i) : ℤ) : ℚ) - v' i| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (v' i)
  have h1' : |((round (v' i) : ℤ) : ℝ) - (v' i : ℝ)| ≤ 1 / 2 := by
    rw [show ((round (v' i) : ℤ) : ℝ) = (((round (v' i) : ℤ) : ℚ) : ℝ) by norm_cast, ← Rat.cast_sub,
      ← Rat.cast_abs]
    calc ((|((round (v' i) : ℤ) : ℚ) - v' i| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 h1
      _ = 1 / 2 := by norm_num
  calc |((round (v' i) : ℤ) : ℝ) - v i| ≤ |((round (v' i) : ℤ) : ℝ) - (v' i : ℝ)| + |(v' i : ℝ) - v i| :=
        abs_sub_le _ _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add h1' (hv i)
    _ = 1 := by norm_num

end QuiverMutation.Paper
