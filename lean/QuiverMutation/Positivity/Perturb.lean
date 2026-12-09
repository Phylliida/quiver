import QuiverMutation.Positivity.Abel

/-!
# Perturbing a lexicographic functional to a generic real one

`exists_perturb`: if `lex(y₁, y₂)` (real functionals) vanishes on `ℤⁿ` only along `ℚ v`, then for some `ε > 0` the
real functional `y₁ + ε y₂` is generic on `v^⊥` (`GenZ`) and has the same low-degree sign pattern as `lex(y₁,y₂)`.
(Used for every "incoming wall" and every wall of a change-of-monoid element; generalizes the argument of
`incoming_posMod`.)
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- The lexicographic functional `lex(y₁, y₂)` vanishes on `ℤⁿ` only along `ℚ v`. -/
def LexGen (y₁ y₂ : Fin n → ℝ) (v : Fin n →₀ ℕ) : Prop :=
  ∀ c : Fin n → ℤ, zvalZ y₁ c = 0 → zvalZ y₂ c = 0 → ∃ k m : ℤ, k ≠ 0 ∧ k • c = m • toL v

lemma zvalZ_toL' (z : Fin n → ℝ) (a : Fin n →₀ ℕ) : zvalZ z (toL a) = zval z a := zvalZ_toL z a

theorem exists_perturb {y₁ y₂ : Fin n → ℝ} {v : Fin n →₀ ℕ} (hg : LexGen y₁ y₂ v) (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ GenZ (y₁ + ε • y₂) v ∧ SamePat d (y₁ + ε • y₂) (lexZ y₁ y₂) := by
  classical
  set A := (lowExps n d).filter (fun a => zval y₁ a ≠ 0 ∧ zval y₂ a ≠ 0) with hA
  set φ : (Fin n →₀ ℕ) → ℝ := fun a => |zval y₁ a| / |zval y₂ a| with hφ
  have hφpos : ∀ a ∈ A, 0 < φ a := by
    intro a ha
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    exact div_pos (abs_pos.2 h1) (abs_pos.2 h2)
  set ε₀ : ℝ := if h : A.Nonempty then A.inf' h φ else 1 with hε₀def
  have hε₀ : 0 < ε₀ := by
    rw [hε₀def]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 hφpos
    · exact one_pos
  have hε₀le : ∀ a ∈ A, ε₀ ≤ φ a := by
    intro a ha
    have h : A.Nonempty := ⟨a, ha⟩
    rw [hε₀def, dif_pos h]
    exact Finset.inf'_le _ ha
  set f : (Fin n → ℤ) → ℝ := fun c => -(zvalZ y₁ c) / zvalZ y₂ c with hf
  obtain ⟨ε, hε, hεlt, hεf⟩ := exists_avoid (Set.countable_range f) hε₀
  refine ⟨ε, hε, ?_, ?_⟩
  · intro c hc
    rw [zvalZ_add_smul] at hc
    by_cases hc2 : zvalZ y₂ c = 0
    · rw [hc2, mul_zero, add_zero] at hc
      exact hg c hc hc2
    · exfalso
      apply hεf
      refine ⟨c, ?_⟩
      simp only [hf]
      field_simp
      linarith
  · intro a _ hd
    rw [zval_add_smul, zval_lexZ]
    by_cases h1 : zval y₁ a = 0
    · rw [h1, zero_add]
      exact (sgn_mul_pos hε rfl).trans (sgn_lex_of_eq _ rfl).symm
    · refine SgnEq.trans ?_ (sgn_lex_of_ne _ h1).symm
      by_cases h2 : zval y₂ a = 0
      · rw [h2, mul_zero, add_zero]; exact SgnEq.rfl' _
      · apply sgn_add_small
        have ha : a ∈ A := Finset.mem_filter.2 ⟨mem_lowExps.2 hd, h1, h2⟩
        have h3 := lt_of_lt_of_le hεlt (hε₀le a ha)
        rw [hφ, lt_div_iff₀ (abs_pos.2 h2)] at h3
        rw [abs_mul, abs_of_pos hε]
        exact h3

end QuiverMutation.Positivity
