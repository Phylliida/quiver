import QuiverMutation.Paper.Heights.Example64
import QuiverMutation.Paper.Descent.Complete

/-!
# Paper Example 6.4, last claim for `m = 2`: the four trial rows lead the descent to a frame

For each of the rows `(96,-798,500), (288,-1997,1235), (480,-3197,1971), (673,-4397,2707)` (the trial rows of
`ex_6_4_rows`, scale `𝓜 = 1`) we exhibit a frame `(E', L')` of `U_2` and a positive row `ψ` with `w = ψL'`
(Hypothesis (H)); the frames are those of the simple bases of Theorem 3.4(b) for `u ∈ (1, ρ)` (`j = 1`) and
`u ∈ (ρ, ρ²)` (`j = 2, 3, 4`, Example 3.5), in topological order. Then Theorem 5.11 and Proposition 5.4 (PAPA) give
that Algorithm 5.2 outputs `W` with `(WᵀUW, W⁻¹)` a frame.
-/

namespace QuiverMutation.Paper

open Matrix

lemma rr_step {S : Mat 3} {v v' : Vec 3} (h : IsRealRoot S v) (i : Fin 3)
    (he : reflMat S (simple i) *ᵥ v = v') : IsRealRoot S v' := he ▸ IsRealRoot.reflect i h

lemma rr_simple {S : Mat 3} (i : Fin 3) {v : Vec 3} (he : simple i = v) : IsRealRoot S v :=
  he ▸ IsRealRoot.simple i

/-- The frame for `j = 1` (simple basis `(-e₁, e₂ + 2e₁, e₃)`, order `2, 1, 3`). -/
def E64a : Mat 3 := !![1, -2, -2; 0, 1, 0; 0, 0, 1]
def L64a : Mat 3 := !![0, -3, 2; 0, -2, 1; 1, -6, 4]
/-- The frame for `j = 2, 3, 4` (simple basis `(3,2,0), (-2,-1,0), (4,2,1)` of Example 3.5, order `1, 3, 2`). -/
def E64b : Mat 3 := !![1, 0, -2; 0, 1, -2; 0, 0, 1]
def L64b : Mat 3 := !![0, -2, 1; 1, -6, 4; 2, -13, 8]

/-- The positive rows `ψ_j` with `w_j = ψ_j L'`. -/
def psi64 (j : ℕ) : Vec 3 :=
  if j = 1 then ![10, 96, 96] else if j = 2 then ![83, 82, 103] else if j = 3 then ![51, 50, 215]
  else ![15, 15, 329]

lemma frame64a : IsFrame (Um 2) E64a L64a := by
  refine ⟨⟨⟨by decide, by decide⟩, by unfold IsObtuse; decide⟩, by decide, fun i => ?_⟩
  fin_cases i
  · exact rr_simple 2 (by decide)
  · exact rr_step (v := ![-3, -2, 0]) (rr_step (v := ![-1, -2, 0]) (rr_step (v := ![-1, 0, 0])
      (rr_step (v := ![1, 0, 0]) (rr_simple 0 (by decide)) 0 (by decide)) 1 (by decide)) 0 (by decide)) 2
      (by decide)
  · exact rr_step (v := ![2, 1, 0]) (rr_step (v := ![0, 1, 0]) (rr_simple 1 (by decide)) 0 (by decide)) 2
      (by decide)

lemma frame64b : IsFrame (Um 2) E64b L64b := by
  refine ⟨⟨⟨by decide, by decide⟩, by unfold IsObtuse; decide⟩, by decide, fun i => ?_⟩
  fin_cases i
  · exact rr_step (v := ![0, 1, 0]) (rr_simple 1 (by decide)) 2 (by decide)
  · exact rr_step (v := ![-2, -6, -3]) (rr_step (v := ![-2, 0, -3]) (rr_step (v := ![-2, 0, -1])
      (rr_step (v := ![0, 0, -1]) (rr_step (v := ![0, 0, 1]) (rr_simple 2 (by decide)) 2 (by decide)) 0
      (by decide)) 2 (by decide)) 1 (by decide)) 2 (by decide)
  · exact rr_step (v := ![1, 4, 2]) (rr_step (v := ![1, 0, 2]) (rr_step (v := ![1, 0, 0])
      (rr_simple 0 (by decide)) 2 (by decide)) 1 (by decide)) 2 (by decide)

lemma ev_intRow (ψ : Vec 3) (v : Vec 3) : ev (fun i => (ψ i : ℝ)) v = ((ψ ⬝ᵥ v : ℤ) : ℝ) := by
  simp [ev, dotProduct]

/-- Hypothesis (H) for the four trial rows of Example 6.4 (`m = 2`, scale `𝓜 = 1`). -/
lemma hypH_ex64 (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) : HypH (Um 2) (ex64w j) := by
  have hpos : ∀ i, 0 < ((psi64 j i : ℤ) : ℝ) := fun i => by
    have : 0 < psi64 j i := by
      interval_cases j <;> fin_cases i <;> decide
    exact_mod_cast this
  interval_cases j
  · refine ⟨E64a, L64a, fun i => (psi64 1 i : ℝ), frame64a, hpos, Or.inl fun c => ?_⟩
    rw [ev_intRow]; congr 1; fin_cases c <;> decide
  · refine ⟨E64b, L64b, fun i => (psi64 2 i : ℝ), frame64b, hpos, Or.inl fun c => ?_⟩
    rw [ev_intRow]; congr 1; fin_cases c <;> decide
  · refine ⟨E64b, L64b, fun i => (psi64 3 i : ℝ), frame64b, hpos, Or.inl fun c => ?_⟩
    rw [ev_intRow]; congr 1; fin_cases c <;> decide
  · refine ⟨E64b, L64b, fun i => (psi64 4 i : ℝ), frame64b, hpos, Or.inl fun c => ?_⟩
    rw [ev_intRow]; congr 1; fin_cases c <;> decide

/-- **Example 6.4, last claim, for `m = 2`.** Already with the scale `𝓜 = 1` in place of `𝓗^{4n+4}`, each of the four
trial rows `(96,-798,500), (288,-1997,1235), (480,-3197,1971), (673,-4397,2707)` (which satisfy (6.3) with `𝓜 = 1`,
`ex_6_4_rows`) leads the descent to a frame: it satisfies Hypothesis (H), Algorithm 5.2 does not fail on it, and it
outputs `W` with `WᵀU_2W` obtuse and `(WᵀU_2W, W⁻¹)` a frame for `U_2`. -/
theorem ex_6_4_descent (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    HypH (Um 2) (ex64w j) ∧ ¬ Fails (Um 2) (ex64w j) ∧
      ∃ W, Outputs (Um 2) (ex64w j) W ∧ IsObtuse (Wᵀ * Um 2 * W) ∧ IsFrame (Um 2) (Wᵀ * Um 2 * W) W⁻¹ := by
  have hH := hypH_ex64 j hj1 hj4
  obtain ⟨hnf, W, hW, -⟩ := thm_5_11 (Um_isUnitri 2) hH
  have hw : ∀ ℓ, ex64w j ℓ ≠ 0 := fun ℓ => by interval_cases j <;> fin_cases ℓ <;> decide
  exact ⟨hH, hnf, W, hW, prop_5_4 (Um_isUnitri 2) hw hW⟩

end QuiverMutation.Paper
