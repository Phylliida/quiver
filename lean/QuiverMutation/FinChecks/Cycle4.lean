import QuiverMutation.FinChecks.Transport
import QuiverMutation.FinChecks.Gadgets

/-!
# The weight-4 4-cycle register (wiki CONSTRUCTIONS "weight-4 4-cycle": `ℤ`, eigenvalue `7+4√3`)

`prover-logs/improved-gadget-3.txt` lines 3995–4050 (§5 "corank two really can support infinite
strict-growth dynamics").

* `ker_H4`, `budget_H4`: kernel `{(a,b,a,b)}`, strict budgets at `𝟏`.
* `run_13`, `run_24`: the pair moves `13`, `24` negate `P` and act as `(a,b) ↦ (4b−a, b)`, `(a, 4a−b)`.
* `run_T`, `run_Tpow`: Tang's word `T = 1324` restores `P` and acts by `R_T = [[−1,4],[−4,15]]`;
  `charpoly_RT`: `λ² − 14λ + 1` (roots `7 ± 4√3`), `RT_root`; `table_T`: the orbit of `(1,1)`.
* `RT_pow_injective`: the powers of `R_T` are pairwise distinct (`⟨T⟩` acts as an infinite cyclic group).
-/

namespace FinChecks

open QuiverMutation Matrix

lemma isSkew_H4 : IsSkew H4 := by decide

def E4 : Matrix (Fin 4) (Fin 2) ℤ := !![1, 0; 0, 1; 1, 0; 0, 1]

theorem ker_H4 (v : Vec 4) : H4 *ᵥ v = 0 ↔ ∃ t : Fin 2 → ℤ, v = E4 *ᵥ t := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [H4, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    exact ⟨![v 0, v 1], funext fun i => by
      fin_cases i <;> simp [E4, mulVec, dotProduct, Fin.sum_univ_two] <;> omega⟩
  · rintro ⟨t, rfl⟩
    rw [mulVec_mulVec, show H4 * E4 = 0 by decide, zero_mulVec]

theorem budget_H4 (k : Fin 4) : 2 * (1 : ℤ) < Tang.budget H4 (fun _ => 1) k := by
  revert k; decide

theorem mutateSeq_13 : mutateSeq [0, 2] H4 = -H4 := by decide
theorem mutateSeq_24 : mutateSeq [1, 3] (-H4) = H4 := by decide

theorem run_13 (t : Fin 2 → ℤ) :
    Tang.St.run [0, 2] ⟨H4, E4 *ᵥ t⟩ = ⟨-H4, E4 *ᵥ (!![-1, 4; 0, 1] *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_H4, mutateSeq_13, mulVec_mulVec,
    show TM [0, 2] H4 * E4 = E4 * !![-1, 4; 0, 1] by decide, ← mulVec_mulVec]

theorem run_24 (t : Fin 2 → ℤ) :
    Tang.St.run [1, 3] ⟨-H4, E4 *ᵥ t⟩ = ⟨H4, E4 *ᵥ (!![1, 0; 4, -1] *ᵥ t)⟩ := by
  have hs : IsSkew (-H4) := by decide
  rw [run_eq _ _ hs, mutateSeq_24, mulVec_mulVec,
    show TM [1, 3] (-H4) * E4 = E4 * !![1, 0; 4, -1] by decide, ← mulVec_mulVec]

/-- `R_T`. -/
def RT : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 4; -4, 15]

def wT : List (Fin 4) := [0, 2, 1, 3]

theorem run_T (t : Fin 2 → ℤ) : Tang.St.run wT ⟨H4, E4 *ᵥ t⟩ = ⟨H4, E4 *ᵥ (RT *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_H4, show mutateSeq wT H4 = H4 by decide, mulVec_mulVec,
    show TM wT H4 * E4 = E4 * RT by decide, ← mulVec_mulVec]

theorem run_Tpow (m : ℕ) (t : Fin 2 → ℤ) :
    Tang.St.run (List.replicate m wT).flatten ⟨H4, E4 *ᵥ t⟩ = ⟨H4, E4 *ᵥ ((RT ^ m) *ᵥ t)⟩ := by
  induction m generalizing t with
  | zero => simp [Tang.St.run]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, run_append', run_T, ih, pow_succ, ← mulVec_mulVec]

/-- The characteristic polynomial of `R_T` is `X² − 14X + 1`. -/
theorem charpoly_RT : RT.charpoly = Polynomial.X ^ 2 - Polynomial.C 14 * Polynomial.X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [RT]
  ring_nf

/-- `7 + 4√3` is a root (eigenvalue of `R_T`). -/
theorem RT_root : (7 + 4 * Real.sqrt 3) ^ 2 - 14 * (7 + 4 * Real.sqrt 3) + 1 = 0 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

/-- The orbit of `(1,1)` under `T`: `(3,11)`, `(41,153)`, `(571,2131)`, `(7953,29681)`. -/
theorem table_T : RT *ᵥ ![1, 1] = ![3, 11] ∧ (RT ^ 2) *ᵥ ![1, 1] = ![41, 153] ∧
    (RT ^ 3) *ᵥ ![1, 1] = ![571, 2131] ∧ (RT ^ 4) *ᵥ ![1, 1] = ![7953, 29681] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

lemma RT_step (v : Fin 2 → ℤ) (h0 : 0 < v 0) (h1 : v 0 ≤ v 1) :
    0 < (RT *ᵥ v) 0 ∧ (RT *ᵥ v) 0 ≤ (RT *ᵥ v) 1 ∧ v 1 < (RT *ᵥ v) 1 := by
  simp [RT, mulVec, dotProduct, Fin.sum_univ_two]; omega

lemma RT_pow_inv (m : ℕ) : 0 < ((RT ^ m) *ᵥ ![1, 1]) 0 ∧
    ((RT ^ m) *ᵥ ![1, 1]) 0 ≤ ((RT ^ m) *ᵥ ![1, 1]) 1 ∧ (m : ℤ) + 1 ≤ ((RT ^ m) *ᵥ ![1, 1]) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec]
    obtain ⟨a, b, c⟩ := RT_step _ ih.1 ih.2.1
    push_cast; omega

/-- **The powers of `T` act by pairwise distinct transformations** (`⟨T⟩ ≅ ℤ` acting faithfully). -/
theorem RT_pow_injective : Function.Injective (fun m : ℕ => RT ^ m) := by
  have hmono : StrictMono (fun m : ℕ => ((RT ^ m) *ᵥ ![1, 1]) 1) := by
    apply strictMono_nat_of_lt_succ
    intro m
    show ((RT ^ m) *ᵥ ![1, 1]) 1 < ((RT ^ (m + 1)) *ᵥ ![1, 1]) 1
    rw [pow_succ', ← mulVec_mulVec]
    exact (RT_step _ (RT_pow_inv m).1 (RT_pow_inv m).2.1).2.2
  intro m m' h
  exact hmono.injective (by simp only at h; rw [h])

end FinChecks
