import QuiverMutation.FinChecks.FrozenRow
import QuiverMutation.Tang.GMat

/-!
# The nonuniform flat register (wiki CONSTRUCTIONS "nonuniform flat register")

`docs/size-reduction/numerics/ig3_check3.py` (`prover-logs/improved-gadget-3.txt` lines 2658–3147).

* `PF_v`, `budget_PF`: `P v = 0` for `v = (2,2,1,1,1)`, budgets `(4,4,6,6,2)`; vertices `1, 2, 5` are flat
  (`S_k = 2 v_k`), `3, 4` strict.
* `flat_register`: the word `12` repeated `t` times restores `P` and moves the frozen row to
  `q_t = (2+4t, −4t, −2, −2, 0)`, **for every `t`**.
* `flatReach_iff`: the labelled flat orbit of `P` (flat mutations, kernel vector `v` fixed) has exactly the
  four elements `P, μ₁P, μ₅P, μ₁μ₅P`.
-/

namespace FinChecks

open QuiverMutation Matrix

def PF : Mat 5 := !![0, 2, -2, -2, 0; -2, 0, 2, 2, 0; 2, -2, 0, 2, -2; 2, -2, -2, 0, 2; 0, 0, 2, -2, 0]
def vF : Vec 5 := ![2, 2, 1, 1, 1]

lemma isSkew_PF : IsSkew PF := by decide

theorem PF_v : PF *ᵥ vF = 0 := by decide

theorem budget_PF : (fun k => Tang.budget PF vF k) = ![4, 4, 6, 6, 2] := by decide

/-- Flat vertices: `S_k = 2 v_k` exactly for `k ∈ {1, 2, 5}` (0-based `0, 1, 4`). -/
theorem flat_PF (k : Fin 5) : Tang.budget PF vF k = 2 * vF k ↔ k = 0 ∨ k = 1 ∨ k = 4 := by
  revert k; decide

def PF1 : Mat 5 := !![0, -2, 2, 2, 0; 2, 0, -2, -2, 0; -2, 2, 0, 2, -2; -2, 2, -2, 0, 2; 0, 0, 2, -2, 0]

lemma PF_step1 : mutate 0 PF = PF1 := by decide
lemma PF_step2 : mutate 1 PF1 = PF := by decide

/-- The frozen row after `t` repetitions of `12`. -/
def qF (t : ℕ) : Vec 5 := ![2 + 4 * t, -4 * t, -2, -2, 0]

lemma flat_step (t : ℕ) :
    mutateSeq [0, 1] (withRow PF (qF t)) = withRow PF (qF (t + 1)) := by
  rw [show ([0, 1] : List (Fin 6)) = ([0, 1] : List (Fin 5)).map Fin.castSucc from rfl,
    mutateSeq_withRow _ isSkew_PF]
  congr 1
  · decide
  · simp only [rowSeq, PF_step1]
    funext j
    fin_cases j <;> simp [rowStep, pos, PF, PF1, qF] <;> omega

/-- **The word `12` repeated `t` times restores `P` and gives `q_t = (2+4t, −4t, −2, −2, 0)`.** -/
theorem flat_register (t : ℕ) :
    mutateSeq (List.replicate t [0, 1]).flatten (withRow PF (qF 0)) = withRow PF (qF t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ', List.flatten_append, mutateSeq_append, ih]
    simpa using flat_step t

/-! ### The labelled flat orbit -/

/-- Reachability by flat mutations (`S_k(B, v) = 2 v_k`; the kernel vector `v` is then unchanged). -/
inductive FlatReach (v : Vec 5) : Mat 5 → Prop
  | base : FlatReach v PF
  | step {B : Mat 5} (k : Fin 5) : FlatReach v B → Tang.budget B v k = 2 * v k →
      FlatReach v (mutate k B)

def PF5 : Mat 5 := !![0, 2, -2, -2, 0; -2, 0, 2, 2, 0; 2, -2, 0, -2, 2; 2, -2, 2, 0, -2; 0, 0, -2, 2, 0]
def PF15 : Mat 5 := !![0, -2, 2, 2, 0; 2, 0, -2, -2, 0; -2, 2, 0, -2, 2; -2, 2, 2, 0, -2; 0, 0, -2, 2, 0]

/-- The flat orbit as a list. -/
def flatOrbit : List (Mat 5) := [PF, PF1, PF5, PF15]

lemma flatOrbit_closed : ∀ B ∈ flatOrbit, ∀ k : Fin 5, Tang.budget B vF k = 2 * vF k →
    mutate k B ∈ flatOrbit := by
  decide +kernel

/-- **The labelled flat orbit of `P` has exactly four elements.** -/
theorem flatReach_iff (B : Mat 5) : FlatReach vF B ↔ B ∈ flatOrbit := by
  constructor
  · intro h
    induction h with
    | base => simp [flatOrbit]
    | step k _ hk ih => exact flatOrbit_closed _ ih k hk
  · intro h
    simp only [flatOrbit, List.mem_cons, List.not_mem_nil, or_false] at h
    have r1 : FlatReach vF PF1 := by
      rw [← PF_step1]; exact FlatReach.step 0 FlatReach.base (by decide)
    have r5 : FlatReach vF PF5 := by
      rw [show PF5 = mutate 4 PF by decide]; exact FlatReach.step 4 FlatReach.base (by decide)
    rcases h with rfl | rfl | rfl | rfl
    · exact FlatReach.base
    · exact r1
    · exact r5
    · rw [show PF15 = mutate 0 PF5 by decide]
      exact FlatReach.step 0 r5 (by decide)

theorem flatOrbit_nodup : flatOrbit.Nodup := by decide

end FinChecks
