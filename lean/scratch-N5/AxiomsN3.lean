import QuiverMutation.WordProblem.Simulate

open WordProblem

#print axioms sim_halts_iff
#print axioms input_lt
#print axioms respects
#print axioms rep_step
#print axioms cleanup_gl
#check @sim_halts_iff
#check @input_lt

/-- toy TM: state 0 writes 1 and goes to state 1; state 1 moves right to state 2 on symbol 1,
    halts on symbol 0; state 2 halts. -/
def toyδ : Turing.TM0.Machine ℕ ℕ := fun q s =>
  if q = 0 then some (1, .write 1)
  else if q = 1 ∧ s = 1 then some (2, .move .right) else none

def toyT : UnivTable where
  nQ := 3
  nS := 2
  δ := toyδ
  d₀ := 1
  dBit0 := 0
  dBit1 := 1
  nQ_pos := by decide
  nS_pos := by decide
  δ_bound := by
    intro q s q' st h
    simp only [toyδ] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, fun s' hs => by cases hs; decide⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, fun s' hs => by cases hs⟩
  d₀_lt := by decide
  dBit0_lt := by decide
  dBit1_lt := by decide

def runMM (mm : ModMachine) : ℕ → ℤ × ℤ → List (ℤ × ℤ)
  | 0, p => [p]
  | n + 1, p => p :: match mm.step p with
    | none => []
    | some p' => runMM mm n p'

#eval M toyT
-- input [] : TM writes 1, then (state 1 reading 1) moves right, state 2 halts on blank
#eval runMM (simMachine toyT) 40 (stD toyT 0, tapeVal toyT [])
-- input [1, 0]
#eval runMM (simMachine toyT) 40 (stD toyT 0, tapeVal toyT [1, 0])
