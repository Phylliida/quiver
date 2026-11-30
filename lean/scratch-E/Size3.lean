import QuiverMutation.WordProblem.Presentation
import QuiverMutation.WordProblem.Simulate
import QuiverMutation.Tang.Instance

open WordProblem Tang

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

def formula (nQ nS : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let M := nS + 2 * nQ + 3
  let n := (3 * nQ + 2) * (nS + 1)
  let k := n + 4
  let R := 4 * n + 2
  let mT := (4 + 2 * k) * (1 + R)
  let nK := mT * 2
  let nFr := nK + 2 * 2
  let NT := ((nK * 2 + nFr * nFr * 4) + nFr) + nFr * (2 * 3)
  (M, n, k, R, mT, NT)

#eval formula 3 2
#eval (simMachine toyT).M
#eval (simMachine toyT).quads.length
#eval (presRels (simMachine toyT)).length
#eval mT (presRels (simMachine toyT))
#eval NT (presRels (simMachine toyT))
