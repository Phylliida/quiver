import Mathlib

/-!
# Counter machines (P6, §1 of the problem statement)

`docs/prover-prompts-2026-12-08/P6-COUNTER-MACHINE-DISTANCE.md`, §1.

A counter machine with `m` counters and `s` non-halting states has states `Fin (s+1)`; the state
`Fin.last s` is HALT. Each non-halting state carries one instruction `INC(i, q')` or
`JZDEC(i, q', q'')` (if `r_i = 0` go to `q''`, else decrement and go to `q'`). The terminal
configuration is `C_* = (HALT, 0, …, 0)`; halting means reaching `C_*`.

* `Machine.step`, `Machine.runN`, `Machine.HaltsIn`, `Machine.Halts`.
* `Machine.haltsIn_unique`: the running time `T(C)` is unique.
* `Machine.UWalk`: undirected walks in the configuration graph, with stutter steps.
* `Machine.UWalk.haltsIn`: an undirected walk of length `n` from `C` to `C_*` forces `C` to reach
  `C_*` in some `t ≤ n` steps (§5.2 of the proof, "membership … is constant across an edge").
-/

namespace CounterSim

/-- An instruction of a machine with `m` counters and states `Fin (s+1)`. -/
inductive Instr (m s : ℕ) where
  /-- `INC(i, q)`: `r_i ← r_i + 1`, go to `q`. -/
  | inc (i : Fin m) (q : Fin (s + 1))
  /-- `JZDEC(i, q, q')`: if `r_i = 0` go to `q'`, else `r_i ← r_i − 1` and go to `q`. -/
  | jzdec (i : Fin m) (q q' : Fin (s + 1))
  deriving DecidableEq

/-- A counter machine: one instruction per non-halting state `Fin s`; HALT is `Fin.last s`. -/
def Machine (m s : ℕ) := Fin s → Instr m s

/-- A configuration `(q, r_1, …, r_m)`. -/
@[ext] structure Config (m s : ℕ) where
  q : Fin (s + 1)
  r : Fin m → ℕ
  deriving DecidableEq

variable {m s : ℕ}

/-- The terminal configuration `C_* = (HALT, 0, …, 0)`. -/
def terminal : Config m s := ⟨Fin.last s, 0⟩

namespace Machine

variable (M : Machine m s)

/-- Execute one instruction (`none` at HALT). -/
def step (C : Config m s) : Option (Config m s) :=
  if h : (C.q : ℕ) < s then
    match M ⟨C.q, h⟩ with
    | .inc i q => some ⟨q, Function.update C.r i (C.r i + 1)⟩
    | .jzdec i q q' => if C.r i = 0 then some ⟨q', C.r⟩ else some ⟨q, Function.update C.r i (C.r i - 1)⟩
  else none

/-- Run `t` instructions. -/
def runN : ℕ → Config m s → Option (Config m s)
  | 0, C => some C
  | t + 1, C => (M.step C).bind (runN t)

/-- The run from `C` reaches `C_*` after exactly `t` instructions (so `T(C) = t`). -/
def HaltsIn (C : Config m s) (t : ℕ) : Prop := M.runN t C = some terminal

/-- The run from `C` reaches the terminal configuration `C_*`. -/
def Halts (C : Config m s) : Prop := ∃ t, M.HaltsIn C t

lemma step_terminal : M.step (terminal : Config m s) = none := by
  simp [step, terminal]

lemma runN_succ' (t : ℕ) (C C' : Config m s) (h : M.step C = some C') :
    M.runN (t + 1) C = M.runN t C' := by
  simp [runN, h]

lemma runN_terminal_succ (t : ℕ) : M.runN (t + 1) (terminal : Config m s) = none := by
  simp [runN, step_terminal]

lemma runN_add (t t' : ℕ) (C : Config m s) :
    M.runN (t + t') C = (M.runN t C).bind (M.runN t') := by
  induction t generalizing C with
  | zero => simp [runN]
  | succ t ih =>
    rw [show t + 1 + t' = (t + t') + 1 by omega]
    simp only [runN]
    cases M.step C with
    | none => rfl
    | some C' => simp [ih]

/-- The running time is unique. -/
theorem haltsIn_unique {C : Config m s} {t t' : ℕ} (h : M.HaltsIn C t) (h' : M.HaltsIn C t') :
    t = t' := by
  wlog hle : t ≤ t' generalizing t t'
  · exact (this h' h (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  cases d with
  | zero => rfl
  | succ d =>
    unfold HaltsIn at h h'
    rw [runN_add, h] at h'
    simp [runN_terminal_succ] at h'

/-- One step of an undirected walk with stutters: equal, a forward edge, or a backward edge. -/
def UStep (C C' : Config m s) : Prop := C = C' ∨ M.step C = some C' ∨ M.step C' = some C

/-- `UWalk M n C C'`: an undirected walk of `n` steps (stutters allowed) from `C` to `C'`. -/
inductive UWalk : ℕ → Config m s → Config m s → Prop
  | nil (C : Config m s) : UWalk 0 C C
  | cons {n : ℕ} {C C' C'' : Config m s} : M.UStep C C' → UWalk n C' C'' → UWalk (n + 1) C C''

/-- An undirected walk of length `n` from `C` to `C_*` forces `C` to reach `C_*` within `n` steps. -/
theorem UWalk.haltsIn {n : ℕ} {C : Config m s} (h : M.UWalk n C terminal) :
    ∃ t ≤ n, M.HaltsIn C t := by
  generalize hT : (terminal : Config m s) = T at h
  induction h with
  | nil C => exact ⟨0, le_rfl, by simp [HaltsIn, runN, hT]⟩
  | @cons n C C' C'' hs _ ih =>
    obtain ⟨t, htn, ht⟩ := ih hT
    rcases hs with rfl | hf | hb
    · exact ⟨t, by omega, ht⟩
    · exact ⟨t + 1, by omega, by rw [HaltsIn, runN_succ' M t C C' hf]; exact ht⟩
    · cases t with
      | zero =>
        simp only [HaltsIn, runN, Option.some.injEq] at ht
        rw [ht, step_terminal] at hb; exact absurd hb (by simp)
      | succ t =>
        refine ⟨t, by omega, ?_⟩
        unfold HaltsIn at ht ⊢
        rwa [runN_succ' M t C' C hb] at ht

end Machine

end CounterSim
