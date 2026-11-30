import QuiverMutation.Exec.PerProgram

/-!
# Standard (write-and-move) Turing machines (milestone S-C1)

`docs/size-reduction/BLUEPRINT-S.md`, §4.1.

A standard machine writes a symbol, moves the head and changes state in one step; an undefined
transition halts. This is the semantics of bbchallenge tables (`Exec.parseStd`) and of the K211/K215
tables of `Exec/ZFMachine.lean` (whose halt label has no transitions). Configurations and tapes are
Mathlib's (`Turing.TM0.Cfg ℕ ℕ`: a state and a `Turing.Tape ℕ` with blank `0`), and a run starts
from `Turing.TM0.init l` (state `0`, head on the first symbol of `l`).

* `StdTM`: `nQ` states, `nS` symbols, a table `δ q s = some (w, D, q')` with bounds.
* `StdTM.step`, `StdTM.Halts` (`StateTransition.eval`), `StdTM.halts_iff_reaches`.
* `stdOK`, `StdTM.ofList`: a machine from a list of `Exec.StdEntry` (entry `nS * q + s`), with the
  bounds checked by a Boolean test (`decide`).

**Towards K211's own semantics** (`docs/executable/K211-PORT.md`, §(c), steps 5–6). Patel's
`K211Physical` uses two binary stacks `(left, right)` with the scanned cell `right % 2`, and halts by
reaching the label 211, which has two `none` rows in `Exec.k211Std`. With
`tapeOf l r := ⟨r % 2, ListBlank.mk (bits l), ListBlank.mk (bits (r / 2))⟩`
(`lean/scratch-K211/BridgeProbe.lean`: `step_right`, `step_left`, `tapeOf_blank`), one K211 step is one
`StdTM.step` of `StdTM.ofList 212 2 k211Std …` on `⟨state, tapeOf left right⟩`, and the head is always
`< 2`. So the bridge is `StateTransition.tr_eval_dom` with `f c := if c.state ≥ 211 then none else
some (step c)` and the relation `s = ⟨c.state, tapeOf c.left c.right⟩ ∧ c.state ≤ 211`, plus
`halts_iff_reaches`.
-/

namespace WordProblem

open Exec

/-- A standard Turing machine on states and symbols `ℕ` (blank `0`, start state `0`): in state `q`
reading `s`, `δ q s = some (w, D, q')` writes `w`, moves `D` and goes to `q'`; `none` halts. -/
structure StdTM where
  nQ : ℕ
  nS : ℕ
  δ : ℕ → ℕ → Option (ℕ × Turing.Dir × ℕ)
  nQ_pos : 0 < nQ
  nS_pos : 0 < nS
  δ_bound : ∀ q s w D q', δ q s = some (w, D, q') → w < nS ∧ q' < nQ

namespace StdTM

variable (T : StdTM)

/-- One step: write, then move, then change state. -/
def step (c : Turing.TM0.Cfg ℕ ℕ) : Option (Turing.TM0.Cfg ℕ ℕ) :=
  (T.δ c.q c.Tape.head).map fun e => ⟨e.2.2, (c.Tape.write e.1).move e.2.1⟩

/-- The machine halts when started on the tape `l` in state `0`. -/
def Halts (l : List ℕ) : Prop :=
  (StateTransition.eval T.step (Turing.TM0.init l)).Dom

theorem step_eq_none_iff (c : Turing.TM0.Cfg ℕ ℕ) : T.step c = none ↔ T.δ c.q c.Tape.head = none := by
  simp [step]

theorem step_eq_some {c : Turing.TM0.Cfg ℕ ℕ} {w q' : ℕ} {D : Turing.Dir}
    (h : T.δ c.q c.Tape.head = some (w, D, q')) :
    T.step c = some ⟨q', (c.Tape.write w).move D⟩ := by
  simp [step, h]

/-- States stay below `nQ`. -/
theorem step_q_lt {c c' : Turing.TM0.Cfg ℕ ℕ} (h : T.step c = some c') : c'.q < T.nQ := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨⟨w, D, q'⟩, he, rfl⟩ := h
  exact (T.δ_bound _ _ w D q' he).2

/-- Halting = reaching a configuration without a transition. -/
theorem halts_iff_reaches (l : List ℕ) :
    T.Halts l ↔ ∃ c, StateTransition.Reaches T.step (Turing.TM0.init l) c ∧ T.step c = none := by
  rw [Halts, Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, StateTransition.mem_eval.1 hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, StateTransition.mem_eval.2 hc⟩

end StdTM

/-! ### Machines from lists of entries -/

/-- One entry respects the bounds: written symbol `< nS`, next state `< Q`. -/
def stdEntryOK (Q nS : ℕ) : StdEntry → Bool
  | none => true
  | some (w, _, q') => decide (w < nS) && decide (q' < Q)

/-- Every entry of the list respects the bounds. -/
def stdOK (Q nS : ℕ) (std : List StdEntry) : Bool := std.all (stdEntryOK Q nS)

/-- The table of a list: entry `std[nS * q + s]` for `q < Q`, `s < nS`, and `none` elsewhere. -/
def stdδ (Q nS : ℕ) (std : List StdEntry) : ℕ → ℕ → Option (ℕ × Turing.Dir × ℕ) :=
  fun q s => if q < Q ∧ s < nS then std.getD (nS * q + s) none else none

theorem mem_of_getD_eq_some {std : List StdEntry} {i : ℕ} {e : ℕ × Turing.Dir × ℕ}
    (h : std.getD i none = some e) : some e ∈ std := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : std[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx, Option.getD_some] at h
    subst h
    exact List.mem_of_getElem? hx

theorem stdδ_bound {Q nS : ℕ} {std : List StdEntry} (h : stdOK Q nS std = true) (q s w : ℕ)
    (D : Turing.Dir) (q' : ℕ) (he : stdδ Q nS std q s = some (w, D, q')) : w < nS ∧ q' < Q := by
  simp only [stdδ] at he
  split_ifs at he
  have := List.all_eq_true.1 h _ (mem_of_getD_eq_some he)
  simpa [stdEntryOK] using this

/-- **A standard machine from a list of entries** (bounds by `decide`). -/
def StdTM.ofList (Q nS : ℕ) (std : List StdEntry) (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) : StdTM where
  nQ := Q
  nS := nS
  δ := stdδ Q nS std
  nQ_pos := hQ
  nS_pos := hS
  δ_bound := stdδ_bound h

end WordProblem

/-
Axiom check (`lean/scratch-SC/Axioms.lean`, 2026-11-30): `StdTM.halts_iff_reaches` depends on
[propext, Classical.choice, Quot.sound]; `StdTM.ofList`, `stdδ_bound` on [propext, Quot.sound].
-/
