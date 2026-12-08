import QuiverMutation.WordProblem.StdTM

/-!
# The 16-state Collatz-cycle machine and an integer-indexed tape model

**Source.** The machine is the 16-state binary "Collatz cycle detector" of the repository
`github.com/Mira-Cult/math` (`src/turing-machines/collatz/cycle16/collatz-cycle16.tm`), whose maximum-search
strategy and unary-hole encoding are adapted from Charlie Reams's 23-state weak-Collatz construction
(`github.com/calr3/tinycryptids`, `weakcollatz`). Only the machine table (data) is transcribed here; all proofs in
`QuiverMutation/CollatzCycle/` are our own.

The table, in bbchallenge format with states `A … P` (= `0 … 15`) and halting state `Z`:

`1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_0LA1RI_0RO1RN_0RZ1LB_0LC1RP`.

The only transition into `Z` is `O` reading `0` (`0RZ`); as in bbchallenge (and `Exec.antihydraStd`) it is written
as the halting entry `---`, so the standard machine `cycle16TM` has 16 states and halts exactly where the original
enters `Z`: **`cycle16Z_halts_iff`** proves this against the literal table `cycle16ZTM` (parsed from the string
with `0RZ` by `cycle16ZStd_parse`; `Z` = label 25 of `A … Z`, without transitions).

* `cycle16Std`, `cycle16Std_parse`, `cycle16TM : StdTM` (`StdTM.ofList 16 2`);
* `cycle16ZStd`, `cycle16ZTM` (`StdTM.ofList 26 2`, the literal table), `cycle16Z_halts_iff`;
* a generic integer-indexed tape model `ACfg` (state, head position `h : ℤ`, tape `t : ℤ → ℕ`) with step `astep T`,
  and **`halts_iff_aeval : T.Halts [] ↔ (eval (astep T) ⟨0, 0, fun _ => 0⟩).Dom`** for every standard machine.
-/

namespace CollatzCycle

open WordProblem Exec

/-- **The 16-state Collatz-cycle machine** (Mira-Cult/math, adapted from C. Reams), transcribed field by field
(`A … P` = `0 … 15`; the halting transition `O0 = 0RZ` is the halting entry `none`):

| state | reads 0 | reads 1 |
|---|---|---|
| A = 0 | `1RP` | `1LA` |
| B = 1 | `0LC` | `0LC` |
| C = 2 | `0RD` | `1LC` |
| D = 3 | `1RP` | `1RE` |
| E = 4 | `1LB` | `0RF` |
| F = 5 | `1LG` | `1RF` |
| G = 6 | `0RI` | `0LH` |
| H = 7 | `1RE` | `1LH` |
| I = 8 | `0LA` | `0LJ` |
| J = 9 | `1LK` | `1LJ` |
| K = 10 | `0RN` | `0RL` |
| L = 11 | `1RM` | `1RL` |
| M = 12 | `0LA` | `1RI` |
| N = 13 | `0RO` | `1RN` |
| O = 14 | `0RZ` (halt) | `1LB` |
| P = 15 | `0LC` | `1RP` |

`cycle16Std_parse` checks the list against the bbchallenge string (with `---` for `0RZ`) by `decide`. -/
def cycle16Std : List StdEntry :=
  [some (1, .right, 15), some (1, .left, 0),    -- A: 1RP 1LA
   some (0, .left, 2),   some (0, .left, 2),    -- B: 0LC 0LC
   some (0, .right, 3),  some (1, .left, 2),    -- C: 0RD 1LC
   some (1, .right, 15), some (1, .right, 4),   -- D: 1RP 1RE
   some (1, .left, 1),   some (0, .right, 5),   -- E: 1LB 0RF
   some (1, .left, 6),   some (1, .right, 5),   -- F: 1LG 1RF
   some (0, .right, 8),  some (0, .left, 7),    -- G: 0RI 0LH
   some (1, .right, 4),  some (1, .left, 7),    -- H: 1RE 1LH
   some (0, .left, 0),   some (0, .left, 9),    -- I: 0LA 0LJ
   some (1, .left, 10),  some (1, .left, 9),    -- J: 1LK 1LJ
   some (0, .right, 13), some (0, .right, 11),  -- K: 0RN 0RL
   some (1, .right, 12), some (1, .right, 11),  -- L: 1RM 1RL
   some (0, .left, 0),   some (1, .right, 8),   -- M: 0LA 1RI
   some (0, .right, 14), some (1, .right, 13),  -- N: 0RO 1RN
   none,                 some (1, .left, 1),    -- O: 0RZ (halt) 1LB
   some (0, .left, 2),   some (1, .right, 15)]  -- P: 0LC 1RP

theorem cycle16Std_parse :
    parseStd ("1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_" ++
      "0LA1RI_0RO1RN_---1LB_0LC1RP").toList = some cycle16Std := by
  decide

/-- **The 16-state Collatz-cycle machine as a standard machine** (16 states, 2 symbols). -/
def cycle16TM : StdTM := StdTM.ofList 16 2 cycle16Std (by decide) (by decide) (by decide)

/-! ### The literal table with the halting state `Z` -/

/-- The literal table: `O` reading `0` writes `0`, moves right and enters `Z` (label `25`, no transitions). -/
def cycle16ZStd : List StdEntry := cycle16Std.set 28 (some (0, .right, 25))

theorem cycle16ZStd_parse :
    parseStd ("1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_" ++
      "0LA1RI_0RO1RN_0RZ1LB_0LC1RP").toList = some cycle16ZStd := by
  decide

/-- The literal machine, with the 26 state labels `A … Z` (only `A … P` and `Z` are used). -/
def cycle16ZTM : StdTM := StdTM.ofList 26 2 cycle16ZStd (by decide) (by decide) (by decide)

theorem cycle16ZStd_length : cycle16ZStd.length = 32 := rfl

theorem δZ_eq (q s : ℕ) (h : ¬(q = 14 ∧ s = 0)) : cycle16ZTM.δ q s = cycle16TM.δ q s := by
  show stdδ 26 2 cycle16ZStd q s = stdδ 16 2 cycle16Std q s
  unfold stdδ
  by_cases hs : s < 2
  · by_cases hq : q < 16
    · interval_cases q <;> interval_cases s <;> first | rfl | (exfalso; omega)
    · rw [if_neg (show ¬(q < 16 ∧ s < 2) by omega)]
      split_ifs
      · exact List.getD_eq_default _ _ (by rw [cycle16ZStd_length]; omega)
      · rfl
  · rw [if_neg (by omega), if_neg (by omega)]

theorem δZ_Z (s : ℕ) : cycle16ZTM.δ 25 s = none := by
  show stdδ 26 2 cycle16ZStd 25 s = none
  unfold stdδ
  split_ifs
  · exact List.getD_eq_default _ _ (by rw [cycle16ZStd_length]; omega)
  · rfl

/-- The 16-state machine and the literal machine agree, except that the literal machine takes one more step into
`Z`. -/
def ZTr (a b : Turing.TM0.Cfg ℕ ℕ) : Prop :=
  (a = b ∧ ¬(a.q = 14 ∧ a.Tape.head = 0)) ∨ (a.q = 14 ∧ a.Tape.head = 0 ∧ b.q = 25)

theorem z_respects : StateTransition.Respects cycle16TM.step cycle16ZTM.step ZTr := by
  intro a b h
  rcases h with ⟨rfl, hne⟩ | ⟨hq, hh, hz⟩
  · have hδ := δZ_eq a.q a.Tape.head hne
    rcases hs : cycle16TM.step a with _ | b₁
    · rw [StdTM.step_eq_none_iff] at hs
      show cycle16ZTM.step a = none
      rw [StdTM.step_eq_none_iff, hδ, hs]
    · have hsZ : cycle16ZTM.step a = some b₁ := by
        rw [← hs]; simp only [StdTM.step, hδ]
      by_cases hb : b₁.q = 14 ∧ b₁.Tape.head = 0
      · refine ⟨⟨25, (b₁.Tape.write 0).move .right⟩, Or.inr ⟨hb.1, hb.2, rfl⟩,
          Relation.TransGen.head hsZ (Relation.TransGen.single ?_)⟩
        show _ ∈ cycle16ZTM.step b₁
        rw [StdTM.step_eq_some (T := cycle16ZTM) (c := b₁) (w := 0) (D := .right) (q' := 25)
          (by rw [hb.1, hb.2]; rfl)]
        rfl
      · exact ⟨b₁, Or.inl ⟨rfl, hb⟩, Relation.TransGen.single hsZ⟩
  · have h16 : cycle16TM.step a = none := by
      rw [StdTM.step_eq_none_iff, hq, hh]; rfl
    rw [h16]
    show cycle16ZTM.step b = none
    rw [StdTM.step_eq_none_iff, hz]
    exact δZ_Z _

/-- **The literal table (with the halting state `Z`) halts on the blank tape iff `cycle16TM` does.** -/
theorem cycle16Z_halts_iff : cycle16ZTM.Halts [] ↔ cycle16TM.Halts [] :=
  StateTransition.tr_eval_dom z_respects (Or.inl ⟨rfl, fun h => absurd h.1 (by decide)⟩)

/-! ### An integer-indexed tape model -/

/-- A configuration with absolute head position: state `q`, head `h`, tape `t`. -/
structure ACfg where
  q : ℕ
  h : ℤ
  t : ℤ → ℕ

/-- The head displacement of a direction. -/
def dz : Turing.Dir → ℤ
  | .left => -1
  | .right => 1

@[simp] theorem dz_left : dz .left = -1 := rfl
@[simp] theorem dz_right : dz .right = 1 := rfl

/-- One step of a standard machine on absolute configurations. -/
def astep (T : StdTM) (c : ACfg) : Option ACfg :=
  (T.δ c.q (c.t c.h)).map fun e => ⟨e.2.2, c.h + dz e.2.1, Function.update c.t c.h e.1⟩

/-- The correspondence: same state, and the Mathlib tape seen from the head is the absolute tape. -/
def Corr (a : ACfg) (c : Turing.TM0.Cfg ℕ ℕ) : Prop :=
  c.q = a.q ∧ ∀ i : ℤ, c.Tape.nth i = a.t (a.h + i)

theorem corr_respects (T : StdTM) : StateTransition.Respects (astep T) T.step Corr := by
  intro a c ⟨hq, ht⟩
  have hhead : c.Tape.head = a.t a.h := by
    have := ht 0
    simpa using this
  cases hδ : T.δ a.q (a.t a.h) with
  | none =>
    simp only [astep, hδ, Option.map_none]
    rw [StdTM.step_eq_none_iff, hq, hhead, hδ]
  | some e =>
    obtain ⟨w, D, q'⟩ := e
    simp only [astep, hδ, Option.map_some]
    refine ⟨⟨q', (c.Tape.write w).move D⟩, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases D with
      | left =>
        simp only [Turing.Tape.move_left_nth, Turing.Tape.write_nth, ht, dz_left, Function.update_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (by omega) h2
        · exact absurd (by omega) h1
        · congr 1; omega
      | right =>
        simp only [Turing.Tape.move_right_nth, Turing.Tape.write_nth, ht, dz_right, Function.update_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (by omega) h2
        · exact absurd (by omega) h1
        · congr 1; omega
    · refine Relation.TransGen.single ?_
      show _ ∈ T.step c
      rw [StdTM.step_eq_some (T := T) (c := c) (by rw [hq, hhead, hδ])]
      rfl

theorem blank_nth (i : ℤ) : (Turing.Tape.mk₁ ([] : List ℕ)).nth i = 0 := by
  rcases i with (_ | n) | n
  · rfl
  · simp [Turing.Tape.mk₁, Turing.Tape.mk₂]
    try rfl
  · show (Turing.Tape.mk₁ ([] : List ℕ)).left.nth n = 0
    simp [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk']
    try rfl

/-- **Halting of a standard machine on the blank tape, in the absolute model.** -/
theorem halts_iff_aeval (T : StdTM) :
    T.Halts [] ↔ (StateTransition.eval (astep T) ⟨0, 0, fun _ => 0⟩).Dom :=
  StateTransition.tr_eval_dom (corr_respects T) ⟨rfl, fun i => blank_nth i⟩

end CollatzCycle
