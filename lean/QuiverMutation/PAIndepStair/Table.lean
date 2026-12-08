import QuiverMutation.WordProblem.StdTM

/-!
# The Stair26 table

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md`; agent MIRA2S.

**Source.** The 26-state binary machine *Stair26* of Mira-Cult/math,
`src/turing-machines/pa-independent-beepers/machines/M26/machine.tm` (written proof `PROOF.md` there; the
architecture follows A. Kapila's 51-state beeper, hexagonmath.org 2611.00281v1). Only the table (data) is
transcribed here; every proof in `QuiverMutation/PAIndepStair/` is our own.

The table file has the header `entry=0` and one line `q a b` per state, where `a` (read `0`) and `b` (read `1`)
are entries `wDq'`: write `w`, move `D ∈ {L, R}`, go to state `q'`. There is no halting entry. The *mark* (the
"beep") is the transition of state `11` on reading `0` (`events.tsv`: `11 0 beep`).

* `stairText`: the literal file content; `parseTM`: our own parser for that format;
* `stairStd`: the transcription; `stairStd_parse : parseTM stairText = some stairStd` (by `decide`);
* `stairTM : StdTM` (`StdTM.ofList 26 2`).
-/

namespace PAIndepStair

open WordProblem Exec

/-! ### A parser for the `machine.tm` format -/

/-- The value of a nonempty string of decimal digits. -/
def natOfDigits : List Char → Option ℕ
  | [] => none
  | c :: cs => cs.foldl (fun acc d => acc.bind fun n =>
      if d.isDigit then some (10 * n + (d.toNat - 48)) else none)
      (if c.isDigit then some (c.toNat - 48) else none)

/-- One entry `wDq'`. -/
def tokEntry : List Char → Option StdEntry
  | b :: d :: ds =>
      match (if b = '0' then some 0 else if b = '1' then some 1 else none),
        (if d = 'L' then some Turing.Dir.left else if d = 'R' then some Turing.Dir.right else none),
        natOfDigits ds with
      | some w, some D, some q => some (some (w, D, q))
      | _, _, _ => none
  | _ => none

/-- One table line `q a b`, where `q` must be the expected state number. -/
def tokLine (q : ℕ) (l : List Char) : Option (List StdEntry) :=
  match l.splitOn ' ' with
  | [s, a, b] =>
      if natOfDigits s = some q then
        match tokEntry a, tokEntry b with
        | some ea, some eb => some [ea, eb]
        | _, _ => none
      else none
  | _ => none

/-- The table lines, numbered from `q` on (a final empty line is allowed). -/
def parseLines : ℕ → List (List Char) → Option (List StdEntry)
  | _, [] => some []
  | _, [[]] => some []
  | q, l :: ls =>
      match tokLine q l, parseLines (q + 1) ls with
      | some e, some r => some (e ++ r)
      | _, _ => none

/-- Parse a `machine.tm` file with start state `0`. -/
def parseTM (s : String) : Option (List StdEntry) :=
  match s.toList.splitOn '\n' with
  | hdr :: rest => if hdr = "entry=0".toList then parseLines 0 rest else none
  | [] => none

/-! ### The table -/

/-- The literal content of Mira-Cult/math `.../machines/M26/machine.tm` (SHA-256
`4a83bbd1deb4e2a7d264c001c9a55857c7e83ffbb8674df8aa6ce3ae0ad4d291`). -/
def stairText : String :=
  "entry=0\n0 1L7 0L6\n1 1L19 1L15\n2 0R22 0L8\n3 0R4 1R4\n4 1L5 1R3\n5 0L0 1L2\n6 0L7 0L23\n" ++
  "7 0L24 1L6\n8 0L9 1L21\n9 1L24 1L8\n10 1R11 1R22\n11 1L2 0R12\n12 0R11 1L16\n13 0R13 0R14\n" ++
  "14 0L14 1L1\n15 0L16 1R20\n16 1R17 1L15\n17 0R18 1R13\n18 0R17 1R17\n19 0L1 1L2\n20 0R15 1R20\n" ++
  "21 1R3 1L8\n22 0R11 0R10\n23 1R3 1R0\n24 0R25 0R23\n25 0R3 0R3\n"

/-- **Stair26** (Mira-Cult/math), transcribed state by state (entry `2q + s` is state `q` reading `s`).
The historical state names of `PROOF.md` are given in brackets. -/
def stairStd : List StdEntry :=
  [some (1, .left, 7),   some (0, .left, 6),    -- 0  [38]
   some (1, .left, 19),  some (1, .left, 15),   -- 1  [1]
   some (0, .right, 22), some (0, .left, 8),    -- 2  [10]
   some (0, .right, 4),  some (1, .right, 4),   -- 3  [12]
   some (1, .left, 5),   some (1, .right, 3),   -- 4  [13]
   some (0, .left, 0),   some (1, .left, 2),    -- 5  [14]
   some (0, .left, 7),   some (0, .left, 23),   -- 6  [15]
   some (0, .left, 24),  some (1, .left, 6),    -- 7  [16]
   some (0, .left, 9),   some (1, .left, 21),   -- 8  [17]
   some (1, .left, 24),  some (1, .left, 8),    -- 9  [18]
   some (1, .right, 11), some (1, .right, 22),  -- 10 [22]
   some (1, .left, 2),   some (0, .right, 12),  -- 11 [26]  (read 0 = the mark)
   some (0, .right, 11), some (1, .left, 16),   -- 12 [27]
   some (0, .right, 13), some (0, .right, 14),  -- 13 [28]
   some (0, .left, 14),  some (1, .left, 1),    -- 14 [30]
   some (0, .left, 16),  some (1, .right, 20),  -- 15 [33]
   some (1, .right, 17), some (1, .left, 15),   -- 16 [35]
   some (0, .right, 18), some (1, .right, 13),  -- 17 [36]
   some (0, .right, 17), some (1, .right, 17),  -- 18 [37]
   some (0, .left, 1),   some (1, .left, 2),    -- 19 [0]
   some (0, .right, 15), some (1, .right, 20),  -- 20 [39]
   some (1, .right, 3),  some (1, .left, 8),    -- 21 [46]
   some (0, .right, 11), some (0, .right, 10),  -- 22 [48]
   some (1, .right, 3),  some (1, .right, 0),   -- 23 [49]
   some (0, .right, 25), some (0, .right, 23),  -- 24 [78]
   some (0, .right, 3),  some (0, .right, 3)]   -- 25 [79]

/-- The transcription agrees with the literal table text. -/
theorem stairStd_parse : parseTM stairText = some stairStd := by
  decide +kernel

/-- **Stair26 as a standard machine** (26 states, 2 symbols, start state `0`, blank `0`). -/
def stairTM : StdTM := StdTM.ofList 26 2 stairStd (by decide) (by decide) (by decide)

end PAIndepStair
