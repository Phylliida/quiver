import QuiverMutation.Exec.PerProgram

namespace Exec
open WordProblem Tang

abbrev StdEntry := Option (ℕ × Turing.Dir × ℕ)

def parseEntry (w d y : Char) : Option (ℕ × Turing.Dir × ℕ) :=
  if w.isDigit ∧ 'A' ≤ y ∧ y ≤ 'Z' then
    if d = 'L' then some (w.toNat - '0'.toNat, .left, y.toNat - 'A'.toNat)
    else if d = 'R' then some (w.toNat - '0'.toNat, .right, y.toNat - 'A'.toNat) else none
  else none

def parseStdChars : List Char → Option (List StdEntry)
  | [] => some []
  | '_' :: cs => parseStdChars cs
  | '-' :: '-' :: '-' :: cs => (parseStdChars cs).map (none :: ·)
  | w :: d :: y :: cs => do
      let e ← parseEntry w d y
      let rest ← parseStdChars cs
      pure (some e :: rest)
  | _ => none

def antihydraStd : List StdEntry :=
  [ some (1, .right, 1), some (1, .right, 0),
    some (0, .left, 2),  some (1, .left, 4),
    some (1, .left, 3),  some (1, .left, 2),
    some (1, .left, 0),  some (0, .left, 1),
    some (1, .left, 5),  some (1, .right, 4),
    none,                some (0, .right, 0) ]

set_option maxRecDepth 10000 in
theorem t1 : parseStdChars "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA".toList = some antihydraStd := by
  decide

#guard parseStdChars "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA".toList = some antihydraStd
end Exec
