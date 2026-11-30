import QuiverMutation.Exec.PerProgram

namespace Exec

open WordProblem Tang QuiverMutation

/-- Splits a character list at spaces and newlines (dropping empty tokens). -/
def tmTokens (cs : List Char) : List (List Char) :=
  ((cs.splitOn ' ').flatMap (·.splitOn '\n')).filter (· ≠ [])

/-- A decimal numeral. -/
def tmNat? (t : List Char) : Option ℕ :=
  if t ≠ [] ∧ t.all Char.isDigit then some (t.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- A direction letter. -/
def tmDir? : List Char → Option Turing.Dir
  | ['L'] => some .left
  | ['R'] => some .right
  | _ => none

/-- Rows `q r w D q'`. -/
def tmRows : List (List Char) → Option (List (ℕ × ℕ × ℕ × Turing.Dir × ℕ))
  | q :: r :: w :: d :: y :: rest => do
      let q ← tmNat? q
      let r ← tmNat? r
      let w ← tmNat? w
      let d ← tmDir? d
      let y ← tmNat? y
      let rest ← tmRows rest
      pure ((q, r, w, d, y) :: rest)
  | [] => some []
  | _ => none

/-- Reads a table file (`#! start 0` then rows `q r w D q'` sorted by `(q, r)`, two symbols) into
the standard-machine list of `PerProgram`, with one extra state (the halt label) without rows. -/
def parseTM (s : String) : Option (List StdEntry) :=
  match tmTokens s.toList with
  | ['#', '!'] :: ['s', 't', 'a', 'r', 't'] :: ['0'] :: rest => do
      let rows ← tmRows rest
      if (rows.zipIdx.all fun x => x.1.1 = x.2 / 2 ∧ x.1.2.1 = x.2 % 2) then
        some (rows.map (fun x => some (x.2.2.1, x.2.2.2.1, x.2.2.2.2)) ++ [none, none])
      else none
  | _ => none


example : parseTM "#! start 0\n0 0 1 R 1\n0 1 1 R 0\n" = some [some (1, .right, 1), some (1, .right, 0), none, none] := by
  decide

example : parseTM "#! start 0\n0 0 1 R 1\n0 1 1 R 0\n" = some [some (1, .right, 1), some (1, .right, 0), none, none] := by
  decide +kernel

end Exec
