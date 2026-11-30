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

example : parseTM "#! start 0\n0 0 1 R 1\n0 1 1 R 0\n1 0 0 R 2\n1 1 0 R 0\n2 0 1 R 3\n2 1 1 L 4\n3 0 1 L 5\n3 1 1 L 6\n4 0 0 L 5\n4 1 1 L 4\n5 0 0 L 7\n5 1 1 L 4\n6 0 0 L 8\n6 1 0 L 9\n7 0 1 R 10\n7 1 0 L 7\n8 0 0 L 7\n8 1 0 L 8\n9 0 1 L 6\n9 1 1 L 9\n10 0 0 R 10\n10 1 0 R 11\n11 0 0 L 12\n11 1 0 R 11\n12 0 1 L 13\n12 1 0 L 13\n13 0 0 L 13\n13 1 1 L 14\n14 0 0 L 15\n14 1 1 L 14\n15 0 0 R 16\n15 1 1 R 17\n16 0 1 R 16\n16 1 1 L 18\n17 0 0 L 14\n17 1 0 L 19\n18 0 0 R 20\n18 1 1 L 15\n19 0 0 R 21\n19 1 0 L 20\n" = some [some (1, .right, 1), some (1, .right, 0), some (0, .right, 2), some (0, .right, 0), some (1, .right, 3), some (1, .left, 4), some (1, .left, 5), some (1, .left, 6), some (0, .left, 5), some (1, .left, 4), some (0, .left, 7), some (1, .left, 4), some (0, .left, 8), some (0, .left, 9), some (1, .right, 10), some (0, .left, 7), some (0, .left, 7), some (0, .left, 8), some (1, .left, 6), some (1, .left, 9), some (0, .right, 10), some (0, .right, 11), some (0, .left, 12), some (0, .right, 11), some (1, .left, 13), some (0, .left, 13), some (0, .left, 13), some (1, .left, 14), some (0, .left, 15), some (1, .left, 14), some (0, .right, 16), some (1, .right, 17), some (1, .right, 16), some (1, .left, 18), some (0, .left, 14), some (0, .left, 19), some (0, .right, 20), some (1, .left, 15), some (0, .right, 21), some (0, .left, 20), none, none] := by
  decide +kernel

end Exec
