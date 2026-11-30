import QuiverMutation.Exec.PerProgram

namespace Exec

open WordProblem Tang QuiverMutation

/-- Splits a character list at spaces (dropping empty tokens). -/
def tmTokens (cs : List Char) : List (List Char) :=
  (cs.splitOn ' ').filter (· ≠ [])

/-- A decimal numeral. -/
def tmNat? (t : List Char) : Option ℕ :=
  if t ≠ [] ∧ t.all Char.isDigit then some (t.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- A direction letter. -/
def tmDir? : List Char → Option Turing.Dir
  | ['L'] => some .left
  | ['R'] => some .right
  | _ => none

/-- One row `q r w D q'`. -/
def tmRow? (s : String) : Option (ℕ × ℕ × ℕ × Turing.Dir × ℕ) :=
  match tmTokens s.toList with
  | [q, r, w, d, y] => do
      let q ← tmNat? q
      let r ← tmNat? r
      let w ← tmNat? w
      let d ← tmDir? d
      let y ← tmNat? y
      pure (q, r, w, d, y)
  | _ => none

/-- All rows, checking that row `i` is the transition of state `i / 2` on symbol `i % 2`. -/
def tmRows : ℕ → List String → Option (List StdEntry)
  | _, [] => some []
  | i, l :: ls => do
      let (q, r, w, d, y) ← tmRow? l
      if q = i / 2 ∧ r = i % 2 then
        let rest ← tmRows (i + 1) ls
        pure (some (w, d, y) :: rest)
      else none

/-- Reads the lines of a table file (`#! start 0`, then the rows `q r w D q'` sorted by `(q, r)`,
two symbols) into the standard-machine list of `PerProgram`, with one extra state (the halt label)
without rows. -/
def parseTM : List String → Option (List StdEntry)
  | "#! start 0" :: rows => (tmRows 0 rows).map (· ++ [none, none])
  | _ => none

example : parseTM ["#! start 0", "0 0 1 R 1", "0 1 1 R 0", "1 0 0 R 2", "1 1 0 R 0", "2 0 1 R 3", "2 1 1 L 4", "3 0 1 L 5", "3 1 1 L 6", "4 0 0 L 5", "4 1 1 L 4", "5 0 0 L 7", "5 1 1 L 4", "6 0 0 L 8", "6 1 0 L 9", "7 0 1 R 10", "7 1 0 L 7", "8 0 0 L 7", "8 1 0 L 8", "9 0 1 L 6", "9 1 1 L 9", "10 0 0 R 10", "10 1 0 R 11", "11 0 0 L 12", "11 1 0 R 11", "12 0 1 L 13", "12 1 0 L 13", "13 0 0 L 13", "13 1 1 L 14", "14 0 0 L 15", "14 1 1 L 14", "15 0 0 R 16", "15 1 1 R 17", "16 0 1 R 16", "16 1 1 L 18", "17 0 0 L 14", "17 1 0 L 19", "18 0 0 R 20", "18 1 1 L 15", "19 0 0 R 21", "19 1 0 L 20", "20 0 0 L 14", "20 1 0 L 17", "21 0 0 R 21", "21 1 1 R 22", "22 0 0 R 23", "22 1 1 R 24", "23 0 0 R 25", "23 1 1 R 26", "24 0 0 R 27", "24 1 1 R 28", "25 0 0 R 29", "25 1 0 L 5", "26 0 0 R 30", "26 1 1 R 31", "27 0 0 R 32", "27 1 1 R 33", "28 0 0 R 34", "28 1 1 R 35", "29 0 0 L 36", "29 1 0 R 37", "30 0 0 R 38", "30 1 1 R 39", "31 0 0 R 38", "31 1 1 R 40", "32 0 0 R 41", "32 1 1 R 42", "33 0 0 R 43", "33 1 1 R 44", "34 0 0 R 45", "34 1 1 R 46", "35 0 0 R 40", "35 1 1 R 47", "36 0 0 L 28", "36 1 1 R 48", "37 0 0 R 49", "37 1 1 R 37", "38 0 0 L 36", "38 1 0 R 50", "39 0 0 R 29", "39 1 1 L 51", "40 0 0 L 52", "40 1 1 L 53", "41 0 0 R 29", "41 1 1 R 54", "42 0 0 R 55", "42 1 1 R 39", "43 0 0 R 56", "43 1 0 R 57", "44 0 0 R 58", "44 1 0 L 12", "45 0 0 R 56", "45 1 0 R 59", "46 0 0 R 60", "46 1 1 R 61", "47 0 0 R 62", "47 1 1 R 63", "48 0 0 R 64", "48 1 1 R 65", "49 0 0 R 12", "49 1 1 R 49", "50 0 0 R 66", "50 1 1 R 50", "51 0 0 R 67", "51 1 1 L 68", "52 0 0 R 69", "52 1 1 R 70", "53 0 0 R 43", "53 1 1 R 71", "54 0 0 R 69", "54 1 1 R 72", "55 0 0 L 73", "55 1 1 L 54", "56 0 0 L 74", "56 1 0 R 0", "57 0 0 R 75", "57 1 1 R 57", "58 0 0 R 76", "58 1 0 R 59", "59 0 0 R 77", "59 1 1 R 59"] = some [some (1, .right, 1), some (1, .right, 0), some (0, .right, 2), some (0, .right, 0), some (1, .right, 3), some (1, .left, 4), some (1, .left, 5), some (1, .left, 6), some (0, .left, 5), some (1, .left, 4), some (0, .left, 7), some (1, .left, 4), some (0, .left, 8), some (0, .left, 9), some (1, .right, 10), some (0, .left, 7), some (0, .left, 7), some (0, .left, 8), some (1, .left, 6), some (1, .left, 9), some (0, .right, 10), some (0, .right, 11), some (0, .left, 12), some (0, .right, 11), some (1, .left, 13), some (0, .left, 13), some (0, .left, 13), some (1, .left, 14), some (0, .left, 15), some (1, .left, 14), some (0, .right, 16), some (1, .right, 17), some (1, .right, 16), some (1, .left, 18), some (0, .left, 14), some (0, .left, 19), some (0, .right, 20), some (1, .left, 15), some (0, .right, 21), some (0, .left, 20), some (0, .left, 14), some (0, .left, 17), some (0, .right, 21), some (1, .right, 22), some (0, .right, 23), some (1, .right, 24), some (0, .right, 25), some (1, .right, 26), some (0, .right, 27), some (1, .right, 28), some (0, .right, 29), some (0, .left, 5), some (0, .right, 30), some (1, .right, 31), some (0, .right, 32), some (1, .right, 33), some (0, .right, 34), some (1, .right, 35), some (0, .left, 36), some (0, .right, 37), some (0, .right, 38), some (1, .right, 39), some (0, .right, 38), some (1, .right, 40), some (0, .right, 41), some (1, .right, 42), some (0, .right, 43), some (1, .right, 44), some (0, .right, 45), some (1, .right, 46), some (0, .right, 40), some (1, .right, 47), some (0, .left, 28), some (1, .right, 48), some (0, .right, 49), some (1, .right, 37), some (0, .left, 36), some (0, .right, 50), some (0, .right, 29), some (1, .left, 51), some (0, .left, 52), some (1, .left, 53), some (0, .right, 29), some (1, .right, 54), some (0, .right, 55), some (1, .right, 39), some (0, .right, 56), some (0, .right, 57), some (0, .right, 58), some (0, .left, 12), some (0, .right, 56), some (0, .right, 59), some (0, .right, 60), some (1, .right, 61), some (0, .right, 62), some (1, .right, 63), some (0, .right, 64), some (1, .right, 65), some (0, .right, 12), some (1, .right, 49), some (0, .right, 66), some (1, .right, 50), some (0, .right, 67), some (1, .left, 68), some (0, .right, 69), some (1, .right, 70), some (0, .right, 43), some (1, .right, 71), some (0, .right, 69), some (1, .right, 72), some (0, .left, 73), some (1, .left, 54), some (0, .left, 74), some (0, .right, 0), some (0, .right, 75), some (1, .right, 57), some (0, .right, 76), some (0, .right, 59), some (0, .right, 77), some (1, .right, 59), none, none] := by
  decide +kernel

end Exec
