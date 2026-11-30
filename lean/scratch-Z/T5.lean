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

example : parseTM "#! start 0\n0 0 1 R 1\n0 1 1 R 0\n1 0 0 R 2\n1 1 0 R 0\n2 0 1 R 3\n2 1 1 L 4\n3 0 1 L 5\n3 1 1 L 6\n4 0 0 L 5\n4 1 1 L 4\n5 0 0 L 7\n5 1 1 L 4\n6 0 0 L 8\n6 1 0 L 9\n7 0 1 R 10\n7 1 0 L 7\n8 0 0 L 7\n8 1 0 L 8\n9 0 1 L 6\n9 1 1 L 9\n10 0 0 R 10\n10 1 0 R 11\n11 0 0 L 12\n11 1 0 R 11\n12 0 1 L 13\n12 1 0 L 13\n13 0 0 L 13\n13 1 1 L 14\n14 0 0 L 15\n14 1 1 L 14\n15 0 0 R 16\n15 1 1 R 17\n16 0 1 R 16\n16 1 1 L 18\n17 0 0 L 14\n17 1 0 L 19\n18 0 0 R 20\n18 1 1 L 15\n19 0 0 R 21\n19 1 0 L 20\n20 0 0 L 14\n20 1 0 L 17\n21 0 0 R 21\n21 1 1 R 22\n22 0 0 R 23\n22 1 1 R 24\n23 0 0 R 25\n23 1 1 R 26\n24 0 0 R 27\n24 1 1 R 28\n25 0 0 R 29\n25 1 0 L 5\n26 0 0 R 30\n26 1 1 R 31\n27 0 0 R 32\n27 1 1 R 33\n28 0 0 R 34\n28 1 1 R 35\n29 0 0 L 36\n29 1 0 R 37\n30 0 0 R 38\n30 1 1 R 39\n31 0 0 R 38\n31 1 1 R 40\n32 0 0 R 41\n32 1 1 R 42\n33 0 0 R 43\n33 1 1 R 44\n34 0 0 R 45\n34 1 1 R 46\n35 0 0 R 40\n35 1 1 R 47\n36 0 0 L 28\n36 1 1 R 48\n37 0 0 R 49\n37 1 1 R 37\n38 0 0 L 36\n38 1 0 R 50\n39 0 0 R 29\n39 1 1 L 51\n40 0 0 L 52\n40 1 1 L 53\n41 0 0 R 29\n41 1 1 R 54\n42 0 0 R 55\n42 1 1 R 39\n43 0 0 R 56\n43 1 0 R 57\n44 0 0 R 58\n44 1 0 L 12\n45 0 0 R 56\n45 1 0 R 59\n46 0 0 R 60\n46 1 1 R 61\n47 0 0 R 62\n47 1 1 R 63\n48 0 0 R 64\n48 1 1 R 65\n49 0 0 R 12\n49 1 1 R 49\n50 0 0 R 66\n50 1 1 R 50\n51 0 0 R 67\n51 1 1 L 68\n52 0 0 R 69\n52 1 1 R 70\n53 0 0 R 43\n53 1 1 R 71\n54 0 0 R 69\n54 1 1 R 72\n55 0 0 L 73\n55 1 1 L 54\n56 0 0 L 74\n56 1 0 R 0\n57 0 0 R 75\n57 1 1 R 57\n58 0 0 R 76\n58 1 0 R 59\n59 0 0 R 77\n59 1 1 R 59\n" = some [some (1, .right, 1), some (1, .right, 0), some (0, .right, 2), some (0, .right, 0), some (1, .right, 3), some (1, .left, 4), some (1, .left, 5), some (1, .left, 6), some (0, .left, 5), some (1, .left, 4), some (0, .left, 7), some (1, .left, 4), some (0, .left, 8), some (0, .left, 9), some (1, .right, 10), some (0, .left, 7), some (0, .left, 7), some (0, .left, 8), some (1, .left, 6), some (1, .left, 9), some (0, .right, 10), some (0, .right, 11), some (0, .left, 12), some (0, .right, 11), some (1, .left, 13), some (0, .left, 13), some (0, .left, 13), some (1, .left, 14), some (0, .left, 15), some (1, .left, 14), some (0, .right, 16), some (1, .right, 17), some (1, .right, 16), some (1, .left, 18), some (0, .left, 14), some (0, .left, 19), some (0, .right, 20), some (1, .left, 15), some (0, .right, 21), some (0, .left, 20), some (0, .left, 14), some (0, .left, 17), some (0, .right, 21), some (1, .right, 22), some (0, .right, 23), some (1, .right, 24), some (0, .right, 25), some (1, .right, 26), some (0, .right, 27), some (1, .right, 28), some (0, .right, 29), some (0, .left, 5), some (0, .right, 30), some (1, .right, 31), some (0, .right, 32), some (1, .right, 33), some (0, .right, 34), some (1, .right, 35), some (0, .left, 36), some (0, .right, 37), some (0, .right, 38), some (1, .right, 39), some (0, .right, 38), some (1, .right, 40), some (0, .right, 41), some (1, .right, 42), some (0, .right, 43), some (1, .right, 44), some (0, .right, 45), some (1, .right, 46), some (0, .right, 40), some (1, .right, 47), some (0, .left, 28), some (1, .right, 48), some (0, .right, 49), some (1, .right, 37), some (0, .left, 36), some (0, .right, 50), some (0, .right, 29), some (1, .left, 51), some (0, .left, 52), some (1, .left, 53), some (0, .right, 29), some (1, .right, 54), some (0, .right, 55), some (1, .right, 39), some (0, .right, 56), some (0, .right, 57), some (0, .right, 58), some (0, .left, 12), some (0, .right, 56), some (0, .right, 59), some (0, .right, 60), some (1, .right, 61), some (0, .right, 62), some (1, .right, 63), some (0, .right, 64), some (1, .right, 65), some (0, .right, 12), some (1, .right, 49), some (0, .right, 66), some (1, .right, 50), some (0, .right, 67), some (1, .left, 68), some (0, .right, 69), some (1, .right, 70), some (0, .right, 43), some (1, .right, 71), some (0, .right, 69), some (1, .right, 72), some (0, .left, 73), some (1, .left, 54), some (0, .left, 74), some (0, .right, 0), some (0, .right, 75), some (1, .right, 57), some (0, .right, 76), some (0, .right, 59), some (0, .right, 77), some (1, .right, 59), none, none] := by
  decide +kernel

end Exec
