import QuiverMutation.Exec.Export

/-!
# `group2quiver`: a finite presentation ↦ Tang's quiver (sparse skew-symmetric matrix)

Build: `lake build group2quiver` (from `lean/`); binary: `lean/.lake/build/bin/group2quiver`.

```
group2quiver PRES                        -- B_G to stdout
group2quiver PRES -o OUT                 -- B_G to OUT.B.txt
group2quiver PRES --word "1 -2" -o OUT   -- also X_u to OUT.X.txt
group2quiver PRES [--word "…"] --stats   -- sizes and nonzero counts only
```

**Presentation file `PRES`.** Lines starting with `#` and empty lines are ignored. The first line is
the number `k` of generators. Every further line is one relator: whitespace-separated nonzero integers,
`i` for generator `i` (`1 ≤ i ≤ k`) and `-i` for its inverse; a line `.` is the empty relator.
The word `u` of `--word` has the same format (`.` or `""` for the empty word).

**Output.** The first line is `N`; then one line `i j b` (0-based, `i < j`, `b ≠ 0`) for every nonzero
entry above the diagonal, ordered by `i`, then `j`. The matrix is skew-symmetric (`b_ji = -b_ij`,
zero diagonal). The lines are exactly the elements of `Exec.dumpB rels` (resp. `Exec.dumpX rels u`),
streamed row by row (`Exec.Prep.dump_eq_rows`), so by `Exec.mem_dumpB`/`Exec.mem_dumpX` they are
the nonzero entries of `Tang.quiverOf rels (Tang.XT rels)` (resp. `Tang.quiverOf rels (Tang.YT rels u)`),
the quivers of Tang's reduction: `u = 1` in the group iff `B_G` and `X_u` are mutation equivalent
(`Tang.isTrivial_iff_mutEquiv`).
-/

open Exec

namespace Exec.Group2Quiver

/-- Whitespace-separated tokens of a line. -/
def tokens (s : String) : List String :=
  ((s.replace "\t" " ").splitOn " ").filter (· ≠ "")

/-- A letter `±i` as a generator of `Fin k` with its sign. -/
def toLetter (k : ℕ) (z : ℤ) : Except String (Fin k × Bool) :=
  if h : 0 < z.natAbs ∧ z.natAbs ≤ k then .ok (⟨z.natAbs - 1, by omega⟩, decide (0 < z))
  else .error s!"bad letter {z}: generators are ±1 … ±{k}"

/-- A word from its tokens (`.` is the empty word). -/
def parseWord (k : ℕ) (toks : List String) : Except String (WordProblem.Word k) :=
  if toks = ["."] then .ok [] else
  toks.mapM fun t => match t.toInt? with
    | some z => toLetter k z
    | none => .error s!"not an integer: {t}"

/-- The relevant lines of a file (no comments, no empty lines), as token lists. -/
def contentLines (content : String) : List (List String) :=
  (((content.replace "\r" "").splitOn "\n").map tokens).filter fun ts =>
    match ts with
    | [] => false
    | t :: _ => !t.startsWith "#"

/-- A presentation: `k` and the relators. -/
def parsePres (content : String) : Except String ((k : ℕ) × List (WordProblem.Word k)) :=
  match contentLines content with
  | [] => .error "empty presentation"
  | first :: rest =>
    match first with
    | [kt] =>
      match kt.toNat? with
      | some k => do
        let rels ← rest.mapM (parseWord k)
        return ⟨k, rels⟩
      | none => .error s!"first line must be the number of generators, got {kt}"
    | _ => .error "first line must be the number of generators"

/-- Stream the dump of `P` (first line `N`); returns the number of entries written. -/
def writeDump (h : IO.FS.Stream) (P : Prep) : IO ℕ := do
  let n := ntOf P.m
  h.putStrLn (toString n)
  let mut cnt := 0
  for i in [0:n] do
    for e in P.row i do
      h.putStrLn s!"{e.1} {e.2.1} {e.2.2}"
      cnt := cnt + 1
  return cnt

/-- Number of entries of the dump (nonzero entries above the diagonal) and the largest bit length
of an entry. -/
def countDump (P : Prep) : ℕ × ℕ := Id.run do
  let mut cnt := 0
  let mut bits := 0
  for i in [0:ntOf P.m] do
    for e in P.row i do
      cnt := cnt + 1
      bits := max bits (Nat.log2 e.2.2.natAbs + 1)
  return (cnt, bits)

/-- Command-line options. -/
structure Opts where
  pres : Option String := none
  word : Option String := none
  out : Option String := none
  stats : Bool := false

/-- Parse the command line. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--stats" :: rest, o => parseArgs rest { o with stats := true }
  | "--word" :: w :: rest, o => parseArgs rest { o with word := some w }
  | "-o" :: f :: rest, o => parseArgs rest { o with out := some f }
  | a :: rest, o =>
    if a.startsWith "-" then .error s!"unknown option {a}" else
    match o.pres with
    | none => parseArgs rest { o with pres := some a }
    | some _ => .error s!"unexpected argument {a}"

/-- Usage text. -/
def usage : String :=
  "usage: group2quiver PRES [--word \"i j -k ...\"] [-o OUT] [--stats]\n" ++
  "  PRES: first line k (number of generators), then one relator per line\n" ++
  "        (integers ±i, 1 ≤ i ≤ k; '.' = empty relator; '#' starts a comment line)\n" ++
  "  writes B_G (and X_u if --word is given) as: N, then lines 'i j b' (0-based, i < j, b ≠ 0)\n" ++
  "  -o OUT: write OUT.B.txt (and OUT.X.txt); without -o, B_G goes to stdout\n" ++
  "  --stats: print mT, N, nonzero counts and timings instead of the matrices\n"

end Exec.Group2Quiver

open Exec.Group2Quiver in
def main (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  match parseArgs args {} with
  | .error e =>
    stderr.putStrLn s!"error: {e}"; stderr.putStr usage; return 1
  | .ok o =>
    let some presFile := o.pres
      | stderr.putStr usage; return 1
    let content ← IO.FS.readFile presFile
    match parsePres content with
    | .error e => stderr.putStrLn s!"error in {presFile}: {e}"; return 1
    | .ok ⟨k, rels⟩ =>
      let word ← match o.word with
        | none => pure none
        | some w =>
          match parseWord k (tokens w) with
          | .ok u => pure (some u)
          | .error e => do stderr.putStrLn s!"error in --word: {e}"; return 1
      let PB := prep rels xq
      let PX := word.map fun u => prep rels (yq (w4 (Tang.commW u)))
      if o.stats then
        IO.println s!"generators k = {k}, relators = {rels.length}"
        IO.println s!"normals mT = {PB.m}, quiver size N = {ntOf PB.m}"
        let t0 ← IO.monoMsNow
        let (nB, bB) := countDump PB
        let t1 ← IO.monoMsNow
        IO.println s!"B_G: {nB} nonzero entries above the diagonal ({2 * nB} in all), largest entry {bB} bits, {t1 - t0} ms"
        if let some P := PX then
          let (nX, bX) := countDump P
          let t2 ← IO.monoMsNow
          IO.println s!"X_u: {nX} nonzero entries above the diagonal ({2 * nX} in all), largest entry {bX} bits, {t2 - t1} ms"
        return 0
      match o.out with
      | none =>
        if PX.isSome then
          stderr.putStrLn "error: --word needs -o OUT (two matrices are written)"; return 1
        let _ ← writeDump (← IO.getStdout) PB
        return 0
      | some base =>
        let t0 ← IO.monoMsNow
        let nB ← IO.FS.withFile (base ++ ".B.txt") .write fun h => writeDump (IO.FS.Stream.ofHandle h) PB
        let t1 ← IO.monoMsNow
        IO.println s!"wrote {base}.B.txt: N = {ntOf PB.m}, {nB} entries, {t1 - t0} ms"
        if let some P := PX then
          let nX ← IO.FS.withFile (base ++ ".X.txt") .write fun h => writeDump (IO.FS.Stream.ofHandle h) P
          let t2 ← IO.monoMsNow
          IO.println s!"wrote {base}.X.txt: N = {ntOf P.m}, {nX} entries, {t2 - t1} ms"
        return 0
