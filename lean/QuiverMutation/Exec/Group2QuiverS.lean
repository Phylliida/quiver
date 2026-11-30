import QuiverMutation.Exec.ExportS

/-!
# `group2quiverS`: a finite presentation ↦ Tang's **slim** quiver (size reduction, milestone S-A6)

Build: `lake build group2quiverS` (from `lean/`); binary: `lean/.lake/build/bin/group2quiverS`.

The command-line interface is that of `group2quiver` (`Exec/Group2Quiver.lean`):
```
group2quiverS PRES                        -- B_G to stdout
group2quiverS PRES -o OUT                 -- B_G to OUT.B.txt
group2quiverS PRES --word "1 -2" -o OUT   -- also X_u to OUT.X.txt
group2quiverS PRES [--word "…"] --stats   -- sizes and nonzero counts only
```
with the same presentation and word formats and the same output format (first line `N`, then one
line `i j b`, 0-based, `i < j`, `b ≠ 0`, ordered by `i`, then `j`). The lines are exactly the
elements of `Exec.dumpBS rels` (resp. `Exec.dumpXS rels u`), streamed row by row
(`Exec.PrepS.dump_eq_rows`), so by `Exec.mem_dumpBS`/`Exec.mem_dumpXS` they are the nonzero entries of
`Tang.quiverOfS rels (Tang.XT rels)` (resp. `Tang.quiverOfS rels (Tang.YT rels u)`): `u = 1` in the
group iff the two quivers are mutation equivalent (`Tang.isTrivial_iff_mutEquivS`). The slim quiver
has `N = 50 mT + 52` vertices instead of `≈ 16 mT²`.

Reserved options (hooks for `docs/size-reduction/BLUEPRINT-S.md` §5.2, milestones S-B1/S-C2):
`--twogen` (apply the two-generator embedding `twoGenRels`/`twoGenWord` first) and `--tm "1RB…"`
(build the presentation of a standard Turing machine). They are parsed but rejected for now.

The parsing helpers are copies of those of `Exec/Group2Quiver.lean`: that module defines its own
`main` and cannot be imported here.
-/

open Exec

namespace Exec.Group2QuiverS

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

/-- Stream the slim dump of `P` (first line `N`); returns the number of entries written. -/
def writeDump (h : IO.FS.Stream) (P : PrepS) : IO ℕ := do
  let n := Tang.NTSof P.m
  h.putStrLn (toString n)
  let mut cnt := 0
  for i in [0:n] do
    for e in P.row i do
      h.putStrLn s!"{e.1} {e.2.1} {e.2.2}"
      cnt := cnt + 1
  return cnt

/-- Number of entries of the dump (nonzero entries above the diagonal) and the largest bit length
of an entry. -/
def countDump (P : PrepS) : ℕ × ℕ := Id.run do
  let mut cnt := 0
  let mut bits := 0
  for i in [0:Tang.NTSof P.m] do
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
  /-- reserved: two-generator embedding first (milestone S-B1) -/
  twogen : Bool := false
  /-- reserved: presentation of a standard Turing machine (milestone S-C2) -/
  tm : Option String := none

/-- Parse the command line. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--stats" :: rest, o => parseArgs rest { o with stats := true }
  | "--word" :: w :: rest, o => parseArgs rest { o with word := some w }
  | "-o" :: f :: rest, o => parseArgs rest { o with out := some f }
  | "--twogen" :: rest, o => parseArgs rest { o with twogen := true }
  | "--tm" :: t :: rest, o => parseArgs rest { o with tm := some t }
  | a :: rest, o =>
    if a.startsWith "-" then .error s!"unknown option {a}" else
    match o.pres with
    | none => parseArgs rest { o with pres := some a }
    | some _ => .error s!"unexpected argument {a}"

/-- Usage text. -/
def usage : String :=
  "usage: group2quiverS PRES [--word \"i j -k ...\"] [-o OUT] [--stats]\n" ++
  "  PRES: first line k (number of generators), then one relator per line\n" ++
  "        (integers ±i, 1 ≤ i ≤ k; '.' = empty relator; '#' starts a comment line)\n" ++
  "  writes the slim B_G (and X_u if --word is given) as: N, then lines 'i j b'\n" ++
  "        (0-based, i < j, b ≠ 0); N = 50 mT + 52\n" ++
  "  -o OUT: write OUT.B.txt (and OUT.X.txt); without -o, B_G goes to stdout\n" ++
  "  --stats: print mT, N, nonzero counts and timings instead of the matrices\n" ++
  "  reserved (not yet available): --twogen, --tm \"<bbchallenge machine>\"\n"

end Exec.Group2QuiverS

open Exec.Group2QuiverS in
def main (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  match parseArgs args {} with
  | .error e =>
    stderr.putStrLn s!"error: {e}"; stderr.putStr usage; return 1
  | .ok o =>
    -- hooks for milestones S-B1 (`--twogen`) and S-C2 (`--tm`)
    if o.twogen then
      stderr.putStrLn "error: --twogen is not available yet (milestone S-B1)"; return 2
    if o.tm.isSome then
      stderr.putStrLn "error: --tm is not available yet (milestone S-C2)"; return 2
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
      let PB := prepS rels xq
      let PX := word.map fun u => prepS rels (yq (w4 (Tang.commW u)))
      if o.stats then
        IO.println s!"generators k = {k}, relators = {rels.length}"
        IO.println s!"normals mT = {PB.m}, slim quiver size N = {Tang.NTSof PB.m} (full: {ntOf PB.m})"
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
        IO.println s!"wrote {base}.B.txt: N = {Tang.NTSof PB.m}, {nB} entries, {t1 - t0} ms"
        if let some P := PX then
          let nX ← IO.FS.withFile (base ++ ".X.txt") .write fun h => writeDump (IO.FS.Stream.ofHandle h) P
          let t2 ← IO.monoMsNow
          IO.println s!"wrote {base}.X.txt: N = {Tang.NTSof P.m}, {nX} entries, {t2 - t1} ms"
        return 0
