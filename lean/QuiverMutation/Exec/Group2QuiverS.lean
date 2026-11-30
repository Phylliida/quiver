import QuiverMutation.Exec.ExportS2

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

**`--twogen`** (reduction (B)): the presentation and the word are first rewritten on two generators
(`twoGenRels`, `twoGenWord`); the output is then `dumpB2 rels` / `dumpX2 rels u`, the nonzero entries of
`srcQ2 rels` / `tgtQ2 rels u` (`Exec.mem_dumpB2`, `Exec.mem_dumpX2`), and
`Exec.isTrivial_iff_mutEquiv2 : IsTrivial rels u ↔ MutEquiv (srcQ2 rels) (tgtQ2 rels u)`.
It pays off for `k ≥ 3` generators (`mT = 8 (1 + r)` instead of `(4 + 2k)(1 + r)`).

**`--tm "<bbchallenge string>"`** or **`--tmfile FILE`** (the `.tm` line format of
`Exec/ZFMachine.lean`, two symbols), with `--input "s₁ s₂ …"` (default: blank tape): the standard
machine `T` (`Exec.stdOfBB?` / `Exec.stdOfTMLines?`) is compiled by `StdSim.simStd` (reduction (C)),
its presentation rewritten on two generators, and the two quivers of
`Exec.std_halts_iff_mutEquiv : T.Halts l ↔ MutEquiv (srcQuiverStd T) (tgtQuiverStd T l)` are written
(`OUT.B.txt`, `OUT.X.txt`; `Exec.mem_dumpStdB`, `Exec.mem_dumpStdX`). Their size is
`N = 3200 (Q + 1)(nS + 1) + 1252` (`Exec.NStd_eq`), which `--stats` prints without building anything.
On the committed tables the machine is exactly `antihydraTM`/`k211TM`/`k215TM`
(`Exec.stdOfBB?_antihydra`, `Exec.stdOfTMLines?_k211`, `…_k215`), so the theorems
`antihydraM_halts_iff` (`N = 68452`), `k211M_halts_iff` (`N = 2046052`), `k215M_halts_iff` apply.

**`--stats`** prints sizes; it counts the nonzero entries only for `N ≤ 20000` or with **`--count`**
(counting evaluates every entry).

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

/-- Number of entries, largest bit length, and the size in bytes of the dump file (decimal lengths
of the entries estimated from their bit lengths, exact for the indices). -/
def countDumpBytes (P : PrepS) : ℕ × ℕ × ℕ := Id.run do
  let mut cnt := 0
  let mut bits := 0
  let mut bytes := (toString (Tang.NTSof P.m)).length + 1
  for i in [0:Tang.NTSof P.m] do
    for e in P.row i do
      cnt := cnt + 1
      let bb := Nat.log2 e.2.2.natAbs + 1
      bits := max bits bb
      bytes := bytes + (toString e.1).length + (toString e.2.1).length + 3 + bb * 30103 / 100000 + 1 +
        (if e.2.2 < 0 then 1 else 0)
  return (cnt, bits, bytes)

/-- Command-line options. -/
structure Opts where
  pres : Option String := none
  word : Option String := none
  out : Option String := none
  stats : Bool := false
  /-- two-generator embedding first (reduction (B)) -/
  twogen : Bool := false
  /-- a standard Turing machine in bbchallenge format (reduction (C), then (B)) -/
  tm : Option String := none
  /-- a standard Turing machine in the `.tm` line format -/
  tmfile : Option String := none
  /-- the input tape of the machine -/
  input : Option String := none
  /-- count nonzero entries even for large `N` -/
  count : Bool := false

/-- Parse the command line. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--stats" :: rest, o => parseArgs rest { o with stats := true }
  | "--word" :: w :: rest, o => parseArgs rest { o with word := some w }
  | "-o" :: f :: rest, o => parseArgs rest { o with out := some f }
  | "--twogen" :: rest, o => parseArgs rest { o with twogen := true }
  | "--tm" :: t :: rest, o => parseArgs rest { o with tm := some t }
  | "--tmfile" :: f :: rest, o => parseArgs rest { o with tmfile := some f }
  | "--input" :: t :: rest, o => parseArgs rest { o with input := some t }
  | "--count" :: rest, o => parseArgs rest { o with count := true }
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
  "  --stats: print mT, N (and nonzero counts if N <= 20000 or with --count) instead of the matrices\n" ++
  "  --twogen: rewrite the presentation and the word on two generators first\n" ++
  "  --tm \"1RB1RA_...\" | --tmfile FILE.tm [--input \"s1 s2 ...\"] (instead of PRES):\n" ++
  "        the two quivers of a standard Turing machine (needs -o OUT, or --stats)\n"

/-- Export (or count) the slim quivers of `rels` (and of the word, if any). -/
def runRels {k : ℕ} (o : Opts) (rels : List (WordProblem.Word k))
    (word : Option (WordProblem.Word k)) : IO UInt32 := do
  let stderr ← IO.getStderr
  let PB := prepS rels xq
  let PX := word.map fun u => prepS rels (yq (w4 (Tang.commW u)))
  if o.stats then
    IO.println s!"generators k = {k}, relators = {rels.length}"
    IO.println s!"normals mT = {PB.m}, slim quiver size N = {Tang.NTSof PB.m} (full: {ntOf PB.m})"
    if o.count || Tang.NTSof PB.m ≤ 20000 then
      let t0 ← IO.monoMsNow
      let (nB, bB, yB) := countDumpBytes PB
      let t1 ← IO.monoMsNow
      IO.println s!"B: {nB} nonzero entries above the diagonal ({2 * nB} in all), largest entry {bB} bits, dump ≈ {yB} bytes, {t1 - t0} ms"
      if let some P := PX then
        let (nX, bX, yX) := countDumpBytes P
        let t2 ← IO.monoMsNow
        IO.println s!"X: {nX} nonzero entries above the diagonal ({2 * nX} in all), largest entry {bX} bits, dump ≈ {yX} bytes, {t2 - t1} ms"
    else
      IO.println "(nonzero counts skipped for N > 20000; use --count)"
    return 0
  match o.out with
  | none =>
    if PX.isSome then
      stderr.putStrLn "error: two matrices are written; use -o OUT"; return 1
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

/-- The input tape: whitespace-separated naturals (`.` or empty: blank tape). -/
def parseTape (s : String) : Except String (List ℕ) :=
  let toks := tokens s
  if toks = ["."] then .ok [] else
  toks.mapM fun t => match t.toNat? with
    | some n => .ok n
    | none => .error s!"not a symbol: {t}"

/-- The quivers of a standard machine: sizes by the closed forms, then (unless `--stats` without
`--count`) the presentation of `simStd T`, rewritten on two generators, and its slim dump. -/
def runTM (o : Opts) (T : WordProblem.StdTM) (note : String) : IO UInt32 := do
  let stderr ← IO.getStderr
  let l ← match o.input with
    | none => pure []
    | some s =>
      match parseTape s with
      | .ok l => pure l
      | .error e => do stderr.putStrLn s!"error in --input: {e}"; return 1
  unless l.all (· < T.nS) do
    stderr.putStrLn s!"error: input symbols must be < {T.nS}"; return 1
  let q := (2 * T.nQ + 2) * (T.nS + 1)
  IO.println s!"standard machine: {T.nQ} states, {T.nS} symbols, input tape {l}{note}"
  IO.println s!"(C) modular machine: modulus {T.nS + T.nQ + 3}, {q} quadruples; presentation: {q + 4} generators, {4 * q + 2} relators"
  IO.println s!"(B) two generators: mT = {8 * (1 + (4 * q + 2))}; (A) slim quiver size N = {3200 * ((T.nQ + 1) * (T.nS + 1)) + 1252} (NStd_eq)"
  if o.stats && !o.count then return 0
  if !o.stats && o.out.isNone then
    stderr.putStrLn "error: two matrices are written; use -o OUT (or --stats)"; return 1
  runRels o (WordProblem.twoGenRels (WordProblem.presRels (StdSim.simStd T)))
    (some (WordProblem.twoGenWord (stdWord T l)))

end Exec.Group2QuiverS

open Exec.Group2QuiverS in
def main (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  match parseArgs args {} with
  | .error e =>
    stderr.putStrLn s!"error: {e}"; stderr.putStr usage; return 1
  | .ok o =>
    if let some s := o.tm then
      let some T := stdOfBB? s
        | stderr.putStrLn "error: cannot read the bbchallenge machine"; return 1
      let note := match parseBB? s.toList with
        | some (_, _, std) =>
          if std == antihydraStd then " (= antihydraTM: theorem antihydraM_halts_iff, N = 68452)" else ""
        | none => ""
      return ← runTM o T note
    if let some f := o.tmfile then
      let content ← IO.FS.readFile f
      let lines := ((content.replace "\r" "").splitOn "\n").filter (· ≠ "")
      let some T := stdOfTMLines? lines
        | stderr.putStrLn s!"error: cannot read the machine file {f}"; return 1
      let note := match parseTM lines with
        | some std =>
          if std == k211Std then " (= k211TM: theorem k211M_halts_iff, N = 2046052)"
          else if std == k215Std then " (= k215TM: theorem k215M_halts_iff, N = 2084452)" else ""
        | none => ""
      return ← runTM o T note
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
      if o.twogen then
        runRels o (WordProblem.twoGenRels rels) (word.map WordProblem.twoGenWord)
      else
        runRels o rels word
