import QuiverMutation.Collatz.Fast2
import QuiverMutation.Collatz.Decimal

/-!
# `collatzquiver`: export the verified Collatz quivers as JSON

Build: `lake build collatzquiver` (from `lean/`); binary: `lean/.lake/build/bin/collatzquiver`.

```
collatzquiver <n> [--sc1] [--source] [--unary] [--out FILE]
```

* default architecture: stage-2 self-cancelling (`196` vertices), `Collatz.collatz_quiverSC2_iff`:
  `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2 (collatzTargetSC2 n)`;
* `--sc1`: stage 1 (`199` vertices), `Collatz.collatz_quiver_iff'`:
  `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n)`;
* default spelling: binary, `[c, W(n) b W(n)⁻¹]` (`Collatz/Binary.lean`, entries of size `O(log n)`), with
  `Collatz.collatz_quiverBinSC2_iff` (stage 2) / `Collatz.collatz_quiverBin_iff` (stage 1);
* `--unary`: the original spelling `[c, aⁿ b a⁻ⁿ]` (entries of size `O(n)`);
* `--source`: the source quiver instead of the target (`n` is then optional; the source does not depend on
  the spelling);
* `--out FILE`: write to `FILE` instead of standard output.

The JSON object has the fields `architecture`, `N`, `n`, `kind`, `theorem`, `evaluator`, `frozen`, `data`,
`spelling`, `note` (and `guard` for stage 1), `max_digits`, `matrix` (list of rows; entries are JSON integers in full).

**What is exported.** The rows are `rowsOf B` for `B = fastSC2 (twoGenRels collatzRels) collatzNormals L`
(stage 2) or `fastSC1 …` (stage 1), with `L = M2.one` for the source, `L = targetMatBinFast n` (binary) or
`L = targetMatFast n` (unary) for the target (let-bound once, so that every entry is cheap). By the theorems
`rowsSC2_source`, `rowsSC2_targetBin`, `rowsSC2_target`, `rowsSC1_source`, `rowsSC1_targetBin`, `rowsSC1_target`
these are exactly the rows of `collatzSourceSC2`, `collatzTargetBinSC2 n`, `collatzTargetSC2 n`,
`collatzSource`, `collatzTargetBin n`, `collatzTarget n`.
-/

open Collatz Tang WordProblem QuiverMutation

namespace Exec.ExportCollatz

/-- The rows of a matrix. -/
def rowsOf {N : ℕ} (B : Mat N) : List (List ℤ) :=
  (List.finRange N).map fun i => (List.finRange N).map fun j => B i j

/-- Rows of a stage-2 quiver, with the number of normals `m` passed as a value (computed once by the
caller; `@[noinline]` keeps the compiler from re-evaluating `m`, `v`, `d` inside the entry loop). -/
@[noinline] def rowsQ2 (m : ℕ) (v : Fin m → V4 → ℤ) (d : V4 → Fin m × Bool → ℤ) : List (List ℤ) :=
  rowsOf (quiverOfSC2m v d)

/-- Rows of a stage-1 quiver (as `rowsQ2`). -/
@[noinline] def rowsQ1 (m : ℕ) (v : Fin m → V4 → ℤ) (d : V4 → Fin m × Bool → ℤ) : List (List ℤ) :=
  rowsOf (quiverOfSC1m v d)

/-- The exported stage-2 rows (definitionally `rowsOf (fastSC2 (twoGenRels collatzRels) collatzNormals L)`). -/
@[noinline] def rowsSC2 (L : M2) : List (List ℤ) :=
  rowsQ2 (mTP (twoGenRels collatzRels)) (vOf _ collatzNormals) (dataOf _ collatzNormals L)

/-- The exported stage-1 rows (definitionally `rowsOf (fastSC1 (twoGenRels collatzRels) collatzNormals L)`). -/
@[noinline] def rowsSC1 (L : M2) : List (List ℤ) :=
  rowsQ1 (mTP (twoGenRels collatzRels)) (vOf _ collatzNormals) (dataOf _ collatzNormals L)

theorem rowsSC2_eq (L : M2) : rowsSC2 L = rowsOf (fastSC2 (twoGenRels collatzRels) collatzNormals L) := rfl

theorem rowsSC1_eq (L : M2) : rowsSC1 L = rowsOf (fastSC1 (twoGenRels collatzRels) collatzNormals L) := rfl

theorem rowsSC2_source : rowsSC2 M2.one = rowsOf collatzSourceSC2 := by
  rw [collatzSourceSC2_eq_fast]; rfl

theorem rowsSC2_target (n : ℕ) : rowsSC2 (targetMatFast n) = rowsOf (collatzTargetSC2 n) := by
  rw [collatzTargetSC2_eq_fast]; rfl

theorem rowsSC2_targetBin (n : ℕ) : rowsSC2 (targetMatBinFast n) = rowsOf (collatzTargetBinSC2 n) := by
  rw [collatzTargetBinSC2_eq_fast]; rfl

theorem rowsSC1_targetBin (n : ℕ) : rowsSC1 (targetMatBinFast n) = rowsOf (collatzTargetBin n) := by
  rw [collatzTargetBin_eq_fastG]; rfl

theorem rowsSC1_source : rowsSC1 M2.one = rowsOf collatzSource := by
  rw [collatzSource_eq_fastG]; rfl

theorem rowsSC1_target (n : ℕ) : rowsSC1 (targetMatFast n) = rowsOf (collatzTarget n) := by
  rw [collatzTarget_eq_fastG]; rfl

/-! ### Command line and JSON -/

/-- Command-line options. -/
structure Opts where
  n : Option ℕ := none
  sc1 : Bool := false
  source : Bool := false
  unary : Bool := false
  out : Option String := none

/-- Parse the arguments. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--sc1" :: r, o => parseArgs r { o with sc1 := true }
  | "--source" :: r, o => parseArgs r { o with source := true }
  | "--unary" :: r, o => parseArgs r { o with unary := true }
  | "--out" :: f :: r, o => parseArgs r { o with out := some f }
  | ["--out"], _ => .error "--out needs a file name"
  | s :: r, o =>
    match s.toNat? with
    | some k => if o.n.isSome then .error "more than one n given" else parseArgs r { o with n := some k }
    | none => .error s!"unknown argument: {s}"

def usage : String :=
  "usage: collatzquiver <n> [--sc1] [--source] [--unary] [--out FILE]\n" ++
  "  writes the verified Collatz target quiver for n (or the source with --source) as JSON;\n" ++
  "  default architecture SC2 (196 vertices), --sc1 for stage 1 (199 vertices);\n" ++
  "  default spelling binary [c, W(n) b W(n)^-1], --unary for [c, a^n b a^-n]."

/-- A JSON list of integers; `Decimal.intReprFast` is `toString` (`Decimal.intReprFast_eq`), but subquadratic. -/
def jsonInts (xs : List ℤ) : String := "[" ++ ", ".intercalate (xs.map Decimal.intReprFast) ++ "]"

def jsonNats (xs : List ℕ) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

/-- A JSON string (the strings below contain no quotes, backslashes or control characters). -/
def jsonStr (s : String) : String := "\"" ++ s ++ "\""

/-- Number of decimal digits of `|z|`. -/
def digits (z : ℤ) : ℕ := (Decimal.natReprFast z.natAbs).length

/-- The JSON document. -/
def render (o : Opts) (N : ℕ) (rows : List (List ℤ)) : String :=
  let m := (N - (if o.sc1 then 7 else 4)) / 4
  let data : List ℕ := if o.sc1 then (List.range 4).map (4 * m + 2 + ·) else (List.range 4).map (4 * m + ·)
  let frozen : List ℕ := if o.sc1 then (List.range 6).map (4 * m + ·) else data
  let thm := match o.sc1, o.unary with
    | false, false => "Collatz.collatz_quiverBinSC2_iff"
    | false, true => "Collatz.collatz_quiverSC2_iff"
    | true, false => "Collatz.collatz_quiverBin_iff"
    | true, true => "Collatz.collatz_quiver_iff'"
  let ev := match o.sc1, o.source, o.unary with
    | false, true, _ => "Collatz.collatzSourceSC2_eq_fast"
    | false, false, false => "Collatz.collatzTargetBinSC2_eq_fast"
    | false, false, true => "Collatz.collatzTargetSC2_eq_fast"
    | true, true, _ => "Collatz.collatzSource_eq_fastG"
    | true, false, false => "Collatz.collatzTargetBin_eq_fastG"
    | true, false, true => "Collatz.collatzTarget_eq_fastG"
  let src := if o.sc1 then "collatzSource" else "collatzSourceSC2"
  let tgt := match o.sc1, o.unary with
    | false, false => "collatzTargetBinSC2"
    | false, true => "collatzTargetSC2"
    | true, false => "collatzTargetBin"
    | true, true => "collatzTarget"
  let stmt := "(exists k, collatz^[k] n = 1) <-> MutEquiv " ++ src ++ " (" ++ tgt ++ " n)"
  let spelling := if o.unary then "unary: [c, a^n b a^-n]"
    else "binary: [c, W(n) b W(n)^-1], W(n) = a^(n mod 2) t W(n div 2) t^-1, W(1) = a, W(0) = 1"
  let note := if o.sc1 then
      "MutEquiv mutates every vertex; 'frozen' lists the frozen block of the construction " ++
      "(2 markers, then the 4 data rows), which is self-frozen by the gcd argument; 'guard' is the guard " ++
      "vertex attached to it. Source and target differ only in the 'data' rows and columns. " ++
      "Vertices 0..4m-1 are the main component (normal i = index / 4), m = 48."
    else
      "MutEquiv mutates every vertex; 'frozen' lists the frozen block of the construction (the 4 data " ++
      "rows), which is self-frozen by the gcd argument. Source and target differ only in the 'data' rows " ++
      "and columns. Vertices 0..4m-1 are the main component (normal i = index / 4), m = 48."
  let srows : List (List String) := rows.map (·.map Decimal.intReprFast)
  let maxd := srows.foldl (fun acc r => r.foldl (fun a z => max a (z.length - if z.startsWith "-" then 1 else 0)) acc) 0
  let nStr := match o.n with
    | some k => toString k
    | none => "null"
  "{\n" ++
  "  \"architecture\": " ++ jsonStr (if o.sc1 then "SC1" else "SC2") ++ ",\n" ++
  "  \"N\": " ++ toString N ++ ",\n" ++
  "  \"n\": " ++ nStr ++ ",\n" ++
  "  \"kind\": " ++ jsonStr (if o.source then "source" else "target") ++ ",\n" ++
  "  \"theorem\": " ++ jsonStr thm ++ ",\n" ++
  "  \"statement\": " ++ jsonStr stmt ++ ",\n" ++
  "  \"evaluator\": " ++ jsonStr ev ++ ",\n" ++
  "  \"spelling\": " ++ jsonStr spelling ++ ",\n" ++
  "  \"frozen\": " ++ jsonNats frozen ++ ",\n" ++
  "  \"data\": " ++ jsonNats data ++ ",\n" ++
  (if o.sc1 then "  \"guard\": " ++ jsonNats [N - 1] ++ ",\n" else "") ++
  "  \"note\": " ++ jsonStr note ++ ",\n" ++
  "  \"max_digits\": " ++ toString maxd ++ ",\n" ++
  "  \"matrix\": [\n    " ++ ",\n    ".intercalate (srows.map fun r => "[" ++ ", ".intercalate r ++ "]") ++
    "\n  ]\n}\n"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"collatzquiver: {e}\n{usage}"
    return 1
  | .ok o =>
    if o.n.isNone && !o.source then
      IO.eprintln usage
      return 1
    let t0 ← IO.monoMsNow
    let n := o.n.getD 0
    let L : M2 := if o.source then M2.one else if o.unary then targetMatFast n else targetMatBinFast n
    -- force `L` before the rows are built
    let dL := digits L.a
    let t1 ← IO.monoMsNow
    let N := if o.sc1 then NSC1 (twoGenRels collatzRels) else NSC2 (twoGenRels collatzRels)
    let rows := if o.sc1 then rowsSC1 L else rowsSC2 L
    let nrows := rows.length
    let t2 ← IO.monoMsNow
    let doc := render o N rows
    match o.out with
    | some f => IO.FS.writeFile f doc
    | none => IO.print doc
    let t3 ← IO.monoMsNow
    IO.eprintln s!"collatzquiver: {if o.sc1 then "SC1" else "SC2"} {if o.source then "source" else s!"target n = {n} ({if o.unary then "unary" else "binary"})"}, N = {N} ({nrows} rows), L.a: {dL} digits, {doc.length} bytes; time: L {t1 - t0} ms, entries {t2 - t1} ms, JSON {t3 - t2} ms, total {t3 - t0} ms"
    return 0

end Exec.ExportCollatz

/-- The executable's entry point. -/
def main (args : List String) : IO UInt32 := Exec.ExportCollatz.main args

/-
Axiom check (`lean/scratch-CZ/Axioms3.lean`, 2026-11-30): `rowsSC2_source`, `rowsSC2_targetBin`, `rowsSC2_target`, `rowsSC1_source`,
`rowsSC1_targetBin`, `rowsSC1_target` depend on
[propext, Classical.choice, Quot.sound].
-/
