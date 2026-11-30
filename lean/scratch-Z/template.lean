import QuiverMutation.Exec.PerProgram

/-!
# Two explicit quivers whose mutation equivalence is equivalent to the inconsistency of ZFC

Part of milestone E7 of `docs/executable/BLUEPRINT-E.md`. Provenance of the machines:
`docs/executable/ZF-MACHINES.md`; the downloaded tables are in `docs/papers/k211-patel/` and
`docs/papers/k215/`.

## What is proved here

For the 211-state machine **K211** (Shivam Patel, November 2026) we transcribe the published table
`K211.tm` (SHA-256 `110b226cc8fad87df54ecff82e2f73356b3f0620267e55e2a5ce5be1f03f4e49`), check the
transcription against the verbatim lines of that file by `decide +kernel` (`k211Std_parse`), turn it
into a Mathlib TM0 table `zfTable` (`stdToTM0`, 3 · 212 = 636 states, 2 symbols), and prove

* `zf_halts_iff : zfTable.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable [])`,
* `zfTable_N : NT (presRels (simMachine zfTable)) = 1106473906422867260`
  (the two quivers are `N × N` integer matrices with `N ≈ 1.1 · 10¹⁸`).

The same is done for the 215-state machine **K215** (`zfTable215`, `zf215_halts_iff`,
`zfTable215_N = 1192230258481367372`), whose ZFC theorem has independent proofs in Lean, Rocq and
(by Elliot Glazer) in Peano arithmetic in Metamath Zero.

## What is NOT proved here (external results)

* **"K211 halts ⟺ ZFC is inconsistent" is an external theorem, not proved in this project.** The
  statement "K211, started in state 0 on the all-zero two-way infinite tape, reaches its halt label
  211 after finitely many steps iff there is a finite ZFC derivation of falsity" is proved, with no
  hypotheses, (a) in Lean 4.32.1 as `k211_blank_halts_iff_zfc_refutation` (axioms `propext`,
  `Classical.choice`, `Quot.sound`), and (b) in first-order Peano arithmetic, in Metamath Zero, as
  `k211Literal_halts_iff_ZFC` (S. Patel, *A 211-state Turing machine for ZFC consistency*, review
  packet of 12 Nov 2026, `https://wiki.bbchallenge.org/w/images/b/b9/K211-review-by-email.zip`).
* For K215: Lean 4.32.0 `KEndpoint215.blank_halts_iff_zfc_refutation`, Rocq 9.1.0
  `K215F.CorrectDense215.tm215_halts_iff_ZFC_inconsistent` (V. Reshetnikov, ProveIt
  `c9dc7932…`), and PA/Metamath Zero `K215_halts_iff_ZFC_inconsistent_final` (E. Glazer,
  `github.com/elliotglazer/k215-pa` at `47c4e7ff…`).
* Those developments use their own definitions of the machine semantics. Here the halting notion
  is Mathlib's TM0 semantics of `zfTable` (`UnivTable.Halts`), obtained from the standard
  (write-and-move) table by `stdToTM0` of `Exec/PerProgram.lean`: a standard step becomes two TM0
  steps through an intermediate state, and the halt label (state 211, resp. 215) has no
  transitions, so `zfTable` halts exactly when the standard machine reaches the halt label. This
  correspondence is argued in `PerProgram.lean` (docstring of `stdToTM0`) and is not a Lean
  theorem.

Hence, combining `zf_halts_iff` with the external theorem: **ZFC is inconsistent iff the two
explicit quivers `srcQuiver zfTable` and `tgtQuiver zfTable []` are mutation equivalent.**

## Table format

`K211.tm` and `k215.tm` start with the line `#! start 0`, followed by one line `q r w D q'` per
transition (state, read symbol, written symbol, `L`/`R`, next state), sorted by `(q, r)`; the halt
label has no lines. `parseTM` reads the list of lines; `k211File`/`k215File` are the lines of the
files, verbatim (each file is these lines, each followed by a newline).
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## Reading the table files -/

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

/-- One line `q r w D q'`. -/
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
two symbols) into the standard-machine list of `PerProgram` (entry `2 q + r`), with one extra state,
the halt label, which has no transitions. -/
def parseTM : List String → Option (List StdEntry)
  | "#! start 0" :: rows => (tmRows 0 rows).map (· ++ [none, none])
  | _ => none

/-! ## K211 -/

/-- The 423 lines of `K211.tm` (SHA-256 `110b226c…4e49`), verbatim: 211 working states `0 … 210`,
two symbols, start state `0`, halt label `211`. -/
@@K211FILE@@

/-- K211 as a standard machine (`StdEntry` list; entry `2 q + r`); state `211` is the halt label. -/
@@K211STD@@

/-- **The transcription agrees with the published file.** -/
theorem k211Std_parse : parseTM k211File = some k211Std := by
  decide +kernel

/-- **K211 as a Mathlib TM0 table**: `3 · 212 = 636` states (`stdToTM0`), two symbols, start state
`0`, blank `0`. It is run on the blank tape, so the input symbols are irrelevant (all `0`). -/
def zfTable : UnivTable :=
  mkTable 636 2 (stdToTM0 212 2 k211Std) 0 0 0
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)

/-- **K211 halts (on the blank tape) iff the two explicit quivers are mutation equivalent.**
With the external theorem "K211 halts ⟺ ZFC ⊢ ⊥" (see the module docstring), the two quivers are
mutation equivalent iff ZFC is inconsistent. -/
theorem zf_halts_iff :
    zfTable.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable []) :=
  halts_iff_mutEquiv' zfTable [] (by simp)

/-- All sizes of the instance of K211. -/
theorem zfTable_sizes :
    sizesDef zfTable = ⟨636, 2, 1277, 5730, 5734, 22922, 262972656, 1106473906422867260⟩ := by
  rw [sizes_spec]; rfl

/-- **The exact size of the two quivers of `zf_halts_iff`** (`N × N` matrices). -/
theorem zfTable_N : NT (presRels (simMachine zfTable)) = 1106473906422867260 := by
  rw [NT_eq, mT_eq, presRels_length, quads_length]; rfl

/-! ## K215 -/

/-- The 431 lines of `k215.tm` (dense table, SHA-256 `fdbcef08…0090`), verbatim: 215 working states
`0 … 214`, two symbols, start state `0`, halt label `215`. -/
@@K215FILE@@

/-- K215 as a standard machine; state `215` is the halt label. -/
@@K215STD@@

theorem k215Std_parse : parseTM k215File = some k215Std := by
  decide +kernel

/-- K215 as a Mathlib TM0 table: `3 · 216 = 648` states. -/
def zfTable215 : UnivTable :=
  mkTable 648 2 (stdToTM0 216 2 k215Std) 0 0 0
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)

/-- K215 halts (on the blank tape) iff its two explicit quivers are mutation equivalent. -/
theorem zf215_halts_iff :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiver zfTable215) (tgtQuiver zfTable215 []) :=
  halts_iff_mutEquiv' zfTable215 [] (by simp)

theorem zfTable215_sizes :
    sizesDef zfTable215 = ⟨648, 2, 1301, 5838, 5842, 23354, 272973240, 1192230258481367372⟩ := by
  rw [sizes_spec]; rfl

theorem zfTable215_N : NT (presRels (simMachine zfTable215)) = 1192230258481367372 := by
  rw [NT_eq, mT_eq, presRels_length, quads_length]; rfl

/- Closed forms (instant):
`{ nQ := 636, nS := 2, M := 1277, quads := 5730, nbGens := 5734, nRels := 22922, mT := 262972656,
   N := 1106473906422867260 }`
`{ nQ := 648, nS := 2, M := 1301, quads := 5838, nbGens := 5842, nRels := 23354, mT := 272973240,
   N := 1192230258481367372 }` -/

end Exec
