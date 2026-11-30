import QuiverMutation.Exec.ExportS
import QuiverMutation.Exec.PerProgramS

/-!
# The slim exporter on transformed presentations: `--twogen` and `--tm`

Verified glue for the options `--twogen` and `--tm`/`--tmfile` of `group2quiverS`
(`Exec/Group2QuiverS.lean`). The exported matrices are the slim quivers `quiverOfS` of a transformed
presentation, so the soundness and completeness of the dump (`mem_dumpBS`, `mem_dumpXS` of
`Exec/ExportS.lean`) carry over:

* `--twogen` (reduction (B), `WordProblem/TwoGen.lean`): `dumpB2 rels`, `dumpX2 rels u` are the dumps
  of `srcQ2 rels`, `tgtQ2 rels u` (`mem_dumpB2`, `mem_dumpX2`), and
  `isTrivial_iff_mutEquiv2 : IsTrivial rels u ↔ MutEquiv (srcQ2 rels) (tgtQ2 rels u)`.
* `--tm` (reduction (C), `WordProblem/SimulateStd.lean`, then (B)): `dumpStdB T`, `dumpStdX T l` are the
  dumps of `srcQuiverStd T`, `tgtQuiverStd T l` (`mem_dumpStdB`, `mem_dumpStdX`), and
  `std_halts_iff_mutEquiv : T.Halts l ↔ MutEquiv (srcQuiverStd T) (tgtQuiverStd T l)`, of size
  `NStd_eq : N = 3200 (Q + 1)(nS + 1) + 1252`.
* Building the machine at run time: `stdOfBB?` (bbchallenge text) and `stdOfTMLines?` (the `.tm` line
  format of `Exec/ZFMachine.lean`), with `stdOfBB?_antihydra`, `stdOfTMLines?_k211`,
  `stdOfTMLines?_k215`: on the committed tables they return exactly `antihydraTM`, `k211TM`, `k215TM`.
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ### `--twogen` -/

section TwoGen

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The dump of the (A)+(B) source quiver. -/
def dumpB2 : List (ℕ × ℕ × ℤ) := dumpBS (twoGenRels rels)

/-- The dump of the (A)+(B) target quiver. -/
def dumpX2 (u : WordProblem.Word k) : List (ℕ × ℕ × ℤ) := dumpXS (twoGenRels rels) (twoGenWord u)

theorem mem_dumpB2 {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpB2 rels ↔ ∃ (hi : i < NTS (twoGenRels rels)) (hj : j < NTS (twoGenRels rels)),
      i < j ∧ srcQ2 rels ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 :=
  mem_dumpBS _

theorem mem_dumpX2 (u : WordProblem.Word k) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpX2 rels u ↔ ∃ (hi : i < NTS (twoGenRels rels)) (hj : j < NTS (twoGenRels rels)),
      i < j ∧ tgtQ2 rels u ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 :=
  mem_dumpXS _ _

end TwoGen

/-! ### `--tm` -/

section Std

variable (T : StdTM)

/-- The word of the start configuration on the tape `l`. -/
def stdWord (l : List ℕ) : WordProblem.Word ((StdSim.simStd T).quads.length + 4) :=
  commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l)

/-- The dump of the (A)+(B)+(C) source quiver of `T`. -/
def dumpStdB : List (ℕ × ℕ × ℤ) := dumpB2 (presRels (StdSim.simStd T))

/-- The dump of the (A)+(B)+(C) target quiver of `T` on the tape `l`. -/
def dumpStdX (l : List ℕ) : List (ℕ × ℕ × ℤ) := dumpX2 (presRels (StdSim.simStd T)) (stdWord T l)

theorem mem_dumpStdB {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpStdB T ↔
      ∃ (hi : i < NTS (twoGenRels (presRels (StdSim.simStd T))))
        (hj : j < NTS (twoGenRels (presRels (StdSim.simStd T)))),
        i < j ∧ srcQuiverStd T ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 :=
  mem_dumpB2 _

theorem mem_dumpStdX (l : List ℕ) {i j : ℕ} {b : ℤ} :
    (i, j, b) ∈ dumpStdX T l ↔
      ∃ (hi : i < NTS (twoGenRels (presRels (StdSim.simStd T))))
        (hj : j < NTS (twoGenRels (presRels (StdSim.simStd T)))),
        i < j ∧ tgtQuiverStd T l ⟨i, hi⟩ ⟨j, hj⟩ = b ∧ b ≠ 0 :=
  mem_dumpX2 _ _

end Std

/-! ### Building the machine at run time -/

/-- A standard machine from a table, if the bounds hold. -/
def mkStd? (Q nS : ℕ) (std : List StdEntry) : Option StdTM :=
  if h : 0 < Q ∧ 0 < nS ∧ stdOK Q nS std = true then
    some (StdTM.ofList Q nS std h.1 h.2.1 h.2.2)
  else none

theorem mkStd?_eq {Q nS : ℕ} {std : List StdEntry} (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) : mkStd? Q nS std = some (StdTM.ofList Q nS std hQ hS h) := by
  rw [mkStd?, dif_pos ⟨hQ, hS, h⟩]

/-- A bbchallenge string: `Q` = number of `_`-separated states, `nS` = transitions per state,
and the table (`Exec.parseStd`). -/
def parseBB? (cs : List Char) : Option (ℕ × ℕ × List StdEntry) := do
  let std ← parseStd cs
  let Q := (cs.filter (· = '_')).length + 1
  let nS := (cs.takeWhile (· ≠ '_')).length / 3
  if std.length = Q * nS then some (Q, nS, std) else none

/-- The standard machine of a bbchallenge string. -/
def stdOfBB? (s : String) : Option StdTM :=
  (parseBB? s.toList).bind fun p => mkStd? p.1 p.2.1 p.2.2

set_option synthInstance.maxSize 1024 in
theorem parseBB?_antihydra :
    parseBB? "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA".toList = some (6, 2, antihydraStd) := by
  decide

/-- **The bbchallenge string of Antihydra gives exactly `antihydraTM`** (so `--tm` on it exports the
quivers of `antihydraM_halts_iff`, `N = 68452`). -/
theorem stdOfBB?_antihydra :
    stdOfBB? "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA" = some antihydraTM := by
  rw [stdOfBB?, parseBB?_antihydra]
  exact mkStd?_eq (by decide) (by decide) (by decide)

/-- The `.tm` line format (`Exec.parseTM`, two symbols, halt label appended). -/
def parseTMFile? (lines : List String) : Option (ℕ × ℕ × List StdEntry) :=
  (parseTM lines).map fun std => (std.length / 2, 2, std)

/-- The standard machine of a `.tm` file given by its lines. -/
def stdOfTMLines? (lines : List String) : Option StdTM :=
  (parseTMFile? lines).bind fun p => mkStd? p.1 p.2.1 p.2.2

theorem stdOfTMLines?_k211 : stdOfTMLines? k211File = some k211TM := by
  rw [stdOfTMLines?, parseTMFile?, k211Std_parse]
  have hl : k211Std.length / 2 = 212 := by decide +kernel
  simp only [Option.map_some, Option.bind_some, hl]
  exact mkStd?_eq (by decide) (by decide) (by decide +kernel)

theorem stdOfTMLines?_k215 : stdOfTMLines? k215File = some k215TM := by
  rw [stdOfTMLines?, parseTMFile?, k215Std_parse]
  have hl : k215Std.length / 2 = 216 := by decide +kernel
  simp only [Option.map_some, Option.bind_some, hl]
  exact mkStd?_eq (by decide) (by decide) (by decide +kernel)

end Exec

/-
Demo (2026-11-30, compiled `group2quiverS`, single thread).
* `--twogen` on `docs/executable/examples/` (slim `N` without → with `--twogen`; `mT = 8(1+r)` for
  two generators, so it pays off only for `k ≥ 3`): ⟨a⟩ 352 → 452, ℤ/2 652 → 852, ℤ² 852 → 852,
  S₃ 1652 → 1652, S₄ 3552 → 2852 (B: 46,844 → 31,220 nonzeros, largest entry 249 → 3,733 bits,
  dump 2.2 → 17.5 MB). The output is byte-identical to a plain run on the explicitly rewritten
  two-generator presentation (z2, s4).
* `--tm "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA" --stats`: recognised as `antihydraTM`,
  `N = 68452` instantly. With `--count` (46.5 min, 28 GB): B 15,119,220 and X 15,119,228 nonzero entries
  above the diagonal, largest entry 102,820 bits, dump ≈ 2.34·10¹¹ bytes per quiver, so a full dump is
  not feasible here. One-state machines (`1RA---`, `---0RA`): `N = 20452`, 1,375,860 entries, 35.8k bits,
  ≈ 7.4 GB per quiver.
* `--tmfile` on the K211/K215 `.tm` files: recognised as `k211TM`/`k215TM`,
  `N = 2,046,052` / `2,084,452` (sizes only).

Axiom check (`lean/scratch-SC/Axioms3.lean`, 2026-11-30): `mem_dumpB2`, `mem_dumpX2`, `mem_dumpStdB`,
`mem_dumpStdX`, `parseBB?_antihydra`, `stdOfBB?_antihydra`, `stdOfTMLines?_k211`, `stdOfTMLines?_k215`
depend on [propext, Classical.choice, Quot.sound]; `mkStd?_eq` on [propext, Quot.sound].
-/
