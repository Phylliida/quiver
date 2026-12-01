import QuiverMutation.Collatz.QuiverSC2
import QuiverMutation.Collatz.Binary

/-!
# Linear-time evaluators for the self-cancelling quivers (stage 1 and stage 2)

Generalizes `collatzSource_eq_fast` / `collatzTarget_eq_fast` (`Collatz/Quiver.lean`) to any presentation
`rels`, any letter representation `ρ` and any word `u`, for both `Tang.quiverOfSC1` (stage 1) and
`Tang.quiverOfSC2` (stage 2). The committed `LetterRep.wmat` is a `List.prod` of matrices-as-functions
(`≈ 2^|w|` per entry); here the normals are computed once as data by the fold `wfast` (`toMat_wfast`), stored in
a list `ns`, and the data rows are computed from the target matrix as data `L`:

* `normalsOf ρ rels : List M2`, `vOf rels ns`, `dataOf rels ns L`;
* `fastSC1 rels ns L : Mat (NSC1 rels)`, `fastSC2 rels ns L : Mat (NSC2 rels)`;
* **`quiverOfSC1_XTP_eq`, `quiverOfSC1_YTP_eq`, `quiverOfSC2_XTP_eq`, `quiverOfSC2_YTP_eq`**: the committed quivers
  equal `fastSC· rels (normalsOf ρ rels) M2.one` (source) and `… (wfast ρ (commWP u))` (target);
* Collatz instances: **`collatzSourceSC2_eq_fast`**, **`collatzTargetSC2_eq_fast`** (stage 2, `196` vertices) and
  `collatzSource_eq_fastG`, `collatzTarget_eq_fastG` (stage 1, `199` vertices);
* binary targets (`Collatz/Binary.lean`): `collatzTargetBinSC2 n` with **`collatz_quiverBinSC2_iff`** and
  **`collatzTargetBinSC2_eq_fast`**; stage 1 `collatzTargetBin n`, `collatz_quiverBin_iff`,
  `collatzTargetBin_eq_fastG`. The source and `N` are unchanged; target entries grow like `O(log n)`.

The exporter `lake exe collatzquiver` (`Exec/ExportCollatz.lean`) evaluates `fastSC2` / `fastSC1` on
`collatzNormals` and the target matrix as data (`M2.one`, `targetMatBinFast n` or `targetMatFast n`), i.e. exactly
`collatzSourceSC2Fast`, `collatzTargetBinSC2Fast n`, `collatzTargetSC2Fast n` and their stage-1 analogues.
-/

namespace Collatz

open WordProblem Tang QuiverMutation Matrix Exec

/-! ### Generic evaluators -/

section Generic

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- The matrices of the normals of `rels`, as data. -/
def normalsOf : List M2 := (gListP rels).map (wfast ρ)

theorem normalsOf_length : (normalsOf ρ rels).length = mTP rels := by
  simp [normalsOf, mTP]

/-- The normals read from a list of data matrices (`1` out of range). -/
def vOf (ns : List M2) (i : Fin (mTP rels)) : V4 → ℤ := vec2 (ns.getD i.1 M2.one).toMat

/-- The data rows `f(L e_a)` for the target matrix `L` (as data). -/
def dataOf (ns : List M2) (L : M2) : V4 → KTP rels → ℤ :=
  fun a => fRow (vOf rels ns) (Lam L.toMat 1 *ᵥ Pi.single a 1)

/-- The stage-1 quiver from normals `ns` and target matrix `L`. -/
def fastSC1 (ns : List M2) (L : M2) : Mat (NSC1 rels) := quiverOfSC1m (vOf rels ns) (dataOf rels ns L)

/-- The stage-2 quiver from normals `ns` and target matrix `L`. -/
def fastSC2 (ns : List M2) (L : M2) : Mat (NSC2 rels) := quiverOfSC2m (vOf rels ns) (dataOf rels ns L)

theorem vOf_normalsOf : vOf rels (normalsOf ρ rels) = ρ.vTP rels := by
  funext i
  have hi : i.1 < (normalsOf ρ rels).length := by rw [normalsOf_length]; exact i.2
  rw [vOf, List.getD_eq_getElem _ _ hi]
  simp only [normalsOf, List.getElem_map, toMat_wfast]
  rfl

theorem XTP_eq_dataOf : XTP ρ rels = dataOf rels (normalsOf ρ rels) M2.one := by
  funext a
  rw [dataOf, M2.toMat_one, Lam_one_one, one_mulVec, vOf_normalsOf]
  rfl

theorem YTP_eq_dataOf (u : WordProblem.Word (k + 1)) :
    YTP ρ rels u = dataOf rels (normalsOf ρ rels) (wfast ρ (commWP u)) := by
  funext a
  simp only [dataOf, toMat_wfast, vOf_normalsOf]
  rfl

/-- **Stage-1 source, fast.** -/
theorem quiverOfSC1_XTP_eq :
    quiverOfSC1 ρ rels (XTP ρ rels) = fastSC1 rels (normalsOf ρ rels) M2.one := by
  rw [XTP_eq_dataOf, fastSC1, quiverOfSC1, vOf_normalsOf]

/-- **Stage-1 target, fast.** -/
theorem quiverOfSC1_YTP_eq (u : WordProblem.Word (k + 1)) :
    quiverOfSC1 ρ rels (YTP ρ rels u) = fastSC1 rels (normalsOf ρ rels) (wfast ρ (commWP u)) := by
  rw [YTP_eq_dataOf, fastSC1, quiverOfSC1, vOf_normalsOf]

/-- **Stage-2 source, fast.** -/
theorem quiverOfSC2_XTP_eq :
    quiverOfSC2 ρ rels (XTP ρ rels) = fastSC2 rels (normalsOf ρ rels) M2.one := by
  rw [XTP_eq_dataOf, fastSC2, quiverOfSC2, vOf_normalsOf]

/-- **Stage-2 target, fast.** -/
theorem quiverOfSC2_YTP_eq (u : WordProblem.Word (k + 1)) :
    quiverOfSC2 ρ rels (YTP ρ rels u) = fastSC2 rels (normalsOf ρ rels) (wfast ρ (commWP u)) := by
  rw [YTP_eq_dataOf, fastSC2, quiverOfSC2, vOf_normalsOf]

end Generic

/-- The same for the two-generator quivers of `Exec/PerProgramSC2.lean`, for any presentation. -/
theorem srcQSC2two_eq_fast {k : ℕ} (rels : List (WordProblem.Word k)) :
    srcQSC2two rels = fastSC2 (twoGenRels rels) (normalsOf (repNP 1) (twoGenRels rels)) M2.one :=
  quiverOfSC2_XTP_eq _ _

theorem tgtQSC2two_eq_fast {k : ℕ} (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    tgtQSC2two rels u = fastSC2 (twoGenRels rels) (normalsOf (repNP 1) (twoGenRels rels))
      (wfast (repNP 1) (commWP (twoGenWord u))) :=
  quiverOfSC2_YTP_eq _ _ _

/-! ### The Collatz instances -/

/-- The normals of the two-generator Collatz presentation (`48` matrices). -/
def collatzNormals : List M2 := normalsOf (repNP 1) (twoGenRels collatzRels)

/-- Stage-2 source, evaluated through `wfast`. -/
def collatzSourceSC2Fast : Mat (NSC2 (twoGenRels collatzRels)) :=
  fastSC2 (twoGenRels collatzRels) collatzNormals M2.one

/-- Stage-2 target, evaluated through `wfast`. -/
def collatzTargetSC2Fast (n : ℕ) : Mat (NSC2 (twoGenRels collatzRels)) :=
  fastSC2 (twoGenRels collatzRels) collatzNormals (targetMatFast n)

/-- Stage-1 source, evaluated through `wfast` (shared normals). -/
def collatzSourceSC1Fast : Mat (NSC1 (twoGenRels collatzRels)) :=
  fastSC1 (twoGenRels collatzRels) collatzNormals M2.one

/-- Stage-1 target, evaluated through `wfast` (shared normals). -/
def collatzTargetSC1Fast (n : ℕ) : Mat (NSC1 (twoGenRels collatzRels)) :=
  fastSC1 (twoGenRels collatzRels) collatzNormals (targetMatFast n)

/-- **The stage-2 Collatz source equals its fast evaluation.** -/
theorem collatzSourceSC2_eq_fast : collatzSourceSC2 = collatzSourceSC2Fast :=
  srcQSC2two_eq_fast collatzRels

/-- **The stage-2 Collatz target equals its fast evaluation.** -/
theorem collatzTargetSC2_eq_fast (n : ℕ) : collatzTargetSC2 n = collatzTargetSC2Fast n :=
  tgtQSC2two_eq_fast collatzRels (collatzWord n)

/-- The stage-1 Collatz source equals its fast evaluation (shared normals). -/
theorem collatzSource_eq_fastG : collatzSource = collatzSourceSC1Fast :=
  quiverOfSC1_XTP_eq _ _

/-- The stage-1 Collatz target equals its fast evaluation (shared normals). -/
theorem collatzTarget_eq_fastG (n : ℕ) : collatzTarget n = collatzTargetSC1Fast n :=
  quiverOfSC1_YTP_eq _ _ _

/-! ### Binary targets -/

/-- The stage-2 target quiver for `n`, spelled in binary (`collatzWordBin n`). -/
def collatzTargetBinSC2 (n : ℕ) : Mat (NSC2 (twoGenRels collatzRels)) :=
  tgtQSC2two collatzRels (collatzWordBin n)

/-- **Binary stage-2 Collatz family**: same source, `196` vertices, target entries of size `O(log n)`. -/
theorem collatz_quiverBinSC2_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2 (collatzTargetBinSC2 n) :=
  (isTrivial_collatzWordBin_iff n).symm.trans
    (isTrivial_iff_mutEquivSC2two collatzRels (collatzWordBin n))

/-- The stage-1 target quiver for `n`, spelled in binary. -/
def collatzTargetBin (n : ℕ) : Mat (NSC1 collatzRels2) :=
  quiverOfSC1 (repNP 1) collatzRels2 (YTP (repNP 1) collatzRels2 (twoGenWord (collatzWordBin n)))

/-- Binary stage-1 Collatz family (`199` vertices). -/
theorem collatz_quiverBin_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTargetBin n) :=
  (isTrivial_collatzWordBin_iff n).symm.trans
    ((isTrivial_twoGen_iff collatzRels (collatzWordBin n)).symm.trans
      (isTrivial_iff_mutEquivSC1N collatzRels2 (twoGenWord (collatzWordBin n))))

/-- The target matrix `[x, substWP (twoGenWord (collatzWordBin n))]`, as data. -/
def targetMatBinFast (n : ℕ) : M2 := wfast (repNP 1) (commWP (twoGenWord (collatzWordBin n)))

/-- Binary stage-2 target, evaluated through `wfast`. -/
def collatzTargetBinSC2Fast (n : ℕ) : Mat (NSC2 (twoGenRels collatzRels)) :=
  fastSC2 (twoGenRels collatzRels) collatzNormals (targetMatBinFast n)

/-- Binary stage-1 target, evaluated through `wfast`. -/
def collatzTargetBinSC1Fast (n : ℕ) : Mat (NSC1 (twoGenRels collatzRels)) :=
  fastSC1 (twoGenRels collatzRels) collatzNormals (targetMatBinFast n)

/-- **The binary stage-2 target equals its fast evaluation.** -/
theorem collatzTargetBinSC2_eq_fast (n : ℕ) : collatzTargetBinSC2 n = collatzTargetBinSC2Fast n :=
  tgtQSC2two_eq_fast collatzRels (collatzWordBin n)

/-- The binary stage-1 target equals its fast evaluation. -/
theorem collatzTargetBin_eq_fastG (n : ℕ) : collatzTargetBin n = collatzTargetBinSC1Fast n :=
  quiverOfSC1_YTP_eq _ _ _

/-- The stage-2 instance through the fast evaluators. -/
theorem collatz_quiverSC2Fast_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2Fast (collatzTargetSC2Fast n) := by
  rw [← collatzSourceSC2_eq_fast, ← collatzTargetSC2_eq_fast]
  exact collatz_quiverSC2_iff n

/-- The stage-1 instance through the fast evaluators. -/
theorem collatz_quiverSC1Fast_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC1Fast (collatzTargetSC1Fast n) := by
  rw [← collatzSource_eq_fastG, ← collatzTarget_eq_fastG]
  exact collatz_quiver_iff' n

end Collatz

/-! ### Cross-checks against the raw definitions (entries that only involve short normals) -/

open Collatz

/- Raw stage-2 entries (main indices `< 24`, data rows `192–195` on the first columns of the source, the
data–data block `2 · 9226 · 9230 = 170311960`, frozen scales `2 p2 = 9226 + 4 idx`), then the same entries
through the fast evaluator: both `[-6, -104, -168, 18452, 18452, 461900, 170311960, -170311960]`
(`docs/collatz/check_export.py` compares these with the exported JSON). -/
#eval [entry collatzSourceSC2 0 5, entry collatzSourceSC2 4 9, entry collatzSourceSC2 4 13,
  entry collatzSourceSC2 192 0, entry collatzSourceSC2 192 1, entry collatzSourceSC2 195 20,
  entry collatzSourceSC2 192 193, entry collatzSourceSC2 193 192]
#eval [entry (collatzTargetSC2 3) 0 5, entry (collatzTargetSC2 3) 4 13,
  entry (collatzTargetSC2 3) 192 193]
#eval [entry collatzSourceSC2Fast 0 5, entry collatzSourceSC2Fast 4 9, entry collatzSourceSC2Fast 4 13,
  entry collatzSourceSC2Fast 192 0, entry collatzSourceSC2Fast 192 1, entry collatzSourceSC2Fast 195 20,
  entry collatzSourceSC2Fast 192 193, entry collatzSourceSC2Fast 193 192]

/- The stage-1 unary target through `Quiver.lean`'s evaluator and through the generic one agree (entry
`(194, 0)` for `n = 1`, 192 digits); the binary and unary words coincide for `n = 0, 1`. -/
#eval entry (collatzTargetFast 1) 194 0 == entry (collatzTargetSC1Fast 1) 194 0
#eval (collatzWordBin 0 == collatzWord 0, collatzWordBin 1 == collatzWord 1, collatzWordBin 3 == collatzWord 3)

/-
Axiom check (`lean/scratch-CZ/Axioms3.lean`, 2026-11-30): `quiverOfSC1_XTP_eq`, `quiverOfSC1_YTP_eq`,
`quiverOfSC2_XTP_eq`, `quiverOfSC2_YTP_eq`, `collatzSourceSC2_eq_fast`, `collatzTargetSC2_eq_fast`,
`collatzSource_eq_fastG`, `collatzTarget_eq_fastG`, `collatzTargetBinSC2_eq_fast`, `collatzTargetBin_eq_fastG`,
`collatz_quiverBinSC2_iff`, `collatz_quiverBin_iff` depend on [propext, Classical.choice, Quot.sound].
-/
