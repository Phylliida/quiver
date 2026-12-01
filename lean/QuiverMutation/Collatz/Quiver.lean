import QuiverMutation.Collatz.Presentation
import QuiverMutation.Tang.InstanceSC1

/-!
# The verified Collatz quiver family

Milestone C5 of the Collatz formalization (`docs/collatz/journal.md`).

The Collatz presentation (`collatzRels`, 5 generators, 7 relators) is rewritten on two generators
(`WordProblem.twoGenRels`, `WordProblem.isTrivial_twoGen_iff`) and fed to the self-cancelling instance
(`Tang.quiverOfSC1`, `Tang.isTrivial_iff_mutEquivSC1N`, letters `repNP 1`):

* `collatzSource : Mat (NSC1 (twoGenRels collatzRels))` and `collatzTarget n` (computable);
* **`collatz_quiver_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n)`**
  (`collatz_quiver_iff'`: the same for all `n : ℕ`);
* **`collatzQuiver_size : NSC1 (twoGenRels collatzRels) = 199`** (`= 4 · 48 + 7`, `48 = (2·2 + 2)(7 + 1)`);
* the direct five-generator family `collatzSource5`, `collatzTarget5 n`, `collatz_quiver5_iff`, of size
  `collatzQuiver5_size : NSC1 collatzRels = 391` (`= 4 · 96 + 7`, `96 = (2·5 + 2)(7 + 1)`).

Evaluation. The committed `LetterRep.wmat` is a `List.prod` of matrices-as-functions, so one entry of
`wmat w` costs `≈ 2^|w|`; entries of `collatzSource`/`collatzTarget n` that involve only the short normals
(`[]` and the five generators: main indices `< 24`, markers `192, 193`, guard `198`) evaluate directly,
but the data rows `194–197` of `collatzTarget n` involve the matrix of `[x, substWP (twoGenWord (collatzWord n))]`
(hundreds of letters). We therefore give a linear-time fold `wfast` with `toMat_wfast : (wfast ρ w).toMat =
ρ.wmat w`, and **`collatzTarget_eq_fast`**, **`collatzSource_eq_fast`**: the quivers equal
`quiverOfSC1m` applied to normals and data rows computed by `wfast`. The `#eval`s at the end use these.
-/

namespace Collatz

open WordProblem Tang QuiverMutation Matrix

/-! ### The two-generator presentation and the quivers -/

/-- The Collatz relators on two generators. -/
def collatzRels2 : List (Word 2) := twoGenRels collatzRels

/-- The source quiver of the Collatz family (computable). -/
def collatzSource : Mat (NSC1 collatzRels2) :=
  quiverOfSC1 (repNP 1) collatzRels2 (XTP (repNP 1) collatzRels2)

/-- The target quiver for the input `n` (computable). -/
def collatzTarget (n : ℕ) : Mat (NSC1 collatzRels2) :=
  quiverOfSC1 (repNP 1) collatzRels2 (YTP (repNP 1) collatzRels2 (twoGenWord (collatzWord n)))

/-- **The verified Collatz quiver family** (all `n : ℕ`; both sides are false for `n = 0`). -/
theorem collatz_quiver_iff' (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n) :=
  (isTrivial_collatzWord_iff' n).symm.trans
    ((isTrivial_twoGen_iff collatzRels (collatzWord n)).symm.trans
      (isTrivial_iff_mutEquivSC1N collatzRels2 (twoGenWord (collatzWord n))))

/-- **The verified Collatz quiver family.** For every positive integer `n`, the Collatz orbit of `n`
reaches `1` iff the two explicit `199 × 199` quivers `collatzSource` and `collatzTarget n` are mutation
equivalent. -/
theorem collatz_quiver_iff (n : ℕ) (_hn : 1 ≤ n) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n) :=
  collatz_quiver_iff' n

/-- **The size: `199 = 4 · 48 + 7`.** -/
theorem collatzQuiver_size : NSC1 collatzRels2 = 199 := by
  rw [NSC1_eq', collatzRels2, twoGenRels_length, collatzRels_length]

/-- The number of reflection normals: `48 = (2 · 2 + 2)(7 + 1)`. -/
theorem collatz_mTP : mTP collatzRels2 = 48 := by
  rw [mTP_eq, collatzRels2, twoGenRels_length, collatzRels_length]

theorem collatzSource_skew : IsSkew collatzSource := quiverOfSC1_skew _ _ _

theorem collatzTarget_skew (n : ℕ) : IsSkew (collatzTarget n) := quiverOfSC1_skew _ _ _

/-! ### The direct five-generator family -/

/-- The source quiver of the direct (five-generator) family. -/
def collatzSource5 : Mat (NSC1 collatzRels) :=
  quiverOfSC1 (repNP 4) collatzRels (XTP (repNP 4) collatzRels)

/-- The target quiver of the direct family. -/
def collatzTarget5 (n : ℕ) : Mat (NSC1 collatzRels) :=
  quiverOfSC1 (repNP 4) collatzRels (YTP (repNP 4) collatzRels (collatzWord n))

theorem collatz_quiver5_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource5 (collatzTarget5 n) :=
  (isTrivial_collatzWord_iff' n).symm.trans (isTrivial_iff_mutEquivSC1N collatzRels (collatzWord n))

/-- The size of the direct family: `391 = 4 · 96 + 7`. -/
theorem collatzQuiver5_size : NSC1 collatzRels = 391 := by
  rw [NSC1_eq', collatzRels_length]

/-! ### A linear-time evaluator for the matrices of words -/

/-- A `2 × 2` integer matrix as data. -/
structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr

namespace M2

/-- The matrix. -/
def toMat (x : M2) : Matrix (Fin 2) (Fin 2) ℤ := !![x.a, x.b; x.c, x.d]

/-- The data of a matrix. -/
def ofMat (A : Matrix (Fin 2) (Fin 2) ℤ) : M2 := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩

/-- The product. -/
def mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- The identity. -/
def one : M2 := ⟨1, 0, 0, 1⟩

theorem toMat_ofMat (A : Matrix (Fin 2) (Fin 2) ℤ) : (ofMat A).toMat = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem toMat_mul (x y : M2) : (x.mul y).toMat = x.toMat * y.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem toMat_one : one.toMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, one]

end M2

/-- The matrix of a word, by a fold over data (linear time). -/
def wfast {k : ℕ} (ρ : LetterRep k) (w : GWord k) : M2 :=
  w.foldr (fun q acc => (M2.ofMat (ρ.wletter q)).mul acc) M2.one

theorem toMat_wfast {k : ℕ} (ρ : LetterRep k) (w : GWord k) : (wfast ρ w).toMat = ρ.wmat w := by
  induction w with
  | nil => simp [wfast, LetterRep.wmat, M2.toMat_one]
  | cons q w ih =>
    show ((M2.ofMat (ρ.wletter q)).mul (wfast ρ w)).toMat = _
    rw [M2.toMat_mul, ih, M2.toMat_ofMat]
    simp [LetterRep.wmat]

/-! ### Fast normals and data rows, and the equalities with the quivers -/

/-- The matrices of the `48` normals, computed once. -/
def normalsFast : List M2 := (gListP collatzRels2).map (wfast (repNP 1))

theorem normalsFast_length : normalsFast.length = mTP collatzRels2 := by
  simp [normalsFast, mTP]

/-- The normals, read from `normalsFast`. -/
def vFast (i : Fin (mTP collatzRels2)) : V4 → ℤ :=
  vec2 (normalsFast.get ⟨i.1, by rw [normalsFast_length]; exact i.2⟩).toMat

theorem vFast_eq : vFast = (repNP 1).vTP collatzRels2 := by
  funext i
  simp only [vFast, normalsFast, List.get_eq_getElem, List.getElem_map, toMat_wfast]
  rfl

/-- Data rows of a quiver from a target matrix `L` (as data). -/
def dataFast (L : M2) : V4 → Fin (mTP collatzRels2) × Bool → ℤ :=
  fun a => fRow vFast (Lam L.toMat 1 *ᵥ Pi.single a 1)

/-- The target matrix `[x, substWP u]` of the input `n`, as data. -/
def targetMatFast (n : ℕ) : M2 := wfast (repNP 1) (commWP (twoGenWord (collatzWord n)))

/-- The source quiver, with linear-time normals. -/
def collatzSourceFast : Mat (NSC1 collatzRels2) :=
  quiverOfSC1m vFast (dataFast M2.one)

/-- The target quiver, with linear-time normals and data rows. -/
def collatzTargetFast (n : ℕ) : Mat (NSC1 collatzRels2) :=
  quiverOfSC1m vFast (dataFast (targetMatFast n))

theorem Lam_one_one : Lam 1 1 = (1 : Matrix V4 V4 ℤ) := by
  have h : adj2 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Lam, h]
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl

theorem collatzSource_eq_fast : collatzSource = collatzSourceFast := by
  have hd : XTP (repNP 1) collatzRels2 = dataFast M2.one := by
    funext a
    rw [dataFast, M2.toMat_one, Lam_one_one, one_mulVec, vFast_eq]
    rfl
  rw [collatzSource, collatzSourceFast, hd, quiverOfSC1, vFast_eq]

theorem collatzTarget_eq_fast (n : ℕ) : collatzTarget n = collatzTargetFast n := by
  have hd : YTP (repNP 1) collatzRels2 (twoGenWord (collatzWord n)) =
      dataFast (targetMatFast n) := by
    funext a
    simp only [YTP, dataFast, targetMatFast, toMat_wfast, vFast_eq]
    rfl
  rw [collatzTarget, collatzTargetFast, hd, quiverOfSC1, vFast_eq]

/-- Entry `(i, j)` of a quiver, with natural-number indices (`0` out of range). -/
def entry {N : ℕ} (B : Mat N) (i j : ℕ) : ℤ := if h : i < N ∧ j < N then B ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Row `i` of a quiver, restricted to the columns in `js`. -/
def rowAt {N : ℕ} (B : Mat N) (i : ℕ) (js : List ℕ) : List ℤ := js.map (entry B i)

end Collatz

/-! ### Sizes and smoke checks -/

open Collatz Tang

/- Sizes: `(199, 391, 48)`. -/
#eval (NSC1 collatzRels2, NSC1 collatzRels, mTP collatzRels2)

/- Raw entries of the committed definitions that only involve short normals (main indices `< 24`,
markers `192, 193`, data rows on the first `24` columns of the source, guard `198`). -/
#eval [entry collatzSource 0 5, entry collatzSource 4 9, entry collatzSource 192 0,
  entry collatzSource 193 6, entry collatzSource 194 0, entry collatzSource 197 21,
  entry collatzSource 198 194, entry collatzSource 194 195]
#eval [entry (collatzTarget 3) 0 5, entry (collatzTarget 3) 192 0, entry (collatzTarget 3) 198 194]

/- Through the verified fast evaluator (`collatzSource_eq_fast`, `collatzTarget_eq_fast`): data row
`194` of the source on the first `8` columns: `[28, 28, -28, -28, 252, 252, -252, -252]`. -/
#eval rowAt collatzSourceFast 194 (List.range 8)

/-- Sign and number of decimal digits of an integer. -/
def Collatz.signDigits (z : ℤ) : ℤ × ℕ := (z.sign, (toString z.natAbs).length)

/- The same row of the targets `n = 1, 3` (sign, number of digits): for `n = 1` the entries are
`±274447725968…459028508` (192 digits) and `±18926408089…460169988` (191 digits); for `n = 3`,
`±29153922864…` (375 digits) and `±20105068810…` (374 digits). -/
#eval (rowAt (collatzTargetFast 1) 194 (List.range 8)).map Collatz.signDigits
#eval (rowAt (collatzTargetFast 3) 194 (List.range 8)).map Collatz.signDigits

/- A main entry between two relator normals (indices `40 = 4·10`, `100 = 4·25`): `4`. -/
#eval entry collatzSourceFast 40 100

/-
Axiom check (`lean/scratch-CZ/Axioms2.lean`, 2026-11-30): `collatz_quiver_iff`, `collatz_quiver_iff'`,
`collatz_quiver5_iff`, `collatzSource_eq_fast`, `collatzTarget_eq_fast` depend on
[propext, Classical.choice, Quot.sound]; `collatzQuiver_size`, `collatz_mTP`, `collatzQuiver5_size` on
[propext, Quot.sound].
-/
