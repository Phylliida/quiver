import QuiverMutation.CollatzCycle.Compact
import QuiverMutation.CollatzCycle.SmallWeights
import QuiverMutation.Collatz.Decimal

/-!
# Export either member of the compact Collatz-cycle pair

From `lean/`, build `QuiverMutation.Exec.ExportCycle134`, then run this file
with `lake env lean --run` and either `--source` or `--target`. Add
`--small-weights` to export the pair from `CollatzCycle.SmallWeights`. The
output is a JSON array of rows with exact integer entries.
-/

namespace Exec.ExportCycle134

open CollatzCycle NormRoute SmallCancel.QuiverJ SmallCancel.TheoremJ Tang QuiverMutation Matrix

private abbrev normals := GN cycleRels cycleWords

private def cachedNormals : Array I4 := normals.toArray.map w4

private def cachedFrame {m : ℕ} (cache : Array I4) (i : Fin m) : V4 → ℤ :=
  vec2 ((cache[i.val]?).getD ⟨1, 0, 0, 1⟩).toMat

private theorem cachedFrame_eq (ρ : RepJ (Fin 2)) (G : List W2) (fast : W2 → I4)
    (hfast : ∀ w, (fast w).toMat = ρ.wmat w) : cachedFrame (G.toArray.map fast) = ρ.vJ G := by
  funext i
  simp only [cachedFrame, Array.getElem?_map, List.getElem?_toArray,
    getElem?_pos G i.val i.isLt, Option.map_some, Option.getD_some, hfast]
  rfl

/-- Use data matrices for the word products to avoid expanding each entry recursively. -/
@[noinline] def matrixOfProducts (m : ℕ) (cache : Array I4) (W : Option I4) : Mat (NSC3of m) :=
  let v := cachedFrame cache
  let d := match W with
    | none => fun c => fRow v (Y3 c)
    | some w => YofP3 v w.toMat
  quiverOfSC3E (EmatS v σtri) d

def matrix (cache : Array I4) (W : Option I4) : Mat 134 := matrixOfProducts normals.length cache W

def source : Mat 134 := matrix cachedNormals none

def target : Mat 134 := matrix cachedNormals (some (w4 (zW cycleWords cycleQuery)))

theorem source_eq : source = cycleSource134 := by
  simp only [source, matrix, matrixOfProducts, cachedNormals, cachedFrame_eq repF2 normals w4 toMat_w4]
  rfl

theorem target_eq : target = cycleTarget134 := by
  simp only [target, matrix, matrixOfProducts, cachedNormals, cachedFrame_eq repF2 normals w4 toMat_w4, toMat_w4]
  rfl

/-- The two letters and their inverses as data matrices. -/
private def smallLetter : Fin 2 × Bool → I4
  | (0, true) => ⟨1, 0, 4, 1⟩
  | (0, false) => ⟨1, 0, -4, 1⟩
  | (1, true) => ⟨1, -4, -8, 33⟩
  | (1, false) => ⟨33, 4, 8, 1⟩

private theorem smallLetter_eq (p : Fin 2 × Bool) :
    (smallLetter p).toMat = SmallWeights.representation.wletter p := by
  obtain ⟨i, b⟩ := p
  have h0 : SmallWeights.representation.mat 0 = !![1, 0; 4, 1] := repSanovShift_mat0 (-2)
  have h1 : SmallWeights.representation.mat 1 = !![1, -4; -8, 33] := repSanovShift_negTwo_mat1
  fin_cases i <;> cases b <;>
    simp [smallLetter, I4.toMat, RepJ.wletter, adj2, h0, h1]

private def smallProduct (w : W2) : I4 :=
  w.foldr (fun letter acc => (smallLetter letter).mul acc) ⟨1, 0, 0, 1⟩

private theorem smallProduct_eq (w : W2) : (smallProduct w).toMat = SmallWeights.representation.wmat w := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons letter w ih =>
    rw [smallProduct, List.foldr_cons, ← smallProduct, I4.toMat_mul, smallLetter_eq, ih]
    simp [RepJ.wmat]

private def smallNormals : Array I4 := SmallWeights.normals.toArray.map smallProduct

def sourceSmallWeights : Mat 134 := matrixOfProducts SmallWeights.normals.length smallNormals none

def targetSmallWeights : Mat 134 := matrixOfProducts SmallWeights.normals.length smallNormals
  (some (smallProduct (zW SmallWeights.words Centered.query)))

theorem sourceSmallWeights_eq : sourceSmallWeights = SmallWeights.source := by
  simp only [sourceSmallWeights, matrixOfProducts, smallNormals, cachedFrame_eq _ _ _ smallProduct_eq]
  rfl

theorem targetSmallWeights_eq : targetSmallWeights = SmallWeights.target := by
  simp only [targetSmallWeights, matrixOfProducts, smallNormals, cachedFrame_eq _ _ _ smallProduct_eq, smallProduct_eq]
  rfl

@[noinline] private def json (B : Mat 134) : String :=
  let rows := (List.finRange 134).map fun i =>
    "[" ++ ",".intercalate ((List.finRange 134).map fun j => Collatz.Decimal.intReprFast (B i j)) ++ "]"
  "[\n" ++ ",\n".intercalate rows ++ "\n]"

def run (args : List String) : IO UInt32 := do
  match args with
  | ["--source"] => IO.println (json source); pure 0
  | ["--target"] => IO.println (json target); pure 0
  | ["--source", "--small-weights"] | ["--small-weights", "--source"] =>
    IO.println (json sourceSmallWeights)
    pure 0
  | ["--target", "--small-weights"] | ["--small-weights", "--target"] =>
    IO.println (json targetSmallWeights)
    pure 0
  | _ =>
    IO.eprintln ("Usage: lake env lean --run QuiverMutation/Exec/ExportCycle134.lean " ++
      "(--source | --target) [--small-weights]")
    pure 2

end Exec.ExportCycle134

def main : List String → IO UInt32 := Exec.ExportCycle134.run
