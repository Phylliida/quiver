import QuiverMutation.Plane.Bit.Buffers
import QuiverMutation.Plane.Bit.Scheduler
import QuiverMutation.Plane.Bit.ExactCost
/-! A single dense precomputation per order. In particular no query inside
the on-wall search recomputes the characteristic polynomial or a kernel
entry. Matrix/tuple charges follow the library's extensional table model. -/
namespace QuiverMutation.Plane.Bit
open Matrix Laurent Dyadic Costed
variable {n : ℕ}

def table {α : Type} (A : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of (tab fun i => tab (fun j => A i j))
@[simp] lemma table_eq {α : Type} (A : Matrix (Fin n) (Fin n) α) : table A = A := by
  ext i j;simp [table]

def denseProd : List (Mat n) → Mat n
  | [] => 1
  | M::Ms => table (M * denseProd Ms)
@[simp] lemma denseProd_eq (L : List (Mat n)) : denseProd L = L.prod := by
  induction L <;> simp_all [denseProd]

def densePhi (U : Mat n) : Mat n :=
  denseProd ((List.finRange n).map fun i => table (reflMat (U+Uᵀ) (simple i)))
@[simp] lemma phi_eq (U : Mat n) : densePhi U = Dyadic.phiU U := by simp [densePhi,Dyadic.phiU,reflProd]

structure Data (n : ℕ) where
  f : Poly
  S : ℕ
  K : PMat n

def data (U : Mat n) : Data n := ⟨charL U,rowS (Dyadic.phiU U),Matrix.of (kernelPoly U)⟩

def build (D : ℕ) (U : Mat n) : Costed (Data n) := do
  tick D
  let A := densePhi U
  let f ← LinAlg.berkC n A
  let As ← LinAlg.adjC n A
  let Bs := As.map table
  let k := table (Matrix.of fun i j => sumF fun r => LP.scale (-U r j) (Sel.adjEntry Bs r i))
  pure ⟨f,rowS A,k⟩

/-- Keep expensive tables as data, not eta-expanded nested functions. -/
def backed (D : ℕ) (U : Mat n) : Costed (Data n) := do
  tick D
  let V : Mat n := arrMat (matArr U)
  let A : Mat n := arrMat (bufferedΦ V)
  let f ← fastBerk n A
  let Bs ← fastAdj n A
  let K := Array.ofFn fun i => Array.ofFn fun j =>
    sumF fun r => LP.scale (-V r j) (Sel.adjEntry Bs r i)
  pure ⟨f,rowS A,Matrix.of fun i j => fromArr (fromArr K (n:=n) i) (n:=n) j⟩

@[csimp] theorem backed_eq : @build = @backed := by
  funext n D U
  have he : (table : Mat n → Mat n) = id := funext table_eq
  simp only [build,backed,arrMat_matArr,bufferedΦ_eq,fastBerk_eq,fastAdj_eq,fromArr_eq,
    phi_eq,he,List.map_id,table_eq]

@[simp] lemma build_val (D : ℕ) (U : Mat n) : (build D U).val = data U := by
  have he : (table : Mat n → Mat n) = id := funext table_eq
  simp only [build,val_bind,val_pure,phi_eq,LinAlg.val_berkC,table_eq,he,List.map_id];rfl

def buildBill (D n s : ℕ) := D + (384 * (n+1)^8 * (SelC.ePhiE n s+2)^2 +
    576 * (n+1)^8 * (SelC.ePhiE n s+2)^2)

theorem build_cost (D : ℕ) (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    (build D (companionAt B σ)).cost ≤ buildBill D n (maxAbs B).size := by
  let e := DecideW.ePhi n (DecideW.betaW B)
  have e1 : e.size ≤ SelC.ePhiE n (maxAbs B).size + 1 :=
    SelC.size_le_of_le_two_pow (SelC.ePhi_le_two_pow (SelC.betaW_le_two_pow B))
  have e2 : e.size+1 ≤ SelC.ePhiE n (maxAbs B).size + 2 := by omega
  have h := DecideW.abs_Phi_le (DecideW.abs_companionAt_le B σ)
  simp only [build,buildBill,cost_bind,cost_pure,cost_tick,add_zero,phi_eq]
  apply Nat.add_le_add_left; apply Nat.add_le_add
  · refine (LinAlg.cost_berkC_poly _ h).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e2 _)
  · refine (LinAlg.cost_adjC_poly _ h).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e2 _)

/-- Upper span of *either* input polynomial to a sign query in the sweep trial. -/
def W (n s : ℕ) := charW n s + derivW n s + (n*n+normExp n s) +
   (n*(n*n)+(probeW (work n s)+normExp n s))

def bill (n s : ℕ) := exactBill n (W n s) (SelC.aS n s)

/-- Dense local scratch block. On inputs of rank n and max-entry width s,
use schoolbook arithmetic in a common word covering contacts, the box,
levels, Φ, all signed coefficients, pointers and loop indices. A block
covers O(n⁴) table operations (including recomputing n² pairings), plus
linear coefficient passes for K or a sign argument. See COST.md. -/
def block (n s : ℕ) :=
  128 * (n+4)^5 * (W n s+1) * (n+s+W n s+widthPoly n s+SelC.aS n s+10)^2

def testP (s : ℕ) (d : Data n) (p : Poly) := queryC n (W n s) (SelC.aS n s) d.S d.f p
@[simp] lemma testP_val (s : ℕ) (U : Mat n) (p : Poly) : (testP s (data U) p).val = sgnR U p := by
  rw [testP,query_val];rfl
lemma testP_cost (B : Mat n) (σ : Equiv.Perm (Fin n)) {p : Poly} (h : Span (W n (maxAbs B).size) p) :
    (testP (maxAbs B).size (data (companionAt B σ)) p).cost ≤ bill n (maxAbs B).size :=
  query_cost ((char_span B σ).mono (by unfold W;omega)) h (radius B σ)

def row (s : ℕ) (d : Data n) (a : Fin n) : Costed (Fin n → Poly) := do
  let t ← testP s d (d.K a a)
  pure (tab fun i => LP.add (d.K i a) (LP.scale (if t = -1 then -1 else 1) (d.K a i)))
def cachedRow (s : ℕ) (d : Data n) (a : Fin n) : Costed (Fin n → Poly) := do
  let t ← testP s d (d.K a a)
  pure (fromArr (Array.ofFn fun i => LP.add (d.K i a) (LP.scale (if t = -1 then -1 else 1) (d.K a i))))
@[csimp] theorem row_cached_eq : @row = @cachedRow := by
  funext n s d a; simp only [row,cachedRow,tab_eq,fromArr_eq]

@[simp] lemma row_val (s : ℕ) (U : Mat n) (a : Fin n) : (row s (data U) a).val = heightPoly U a := by
  simp only [row,val_bind,testP_val,val_pure,tab_eq];rfl
lemma row_cost (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (row (maxAbs B).size (data (companionAt B σ)) a).cost ≤ bill n (maxAbs B).size := by
  simp only [row,cost_bind,cost_pure,add_zero]
  exact testP_cost B σ ((kernel_span B σ a a).mono (by unfold W;omega))

/-- `block` includes the n scalings and n list additions to form the
argument, in addition to the `queryC` Taylor and Horner charges. -/
def cached (s : ℕ) (d : Data n) (H : Fin n → Poly) : Ask n := fun x => do
  tick (block n s)
  testP s d (sumF fun i => LP.scale (x i) (H i))

@[simp] lemma raw_cached (s : ℕ) (U : Mat n) (a : Fin n) :
    raw (cached s (data U) (heightPoly U a)) = oracle U a := by
  funext x;simp only [raw,cached,val_bind,testP_val];rfl

theorem cache_cheap (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    let U := companionAt B σ; let s := (maxAbs B).size
    Cheap (cached s (data U) (heightPoly U a)) (work n s) (block n s + bill n s) := by
  intro U s x h
  simp only [cached,cost_bind,cost_tick]
  exact Nat.add_le_add_left (testP_cost B σ ((query_span B σ a h).mono (by unfold W s;omega))) _
end QuiverMutation.Plane.Bit
