import QuiverMutation.Plane.Bit.Tables
import QuiverMutation.MatArr
/-! Extensional tables vs evaluator performance. Return arrays across a
recursive call so that Lean cannot eta-expand a matrix-valued definition
and evaluate its predecessor for every entry. The equations here preserve
both the result and the entire cost component. -/
namespace QuiverMutation.Plane.Bit
open Costed Matrix
variable {n : ℕ}

def prodArr : List (Mat n) → Array (Array ℤ)
  | [] => matArr (1 : Mat n)
  | M::Ms => matArr (M * arrMat (prodArr Ms))
@[simp] theorem prodArr_eq (l : List (Mat n)) : (arrMat (prodArr l) : Mat n) = l.prod := by
  induction l <;> simp_all [prodArr]

def bufferedΦ (U : Mat n) := prodArr ((List.finRange n).map fun i => reflMat (U+Uᵀ) (simple i))
@[simp] theorem bufferedΦ_eq (U : Mat n) : (arrMat (bufferedΦ U) : Mat n) = Dyadic.phiU U := by
  rw [bufferedΦ,prodArr_eq];rfl

def fastStep (M : Mat n) (r : Vec n) (t : Vec n × List ℤ) : Costed (Vec n × List ℤ) := do
  let p ← LinAlg.krylovStepC M r t
  pure (arrVec (vecArr p.1),p.2)
lemma fastStep_eq (M : Mat n) (r : Vec n) : fastStep M r = LinAlg.krylovStepC M r := by
  funext t;unfold fastStep;cases LinAlg.krylovStepC M r t; simp [Bind.bind]

def fastBerk : (n : ℕ) → Mat n → Costed (List ℤ)
  | 0,_ => pure [1]
  | k+1,A => do
    let M := A.submatrix Fin.succ Fin.succ
    let q ← fastBerk k M
    let s ← iterC (fastStep M (fun j => A 0 j.succ)) k (fun i => A i.succ 0,[])
    LinAlg.berkStepC k (A 0 0) q s.2
@[simp] theorem fastBerk_eq (n : ℕ) (A : Mat n) : fastBerk n A = LinAlg.berkC n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastBerk,LinAlg.berkC];simp only [fastStep_eq,ih,LinAlg.krylovC]
    apply congrArg (fun g => Bind.bind _ g)
    funext q
    generalize iterC _ _ _ = t
    cases t with | mk x c =>
      simp [Bind.bind]

def fastLoop (A : Mat n) (p : List ℤ) : ℕ → Mat n → List (Mat n) → Costed (List (Mat n))
  | 0, B, L => pure (B::L)
  | k+1, B, L => do
    let X ← LinAlg.matMulC A B
    let Y ← LinAlg.addDiagC (arrMat (matArr X) : Mat n) (p.getD (k+1) 0)
    fastLoop A p k (arrMat (matArr Y)) (B::L)
@[simp] theorem fastLoop_eq (A : Mat n) (p : List ℤ) (k : ℕ) (B : Mat n) (L : List (Mat n)) :
    fastLoop A p k B L = LinAlg.adjLoopC A p k B L := by
  induction k generalizing B L with
  | zero => rfl
  | succ k ih => rw [fastLoop,LinAlg.adjLoopC];simp only [arrMat_matArr,ih]

def fastAdj : (n : ℕ) → Mat n → Costed (List (Mat n))
  | 0, _ => pure []
  | k+1, A => do
    let p ← fastBerk (k+1) A
    fastLoop A p k 1 []
@[simp] theorem fastAdj_eq (n : ℕ) (A : Mat n) : fastAdj n A = LinAlg.adjC n A := by
  cases n with
  | zero => rfl
  | succ k => rw [fastAdj,LinAlg.adjC];simp only [fastBerk_eq,fastLoop_eq]

@[noinline] def fromArr {α : Type} [Inhabited α] (v : Array α) : Fin n → α :=
  fun i => v.getD i.val default
@[simp] lemma fromArr_eq {α : Type} [Inhabited α] (v : Fin n → α) :
    (fromArr (Array.ofFn v) : Fin n → α) = v := by funext i;simp [fromArr]
end QuiverMutation.Plane.Bit
