import QuiverMutation.Plane.Bit.Buffers
import QuiverMutation.Plane.Free.DetSupport
/-! Length-only interpretation of the Laurent Berkowitz circuit. This is
needed because the existing bisection precision uses actual list lengths.
No polynomial coefficients are calculated here. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Laurent Dyadic Exact
variable {n : ℕ}

def prodL (a b : ℕ) := if a = 0 then 0 else a + (b-1)
lemma len_prod (p q : Poly) : (LP.mul p q).length = prodL p.length q.length := by
  induction p with
  | nil => simp [prodL,LP.mul]
  | cons a p ih =>
    have step (x y : ℕ) : max y (prodL x y + 1) = prodL (x+1) y := by
      cases x <;> cases y <;> simp [prodL] <;> omega
    rw [LP.mul,length_add,length_scale,List.length_cons,ih,List.length_cons];exact step _ _
lemma len_fold {α : Type} (xs : List α) (p : α → Poly) :
    ((xs.map p).foldr LP.add []).length = (xs.map (fun i => (p i).length)).foldr max 0 := by
  induction xs <;> simp_all [length_add]
lemma len_sum (p : Fin n → Poly) :
    (sumF p).length = ((List.finRange n).map (fun i => (p i).length)).foldr max 0 := by
  rw [sumF,←List.foldr_map];exact len_fold _ _

abbrev LMat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def ldot (v w : Fin n → ℕ) := ((List.finRange n).map (fun i => prodL (v i) (w i))).foldr max 0
def itL (A : LMat n) (v : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => v
  | k+1 => collectL fun i => ldot (A i) (itL A v k)
where collectL (v : Fin n → ℕ) := let l := List.ofFn v;fun i : Fin n => l.getD i.val 0

lemma len_it (A : PMat n) (v : Fin n → Poly) (k : ℕ) :
    (fun i => (iterateV A v k i).length) = itL (A.map List.length) (fun i => (v i).length) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [itL,←ih];funext i
    simp only [iterateV,timesV,collect_eq,len_sum,len_prod,ldot,itL.collectL,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,Matrix.map_apply];simp

lemma len_mom (A : PMat n) (r v : Fin n → Poly) (k : ℕ) :
    (pmoment A r v k).length = ldot (fun j => (r j).length)
      (itL (A.map List.length) (fun i => (v i).length) k) := by
  rw [pmoment,len_sum,←len_it];simp only [ldot,len_prod]

/-- Materialize every length-vector between matrix applications. -/
def larr (A : LMat n) (v : Fin n → ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn v
  | k+1 =>
    let t := larr A v k
    Array.ofFn fun i => ldot (A i) (fromArr t)
lemma larr_eq (A : LMat n) (v : Fin n → ℕ) (k : ℕ) :
    (fromArr (larr A v k) : Fin n → ℕ) = itL A v k := by
  induction k with
  | zero => rw [larr,fromArr_eq];rfl
  | succ k ih =>
    rw [larr,fromArr_eq,itL,ih];funext i
    simp [itL.collectL,List.getD_eq_getElem?_getD]
def bufferedL (A : LMat n) (v : Fin n → ℕ) (k : ℕ) := (fromArr (larr A v k) : Fin n → ℕ)
@[csimp] theorem buffered : @itL = @bufferedL := by
  funext n A v k;exact (larr_eq A v k).symm

def lengths : (n : ℕ) → LMat n → List ℕ
  | 0, _ => [1]
  | n+1, A =>
    let M := A.submatrix Fin.succ Fin.succ
    let q := lengths n M
    let data := List.ofFn fun l : Fin n => ldot (fun j => A 0 j.succ) (bufferedL M (fun i => A i.succ 0) l.val)
    (List.range (n+2)).map fun k =>
      max ((0::q).getD k 0) (max (prodL (A 0 0) (q.getD k 0))
        (((List.range (n-k)).map fun l => prodL (q.getD (l+k+1) 0) (data.getD l 0)).foldr max 0))

lemma get_len (q : List Poly) (i : ℕ) : (q.getD i []).length = (q.map List.length).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases q[i]? <;> rfl
lemma lengths_spec (n : ℕ) (A : PMat n) : (berkP n A).map List.length = lengths n (A.map List.length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let M := A.submatrix Fin.succ Fin.succ
    have eq : (A.map List.length).submatrix Fin.succ Fin.succ = M.map List.length := rfl
    rw [berkP,lengths,List.map_map]
    apply List.map_congr_left;intro k hk
    simp only [Function.comp_apply,length_add,length_scale,len_prod,psum,len_fold,len_mom,get_len,
      List.map_cons,List.length_nil,ih,eq,Matrix.map_apply,←buffered]
    congr 2
    apply congrArg (List.foldr max 0)
    apply List.map_congr_left;intro i hi
    have l : i < n := by rw [List.mem_range] at hi;omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos l,Option.getD_some];rfl

def padding (A : PMat n) := (lengths n (A.map List.length)).getD 0 0
lemma padding_spec (A : PMat n) : padding A = (detP A).length := by
  rw [padding,←lengths_spec,detP,length_scale,get_len]
end QuiverMutation.Plane.Free.Arithmetic
