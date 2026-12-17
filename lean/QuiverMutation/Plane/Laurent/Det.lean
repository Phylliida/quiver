import QuiverMutation.DyadicDecide.PosOrder
/-! Division-free determinant over integer coefficient lists. Instead of
requiring lists to be a commutative ring, evaluate each step in ℝ and use
`LinAlg.charpoly_coeff_succ` there. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Polynomial Dyadic
variable {n : ℕ}
abbrev Poly := List ℤ
abbrev PMat (n : ℕ) := Matrix (Fin n) (Fin n) Poly
noncomputable def atR (A : PMat n) (t : ℝ) := A.map (LP.eval t)

def collect (v : Fin n → Poly) : Fin n → Poly :=
  let l := List.ofFn v
  fun i => l.getD i.val []
@[simp] lemma collect_eq (v : Fin n → Poly) : collect v = v := by
  funext i; simp [collect,List.getD_eq_getElem?_getD]

def timesV (A : PMat n) (v : Fin n → Poly) :=
  collect fun i => sumF fun j => LP.mul (A i j) (v j)

def iterateV (A : PMat n) (v : Fin n → Poly) : ℕ → Fin n → Poly
  | 0 => v
  | k+1 => timesV A (iterateV A v k)

def pmoment (A : PMat n) (r v : Fin n → Poly) (k : ℕ) :=
  let w := iterateV A v k
  sumF fun i => LP.mul (r i) (w i)

lemma it_eval (A : PMat n) (v : Fin n → Poly) (t : ℝ) (k : ℕ) :
    (fun i => LP.eval t (iterateV A v k i)) = atR A t ^ k *ᵥ fun j => LP.eval t (v j) := by
  induction k with
  | zero => simp [iterateV]
  | succ k ih =>
    rw [pow_succ',←mulVec_mulVec,←ih];funext i
    simp only [iterateV,timesV,collect_eq,lp_eval_sumF,lp_eval_mul,atR,mulVec,dotProduct,Matrix.map_apply]

lemma moment_eval (A : PMat n) (r v : Fin n → Poly) (t : ℝ) (k : ℕ) :
    LP.eval t (pmoment A r v k) = (fun i => LP.eval t (r i)) ⬝ᵥ
      (atR A t ^ k *ᵥ fun i => LP.eval t (v i)) := by
  rw [←it_eval];simp only [pmoment,lp_eval_sumF,lp_eval_mul,dotProduct]

def psum (v : ℕ → Poly) (n : ℕ) : Poly :=
  ((List.range n).map v).foldr LP.add []

lemma eval_psum (v : ℕ → Poly) (n : ℕ) (t : ℝ) :
    LP.eval t (psum v n) = ∑ i ∈ Finset.range n, LP.eval t (v i) := by
  rw [←LinAlg.list_sum_range];unfold psum
  induction List.range n with
  | nil => simp [LP.eval]
  | cons x xs ih => simp only [List.map_cons,List.foldr_cons,lp_eval_add,List.sum_cons,ih]

def berkP : (n : ℕ) → PMat n → List Poly
  | 0, _ => [[1]]
  | n+1, A =>
    let M := A.submatrix Fin.succ Fin.succ
    let q := berkP n M
    let s := pmoment M (fun i => A 0 i.succ) (fun i => A i.succ 0)
    (List.range (n+2)).map fun k =>
      LP.add (([]::q).getD k []) (LP.scale (-1) (LP.add (LP.mul (A 0 0) (q.getD k []))
        (psum (fun l => LP.mul (q.getD (l+k+1) []) (s l)) (n-k))))

lemma eval_step (x y z : Poly) (t : ℝ) :
    LP.eval t (LP.add x (LP.scale (-1) (LP.add y z))) = LP.eval t x - LP.eval t y - LP.eval t z := by
  rw [lp_eval_add,lp_eval_scale,lp_eval_add];push_cast;ring

theorem berkP_val (n : ℕ) (A : PMat n) (t : ℝ) (k : ℕ) :
    LP.eval t ((berkP n A).getD k []) = (atR A t).charpoly.coeff k := by
  induction n generalizing k with
  | zero => cases k <;> simp [berkP,coeff_one,charpoly_isEmpty,LP.eval,List.getD_eq_getElem?_getD]
  | succ n ih =>
    rw [berkP]
    by_cases hk : k < n+2
    · rw [LinAlg.getD_range_map _ _ _ _ hk,eval_step,lp_eval_mul,eval_psum,LinAlg.charpoly_coeff_succ]
      have head : LP.eval t (([] :: berkP n (A.submatrix Fin.succ Fin.succ)).getD k []) =
          (X * ((atR A t).submatrix Fin.succ Fin.succ).charpoly).coeff k := by
        cases k with
        | zero => simp [LP.eval]
        | succ k => rw [List.getD_cons_succ,ih,coeff_X_mul];rfl
      simp only [head,lp_eval_mul,ih,moment_eval];rfl
    · rw [List.getD_eq_default _ _ (by simp;omega),LinAlg.charpoly_coeff_eq_zero _ (by simp;omega)];rfl

def detP (A : PMat n) := LP.scale ((-1:ℤ)^n) ((berkP n A).getD 0 [])

theorem detP_eval (A : PMat n) (t : ℝ) : LP.eval t (detP A) = (atR A t).det := by
  rw [detP,lp_eval_scale,berkP_val,Matrix.det_eq_sign_charpoly_coeff,Fintype.card_fin];push_cast;rfl

def adjP (A : PMat n) (i j : Fin n) :=
  detP (A.updateRow j (fun k => if i = k then [1] else []))

theorem adjP_eval (A : PMat n) (t : ℝ) (i j : Fin n) :
    LP.eval t (adjP A i j) = adjugate (atR A t) i j := by
  rw [adjP,detP_eval,adjugate_apply]
  congr 1
  ext a b;by_cases h : a = j
  · subst a; by_cases e : i = b <;> simp [atR,LP.eval,e,eq_comm]
  · simp [atR,h,Matrix.updateRow_ne]
end QuiverMutation.Plane.Laurent
