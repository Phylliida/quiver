import QuiverMutation.Plane.Bit.Moments
import QuiverMutation.Plane.Bit.Tree
import QuiverMutation.Plane.Bit.Trial
/-! Costed direct selector. Its powers are calculated separately, once.
The cleared determinant is shared by every cofactor query and by the
final comparison of characteristic polynomials. -/
namespace QuiverMutation.Plane.Bit
open Matrix Laurent Dyadic Costed
variable {m n s : ℕ} {B : Mat (m+1)}

/-- One Berkowitz level on a `(k+1)`-matrix, scratch capacity `L`. There
are k+2 output cells (each a polynomial), ≤k products of a child entry
and a moment per cell, and ≤k dense matvecs of k² scalar products per
moment, even when no moments are reused. A polynomial operation uses at
most `(2L+4)^2` schoolbook coefficient operations at `(2L+4)^2` bit cost.
The level also pays for padding, matrix indexing and sign changes. -/
def levelBill (k L : ℕ) := 32 * (k+3)^5 * (2*L+4)^4

def berkC (L : ℕ) : (n : ℕ) → PMat n → Costed (List Poly)
  | 0, _ => pure [[1]]
  | n+1,A => do
    let M := A.submatrix Fin.succ Fin.succ
    let q ← berkC L n M
    tick (levelBill n L)
    let t := pmoment M (fun i => A 0 i.succ) (fun i => A i.succ 0)
    pure ((List.range (n+2)).map fun k =>
      LP.add (([]::q).getD k []) (LP.scale (-1) (LP.add (LP.mul (A 0 0) (q.getD k []))
        (Laurent.psum (fun l => LP.mul (q.getD (l+k+1) []) (t l)) (n-k)))))

@[simp] lemma berk_val (L n) (A : PMat n) : (berkC L n A).val = berkP n A := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [berkC,berkP,val_bind,val_pure,ih]

lemma berk_cost {N : ℕ} (L) (n) (A : PMat n) (h : n ≤ N) : (berkC L n A).cost ≤ n * levelBill N L := by
  induction n with
  | zero => simp [berkC]
  | succ n ih =>
    simp only [berkC,cost_bind,cost_pure,cost_tick,add_zero,Nat.succ_mul]
    exact Nat.add_le_add (ih _ (by omega)) (by unfold levelBill;gcongr;omega)

/-- One final level for extracting the determinant coefficient and sign. -/
def detC (L : ℕ) (M : PMat n) : Costed Poly := do
  let p ← berkC L n M
  tick (levelBill n L)
  pure (LP.scale ((-1:ℤ)^n) (p.getD 0 []))
def detBill (n L : ℕ) := (n+1)*levelBill n L
@[simp] lemma det_val (L) (M : PMat n) : (detC L M).val = detP M := by
  simp only [detC,val_bind,val_pure,berk_val];rfl
lemma det_cost {M : PMat n} (h : Short s M) :
    (detC (berkW n s n) M).cost ≤ detBill n (berkW n s n) ∧
    Span (berkW n s n) (detC (berkW n s n) M).val := by
  refine ⟨?_,by rw [det_val];exact det_span h⟩
  simp only [detC,detBill,cost_bind,cost_pure,cost_tick,add_zero,Nat.succ_mul]
  exact Nat.add_le_add_right (berk_cost _ n M le_rfl) _

def fromPowers (B K : Mat (m+1)) : PMat (m+1) := table (Matrix.of fun i j =>
  if i = j then LP.add (Exact.mono (m+1) 1) (Exact.mono (m+2) 1)
  else Exact.mono (((m:ℤ)+1+K i j).toNat) (-B i j * parity (K i j)))
@[simp] lemma power_cleared (B : Mat (m+1)) : fromPowers B (power B) = cleared B := by
  rw [fromPowers,table_eq];rfl

def fromSym (B K : Mat n) : Mat n := table (Matrix.of fun i j =>
  if i = j then 2 else -B i j * parity (K i j))
@[simp] lemma power_sym (B : Mat (m+1)) : fromSym B (power B) = sym B := by
  rw [fromSym,table_eq];rfl

def colC (B : Mat (m+1)) (M : PMat (m+1)) (f : Poly) (i r : Fin (m+1)) : Costed SignType := do
  let s := (maxAbs B).size
  let w := laurentW (m+1) s
  let p ← detC w (M.updateRow r (fun j => if i = j then [1] else []))
  queryC (m+1) w (SelC.aS (m+1) s) (bound (m+1) (maxAbs B)) f p

@[simp] lemma col_val (B : Mat (m+1)) (i r : Fin (m+1)) :
    (colC B (cleared B) (Laurent.char B) i r).val = switches B r i := by
  simp only [colC,val_bind,det_val,query_val,switches,switches.collectSigns,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn];simp [i.isLt,signAt,adjP]

def colBill (n s : ℕ) := let w := laurentW n s; detBill n w + exactBill n w (SelC.aS n s)
lemma col_cost (hb : IsSkew B) (co : IsConnected B) (i r) :
    (colC B (cleared B) (Laurent.char B) i r).cost ≤ colBill (m+1) (maxAbs B).size := by
  have e : Short (inputW (m+1) (maxAbs B).size)
      ((cleared B).updateRow r (fun j => if i = j then [1] else [])) := by
    intro a b;rw [updateRow_apply];split_ifs
    · exact Span.one (by unfold inputW;omega)
    · exact Span.nil _
    · exact short_cleared hb co _ _
  simp only [colC,cost_bind,det_val]
  exact Nat.add_le_add (det_cost e).1 (query_cost (det_list hb co) (col_list hb co i r) (l_bound B))

/-- Kahn with the actual cached symmetric matrix, not a call to the
reference `orderP` which would recalculate the cochain. -/
def orderTable (B S : Mat n) (s : Fin n → SignType) : Option (Equiv.Perm (Fin n)) :=
  if ∃ x, s x = 0 then none else
  let edges := fun i j => i ≠ j ∧ E2E.A.sgnOf (s i) * S i j * E2E.A.sgnOf (s j) ≠ B i j
  match kahnK edges n Finset.univ 0 (fun _ => 0) with
  | none => none
  | some key => some (Sel.sortBy fun v => (key v : ℤ))

lemma order_eq (B : Mat (m+1)) (r) : orderTable B (sym B) (switches B r) = orderP B r := by
  simp only [orderTable,orderP,extend];split
  · rfl
  · let s := switches B r
    let ed := fun i j => i ≠ j ∧ E2E.A.sgnOf (s i) * sym B i j * E2E.A.sgnOf (s j) ≠ B i j
    have id : kahnK ed (m+1) Finset.univ 0 (fun _ => 0) = kahnK (precedes B s) (m+1) Finset.univ 0 (fun _ => 0) := rfl
    unfold ed s at id; rw [id]
    cases kahnK (precedes B (switches B r)) (m+1) Finset.univ 0 (fun _ => 0) <;> rfl
end QuiverMutation.Plane.Bit
