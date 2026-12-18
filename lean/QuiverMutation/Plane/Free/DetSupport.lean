import QuiverMutation.Plane.Bit.LaurentSize
/-! Keep polynomial lengths separate from coefficient sizes. The kth
Berkowitz coefficient at rank n uses ≤ (n-k+1) times the input length,
including the zero padding due to multiplying a list by the empty list. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Laurent Dyadic Exact
variable {n m l : ℕ}
lemma list_len {α : Type} (L : List α) (f : α → Poly) (h : ∀ i ∈ L, (f i).length ≤ l) :
    ((L.map f).foldr LP.add []).length ≤ l := by
  induction L with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.foldr_cons,length_add]
    exact max_le (h _ (by simp)) (ih fun j a => h _ (by simp [a]))
lemma sum_len {f : Fin n → Poly} (h : ∀ i, (f i).length ≤ l) : (sumF f).length ≤ l := by
  unfold sumF;rw [←List.foldr_map];exact list_len _ f fun i _ => h i
lemma moments {M : PMat n} (ok : ∀ i j, (M i j).length ≤ l) {r v : Fin n → Poly}
    (hr : ∀ i, (r i).length ≤ l) (hv : ∀ i, (v i).length ≤ l) (j : ℕ) :
    (pmoment M r v j).length ≤ (j+2)*l := by
  have it (i) : (iterateV M v j i).length ≤ (j+1)*l := by
    induction j generalizing i with
    | zero => simpa [iterateV] using hv i
    | succ j ih =>
      rw [iterateV,timesV,collect_eq]
      apply sum_len;intro p;apply (length_mul ..).trans
      exact (Nat.add_le_add (ok i p) (ih p)).trans (by rw [Nat.succ_mul (j+1) l];omega)
  unfold pmoment;apply sum_len;intro i;apply (length_mul ..).trans
  exact (Nat.add_le_add (hr i) (it i)).trans (by rw [show j+2=j+1+1 by omega,Nat.succ_mul (j+1)];omega)

lemma support {A : PMat n} (lp : 1 ≤ l) (ok : ∀ i j, (A i j).length ≤ l) (k : ℕ) :
    ((berkP n A).getD k []).length ≤ (n-k+1)*l := by
  induction n generalizing k with
  | zero => cases k <;> simp [berkP,List.getD_eq_getElem?_getD,lp]
  | succ n ih =>
    rw [berkP];by_cases hk : k < n+2
    · rw [LinAlg.getD_range_map _ _ _ _ hk,length_add,length_scale,length_add]
      let M := A.submatrix Fin.succ Fin.succ
      have hm (i j) : (M i j).length ≤ l := ok i.succ j.succ
      have prev := ih hm
      refine max_le ?_ (max_le ?_ ?_)
      · cases k with
        | zero => simp
        | succ k => rw [List.getD_cons_succ,Nat.succ_sub_succ_eq_sub];exact prev _
      · apply (length_mul ..).trans
        rcases lt_or_eq_of_le (show k ≤ n+1 by omega) with h|e
        · apply (Nat.add_le_add (ok 0 0) (prev k)).trans
          rw [show n+1-k=n-k+1 by omega,Nat.succ_mul (n-k+1),add_comm]
        · have length : (berkP n M).length = n+1 := by cases n <;> simp [berkP]
          change (A 0 0).length + ((berkP n M).getD k []).length ≤ _
          rw [List.getD_eq_default _ _ (by simp [length];omega),e,Nat.sub_self]
          simpa using ok 0 0
      · unfold Laurent.psum;apply list_len;intro i hi;rw [List.mem_range] at hi
        apply (length_mul ..).trans
        apply (Nat.add_le_add (prev (i+k+1)) (moments hm (fun j => ok 0 j.succ) (fun j => ok j.succ 0) i)).trans
        rw [←Nat.add_mul,show n-(i+k+1)+1+(i+2)=n+1-k+1 by omega]
    · rw [List.getD_eq_default _ _ (by simp;omega)];simp

def entryLen (n : ℕ) := 2*n+4
def detLen (n : ℕ) := (n+1)*entryLen n
lemma det_len {A : PMat n} (h : ∀ i j, (A i j).length ≤ entryLen n) : (detP A).length ≤ detLen n := by
  rw [detP,length_scale];exact support (show 1 ≤ entryLen n by unfold entryLen;omega) h 0

variable {B : Mat (m+1)}
lemma cleared_len (hb : IsSkew B) (co : IsConnected B) (i j : Fin (m+1)) :
    ((cleared B) i j).length ≤ entryLen (m+1) := by
  rw [cleared,Matrix.of_apply];split
  · rw [length_add,length_mono,length_mono];unfold entryLen;omega
  · have le : power B i j ≤ (m:ℤ)+1 := by
      unfold power;by_cases z : B i j = 0
      · simp [coeff,z];omega
      · have h := (abs_le.mp (coeff_bound hb co z)).2;split <;> omega
    rw [length_mono];unfold entryLen;omega
lemma adj_len (hb : IsSkew B) (co : IsConnected B) (i j : Fin (m+1)) :
    (adjP (cleared B) i j).length ≤ detLen (m+1) := by
  apply det_len;intro a b;rw [updateRow_apply];split
  · split <;> simp [entryLen]
  · exact cleared_len hb co a b
end QuiverMutation.Plane.Free.Arithmetic
