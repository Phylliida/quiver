import QuiverMutation.Plane.Free.SharpBisection
import QuiverMutation.Plane.Free.Interpolate
/-! # Switches from integer samples
The shifted determinant may have degree larger than n on a NO instance.
Test that tail *before* any Taylor shifts, not after simplification by an
assumed transported order. Keep the cofactor lengths exactly as computed. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Exact Dyadic Laurent Costed
variable {n m : ℕ} {B : Mat (m+1)}

/-- A table block of the scalar machine (random access, rational arithmetic).
Each of ≤d+1 integer samples uses ≤n²*l Horner terms and n layers
of ≤n Krylov matvecs and ≤(n+2)² coefficient operations. Interpolation
has ≤(d+1) basis lists formed by ≤(d+1) linear multiplications each;
intermediate list length ≤ 2(d+1)+1. The length interpreter computes ≤n
moments by ≤n matvecs at each of n levels. -/
def detBill (n d : ℕ) := 128*((d+1)*((n+2)^4+n*n*entryLen n)+(d+2)^3+(n+2)^5)

def reconstruct (A : PMat n) : Costed Poly := do
  tick (detBill n (padding A))
  pure (rebuild A)
@[simp] lemma reconstruct_val (A : PMat n) : (reconstruct A).val = detP A := by
  rw [reconstruct,val_bind,val_pure,rebuild_eq]
lemma reconstruct_le (A : PMat n) (h : (detP A).length ≤ detLen n) :
    (reconstruct A).cost ≤ detBill n (detLen n) := by
  rw [reconstruct,cost_bind,cost_tick,cost_pure,add_zero,padding_spec];unfold detBill;gcongr

def shortTail (n : ℕ) (f : Poly) := matchesP f (f.take (n+1))
lemma match_coeff {p q : Poly} (h : matchesP p q = true) (i : ℕ) : p.getD i 0 = q.getD i 0 := by
  by_cases hi : i < max p.length q.length
  · exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default q _ (by omega)]
lemma trim_real {p : Poly} (h : shortTail n p) : realPoly (p.take (n+1)) = realPoly p := by
  ext i;rw [realPoly,realPoly,Polynomial.coeff_map,Polynomial.coeff_map,LP.coeff_toPoly,
    LP.coeff_toPoly,match_coeff (show matchesP p _ = true from h) i]
lemma short_of_match {f g : Poly} (h : matchesP f g) (l : g.length ≤ n+1) : shortTail n f := by
  apply List.all_eq_true.mpr;intro i hi;rw [beq_iff_eq]
  have eq := match_coeff h i
  by_cases e : i < n+1
  · simp [List.getD_eq_getElem?_getD,e]
  rw [eq,List.getD_eq_default g _ (by omega),List.getD_eq_default _ _ (by simp;omega)]
lemma impossible (mtr : Meter) (X : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) {f : Poly}
    (bad : ¬ shortTail n f) : (Free.trial mtr X o a f).val = false := by
  rw [trial_eq,scan,val_bind,val_bind]
  have z : (gate mtr (prepare mtr (companionAt X o)).val a f).val = none := by
    rw [gate];dsimp only;split
    · rename_i ok;exfalso;apply bad;apply short_of_match ok.1
      rw [(prepare mtr _).val.eq];exact (LinAlg.berk_length _).le
    · rfl
  rw [z];rfl

lemma radius_bound (B : Mat n) : bound n (maxAbs B) ≤ 2^lengthD n (maxAbs B).size := by
  let b := maxAbs B
  have p : 1+b ≤ 2^b.size := by have := Nat.lt_size_self b;omega
  have z := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=n)).le (Nat.pow_le_pow_left p n)
  rw [←pow_mul,←pow_add,show n+b.size*n=n*(b.size+1) by ring] at z
  change n*(1+b)^n+1 ≤ 2^(n*(b.size+1)+2)
  rw [pow_add];have := Nat.one_le_pow (n*(b.size+1)) 2 (by decide);omega

def switchesC (B : Mat n) (P : PMat n) (f : Poly) (r i : Fin n) : Costed SignType := do
  let p ← reconstruct (P.updateRow r (fun j => if i = j then [1] else []))
  let S := bound n (maxAbs B)
  query n S (taylor n (f.take (n+1))) 0 S p
lemma switches_eq (B : Mat (m+1)) (r i : Fin (m+1)) (h : shortTail (m+1) (Laurent.char B)) :
    (switchesC B (cleared B) (Laurent.char B) r i).val = switches B r i := by
  rw [switchesC,val_bind,reconstruct_val,taylor_congr _ (trim_real h),sign_value]
  simp only [switches,switches.collectSigns,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt,signAt,adjP]

def costColumn (n s : ℕ) := detBill n (detLen n) +
    queryBill n (detLen n) (depth n (laurentW n s) (detLen n) (lengthD n s))
lemma switches_bound (hb : IsSkew B) (co : IsConnected B) (r i : Fin (m+1)) (f : Poly) :
    (switchesC B (cleared B) f r i).cost ≤ costColumn (m+1) (maxAbs B).size := by
  rw [switchesC,cost_bind,reconstruct_val]
  exact Nat.add_le_add (reconstruct_le _ (adj_len hb co i r))
    (query_cost _ _ _ (col_list hb co i r).mag (adj_len hb co i r) (radius_bound _))

/-- Dense cochain to order. Includes the Kahn extension, scans and the
one-time construction of the cleared matrix. -/
def overhead (n : ℕ) := 128*(n+3)^5
def selectBill (n s : ℕ) := overhead n + (detBill n (detLen n) + n * costColumn n s)
def choose (B K G : Mat (m+1)) (r : Fin (m+1)) :
    Costed (Poly × Option (Equiv.Perm (Fin (m+1)))) := do
  tick (overhead (m+1))
  let P := fromPowers B K
  let full ← reconstruct P
  let f := full.drop ((m+1)*(m+1))
  if shortTail (m+1) f then do
    let sg ← batch (switchesC B P f r)
    pure (f,orderTable B G sg)
  else pure (f,none)

theorem choose_eq (B : Mat (m+1)) (r) :
    (choose B (power B) (sym B) r).val =
      (Laurent.char B, if shortTail (m+1) (Laurent.char B) then orderP B r else none) := by
  simp only [choose,val_bind,power_cleared,reconstruct_val,←show Laurent.char B = (detP (cleared B)).drop ((m+1)*(m+1)) from rfl]
  by_cases h : shortTail (m+1) (Laurent.char B)
  · simp only [if_pos h,val_bind,val_pure,batch_val,switches_eq B r _ h,order_eq]
  simp [h]

theorem choose_cost (hb : IsSkew B) (co : IsConnected B) (r) :
    (choose B (power B) (sym B) r).cost ≤ selectBill (m+1) (maxAbs B).size := by
  simp only [choose,cost_bind,cost_tick,power_cleared,reconstruct_val,selectBill]
  apply Nat.add_le_add_left;apply Nat.add_le_add (reconstruct_le _ (det_len (cleared_len hb co)))
  split
  · rw [cost_bind,cost_pure,add_zero];exact batch_le (fun i => switches_bound hb co r i _)
  · exact Nat.zero_le _
end QuiverMutation.Plane.Free.Arithmetic
