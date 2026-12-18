import QuiverMutation.Plane.Free.ScalarMove
import QuiverMutation.Plane.Free.ReductionCost
/-! Sum the scalar bill on the same `Device.go` and well-founded loop.
The reserve travels with a successful output. Failure discards it,
so even an expensive final failed division is charged. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed DyadicDescent
variable {n k : ℕ} {φ : Fin n → ℝ} {δ : ℝ} {b ref : Basis n} {U : Mat n} {e : Device n}
  {s : Stage n}

def crossing (n : ℕ) := (n+1)+(54+5*n)
def sweep (n : ℕ) := (n+1)+(n*n+(2+n*crossing n))
noncomputable def tail (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) : Outcome n → ℕ
  | .more t => balance φ δ k t.cur
  | _ => 0

variable (u : UnitRate e) (md : Model e φ δ)
include u md
lemma walk_pay (le : ∀ i, heights φ ref i ≤ 2^k*δ) (t dir) (l : ℕ)
    (h : Kept U e φ b) (ac : Active φ ref b) :
    let p := e.walk (n+1) U ref t dir l b
    p.cost + reserve φ δ k p.val ≤ l*crossing n + balance φ δ k b := by
  induction l generalizing b with
  | zero => simp [Device.walk,reserve]
  | succ j ih =>
    dsimp only;rw [Device.walk,cost_bind,val_bind,cost_tick,Nat.succ_mul]
    cases nbSlot (b.order.symm t) dir with
    | none => simp [reserve,crossing];omega
    | some z =>
      have pay := cross_pay (U:=U) u md (fun a => (ac.le a).trans (le a)) ref t (b.order z)
      dsimp only at pay
      rw [cost_bind,val_bind]
      cases cr : (e.cross U ref b t (b.order z)).val with
      | none => rw [cr] at pay;simp only [cost_pure,crossing,reserve] at pay ⊢;omega
      | some p =>
        obtain ⟨flag,next⟩ := p
        rw [cr] at pay
        cases flag with
        | true => simp only [cost_pure,crossing,reserve] at pay ⊢;omega
        | false =>
          have good := cross_ok md h ac cr
          have rest := ih good.kept (good.active rfl)
          simp only [reserve,crossing] at pay rest ⊢;omega

lemma sweep_pay (v : Valid U e φ δ k s) (x y) :
    let p := e.sweep (n+1) U s.ref s.cur x y
    p.cost + reserve φ δ k p.val ≤ 2+n*crossing n + balance φ δ k s.cur := by
  dsimp only;rw [Device.sweep,cost_bind,val_bind,small u]
  cases (smallC e.q s.cur (s.cur.contact U x y) x y).val with
  | none => simp [reserve];omega
  | some p =>
    obtain ⟨a,b⟩ := p
    let j := Nat.dist (s.cur.order.symm a).val (s.cur.order.symm b).val
    have jn : j ≤ n := by unfold j Nat.dist;omega
    have cost := walk_pay u md v.small a
      (decide ((s.cur.order.symm a).val < (s.cur.order.symm b).val)) j v.cur v.active
    dsimp only at cost ⊢;have h := Nat.mul_le_mul_right (crossing n) jn;unfold j at h cost;omega

lemma go_pay (v : Valid U e φ δ k s) :
    let p := e.go (n+1) U s
    p.cost + tail φ δ k p.val ≤ sweep n + balance φ δ k s.cur := by
  have sc : (pickC U e.q s.ref s.cur).cost ≤ n*n := by
    simp only [pickC,cost_bind,cost_pure,add_zero]
    apply batch_le;intro i
    simpa only [Nat.mul_one] using batch_le (f:=fun j => e.q (s.ref.X i - s.ref.X j)) (fun _ => (u.q _).le)
  dsimp only;rw [Device.go,cost_bind,val_bind,cost_tick,cost_bind,val_bind]
  cases (pickC U e.q s.ref s.cur).val with
  | none => simp only [cost_pure,tail,sweep];omega
  | some p =>
    obtain ⟨x,y⟩ := p
    have le := sweep_pay u md v x y
    dsimp only at le
    rw [cost_bind,val_bind]
    cases hs : (e.sweep (n+1) U s.ref s.cur x y).val with
    | none => rw [hs] at le;simp only [reserve,cost_pure,tail,sweep] at le ⊢;omega
    | some a => obtain ⟨r,b⟩ := a;rw [hs] at le;simp only [reserve,cost_pure,tail,sweep] at le ⊢;omega

lemma loop_pay (ht : IsUnitri U) (v : Valid U e φ δ k s) (acc : Acc (Follows (e.go (n+1) U)) s) :
    (loop (e.go (n+1) U) s acc).cost ≤ (weight U φ δ k s+1)*sweep n + balance φ δ k s.cur := by
  induction acc with
  | intro s h ih =>
    rw [loop];dsimp only
    have p := go_pay u md v
    dsimp only at p
    rw [Nat.succ_mul]
    split
    · dsimp only;omega
    · dsimp only;omega
    · rename_i t eq
      obtain ⟨inv,lt⟩ := (transition md ht (n+1) k).next v (show Follows (e.go _ U) t s from eq)
      have b := ih t eq inv
      rw [eq] at p
      have := Nat.mul_le_mul_right (sweep n) (show weight U φ δ k t + 1 ≤ weight U φ δ k s from lt)
      simp only [tail] at p;dsimp only;omega

def rateBill (n k : ℕ) :=
  (n+1)+10*n+(spanPoly n k * sweep n + (2*(n*(k+1))+2*(k+1)))+(n+1)

omit md in
lemma init_pay : (initial e).cost ≤ 10*n := by
  have p := batch_le (f:=fun i => e.q (simple i)) (fun _ => (u.q _).le)
  have q := batch_le (f:=fun i => e.mark ((start (raw e.q)).X i)) (fun _ => (u.m _).le)
  simp only [initial,cost_bind,start_val,cost_pure];unfold startC;simp only [cost_bind,cost_pure];omega

theorem rate_cost (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ)
    (hi : (initial e).val.2 = true → ∀ i, heights φ (start e.sg) i ≤ 2^k*δ) :
    (Free.reduceC e (n+1) U ht ok).cost ≤ rateBill n k := by
  have ic := init_pay u
  rw [Free.reduceC,rateBill];dsimp only;split
  · rename_i h
    have z := loop_pay u md ht (initial_valid h (hi h)) (terminates ht ok (n+1) h)
    have l : weight U φ δ k (first e)+1 ≤ spanPoly n k := (weight_lt ..).trans_le (span_le n k)
    have p := Nat.mul_le_mul_right (sweep n) l
    have low := energy_le δ k (heights φ (first e).cur)
    unfold balance at z
    change _ + (initial e).cost + (loop _ (first e) _).cost + _ ≤ _
    omega
  · dsimp only;omega
end QuiverMutation.Plane.Free.Scalar
