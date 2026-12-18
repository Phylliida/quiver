import QuiverMutation.Plane.Free.Growth
/-! # The coordinate account. The weight decreases by at least one,
so even the final rejected sweep has a full block of n crossings reserved. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed
variable {n k w C d D : ℕ} {U : Mat n} {e : Device n} {φ : Fin n → ℝ} {δ : ℝ}
  {b ref : Basis n} {s t : Stage n}

def spanPoly (n k : ℕ) := (1+n*(k+1))*(n*n+1)
lemma span_le (n k : ℕ) : spanCount n k ≤ spanPoly n k := by
  unfold spanCount spanPoly slots
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))))

def StageOK (U : Mat n) (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (k w : ℕ) (s : Stage n) :=
  Valid U e φ δ k s ∧ ∃ d, Wide d s.cur ∧ Wide d s.ref ∧
    d + (weight U φ δ k s + 1)*(n*(k+4)) ≤ w

def perGo (D n k C : ℕ) := D + (n*(n*C) + (2*C+n*(D+perCross n k C)))

namespace Fees
variable (f : Fees U e k w C) (lim : Limit e φ δ k)
include f lim
lemma sweep_pay (v : Valid U e φ δ k s) (u : Wide d s.cur) (r : Wide d s.ref)
    (dw : d+n*(k+4) ≤ w) (x y) :
    (e.sweep D U s.ref s.cur x y).cost ≤ 2*C+n*(D+perCross n k C) ∧
    ∀ flag b, (e.sweep D U s.ref s.cur x y).val = some (flag,b) → Wide (d+n*(k+4)) b := by
  have wd : d ≤ w := by omega
  have lo := small_cost f.room (inbox (enlarge u wd)) f.cheap (s.cur.contact U x y) x y
  rw [Device.sweep,cost_bind,val_bind]
  cases (smallC e.q s.cur (s.cur.contact U x y) x y).val with
  | none => simp;omega
  | some p =>
    obtain ⟨a,b⟩ := p
    let j := Nat.dist (s.cur.order.symm a).val (s.cur.order.symm b).val
    have jn : j ≤ n := by unfold j Nat.dist;omega
    have wle := Nat.add_le_add_left (Nat.mul_le_mul_right (k+4) jn) d
    obtain ⟨pay,next⟩ := f.walk_pay (D:=D) lim s.ref (enlarge r wd) v.small a
      (decide ((s.cur.order.symm a).val < (s.cur.order.symm b).val)) j d s.cur v.cur v.active u (wle.trans dw)
    exact ⟨Nat.add_le_add lo (pay.trans (Nat.mul_le_mul_right _ jn)),fun a b eq => enlarge (next a b eq) wle⟩

lemma go_pay (ok : StageOK U e φ δ k w s) :
    (e.go D U s).cost ≤ perGo D n k C ∧
    ∀ t, Follows (e.go D U) t s → ∃ d, Wide d t.cur ∧ Wide d t.ref ∧
      d + weight U φ δ k s * (n*(k+4)) ≤ w := by
  obtain ⟨v,d,u,r,dw⟩ := ok
  rw [Nat.succ_mul] at dw
  have p := pick_cost f.room f.cheap (inbox (enlarge r (show d ≤ w by omega))) s.cur
  simp only [Follows,Device.go,cost_bind,val_bind,cost_tick,perGo]
  cases (pickC U e.q s.ref s.cur).val with
  | none => simp;omega
  | some xy =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨le,more⟩ := f.sweep_pay (D:=D) lim v u r (by omega) x y
    rw [cost_bind,val_bind]
    cases h : (e.sweep D U s.ref s.cur x y).val with
    | none => simp;omega
    | some q =>
      obtain ⟨flag,b⟩ := q
      refine ⟨by simp;omega,?_⟩
      intro t ht
      change Outcome.more _ = _ at ht
      cases ht
      exact ⟨d+n*(k+4),more flag b h,by dsimp;split; exact more flag b h;exact enlarge r (by omega),by omega⟩

lemma descent (D : ℕ) (ht : IsUnitri U) :
    Descent (e.go D U) (StageOK U e φ δ k w) (weight U φ δ k) := by
  constructor;intro s t ok next
  obtain ⟨v,lt⟩ := (transition lim.toModel ht D k).next ok.1 next
  obtain ⟨d,u,r,le⟩ := (f.go_pay lim ok).2 t next
  exact ⟨⟨v,d,u,r,(Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _).trans le⟩,lt⟩

omit lim in
lemma init_cost : (initial e).cost ≤ n*C + n*(9*C) := by
  rw [initial,cost_bind,start_val];simp only [cost_bind,cost_pure,add_zero]
  have b := room_col f.room (start_box f.room e.sg)
  exact Nat.add_le_add (start_cost f.cheap) (batch_le fun i => f.check _ ((b i).mono (by omega)))

def descentBill (D n k C : ℕ) := D+(n*C+n*(9*C))+spanPoly n k * perGo D n k C+D

theorem cost (D : ℕ) (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ)
    (room : spanPoly n k * (n*(k+4)) ≤ w) :
    (Free.reduceC e D U ht ok).cost ≤ descentBill D n k C := by
  rw [Free.reduceC,descentBill];dsimp only;split
  · rename_i h
    have wide : Wide 0 (start e.sg) := by
      intro i j;have := (show ∀ i j, |(start e.sg).X i j| ≤ (1:ℤ) by
        intro i j;simp only [start,orient,Pi.smul_apply,smul_eq_mul,abs_mul,simple,Pi.single_apply]
        split_ifs <;> norm_num) i j
      simpa [near]
    have state : StageOK U e φ δ k w (first e) := by
      refine ⟨initial_valid h lim.start,0,by simpa [first],by simpa [first],?_⟩
      rw [zero_add]
      exact (Nat.mul_le_mul_right _ ((weight_lt U φ δ k (first e)).trans_le (span_le n k))).trans room
    have b := (f.descent lim D ht).cost (fun s h => (f.go_pay lim h).1) state (terminates ht ok D h)
    have le : weight U φ δ k (first e) + 1 ≤ spanPoly n k := (weight_lt ..).trans_le (span_le n k)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left f.init_cost _)
      (b.trans (Nat.mul_le_mul_right _ le))) _
  · dsimp only;have := f.init_cost;omega
end Fees
end QuiverMutation.Plane.Free
