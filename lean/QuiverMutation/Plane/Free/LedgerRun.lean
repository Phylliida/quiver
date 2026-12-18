import QuiverMutation.Plane.Free.LedgerFrame
/-! Charge only misses of a proposed implementation of the comparison primitive.
This is a second traversal in the proof; there is no fallback computation. -/
namespace QuiverMutation.Plane.Free.Ledger
open Bit Costed DyadicDescent
variable {n k t : ℕ} {δ : ℝ} {φ : Fin n → ℝ} {b ref : Basis n}
    {e : Device n} {U : Mat n} {s : Stage n}
variable (z : Fees U e k (width n k) 0) (lim : Limit e φ δ k)
include z lim
lemma walk (h : Kept U e φ b) (ac : Active φ ref b) (r : Wide (width n k) ref)
    (x dir) (l : ℕ) (a : Account φ δ k t b) (time : t+l ≤ clock n k) :
    let p := e.walk 0 U ref x dir l b
    p.cost = 0 ∧ ∀ flag d, p.val = some (flag,d) → ∃ i, Account φ δ k i d ∧ i ≤ t+l := by
  induction l generalizing t b with
  | zero =>
    refine ⟨by simp [Device.walk],?_⟩
    intro flag d eq;change some (false,b) = some (flag,d) at eq;cases eq;exact ⟨_,a,by omega⟩
  | succ l ih =>
    dsimp only;rw [Device.walk];simp only [cost_bind,cost_tick,zero_add,val_bind]
    cases nbSlot (b.order.symm x) dir with
    | none => simp
    | some j =>
      have pay := (z.cross_pay lim h a.hi (a.wide lim.pos (by omega)) le_rfl r x (b.order j)).1
      simp only [perCross,Nat.mul_zero,Nat.zero_add,Nat.le_zero] at pay
      rw [cost_bind,val_bind,pay,zero_add]
      cases cr : (e.cross U ref b x (b.order j)).val with
      | none => simp
      | some step =>
        obtain ⟨f,d⟩ := step
        have next := a.next lim h (by omega) cr
        cases f with
        | true =>
          refine ⟨rfl,?_⟩;intro fl c eq
          change some (true,d) = some (fl,c) at eq;cases eq;exact ⟨_,next,by omega⟩
        | false =>
          have g := cross_ok lim.toModel h ac cr
          obtain ⟨cnt,out⟩ := ih g.kept (g.active rfl) next (by omega)
          refine ⟨cnt,?_⟩;intro f c eq
          obtain ⟨m,ok,le⟩ := out f c eq
          exact ⟨m,ok,by omega⟩

def State (U : Mat n) (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (s : Stage n) :=
  Valid U e φ δ k s ∧ Wide (width n k) s.ref ∧ ∃ t, Account φ δ k t s.cur ∧
    t+(weight U φ δ k s + 1)*n ≤ clock n k

lemma advance (hs : State U e φ δ k s) :
    (e.go 0 U s).cost = 0 ∧ ∀ d, Follows (e.go 0 U) d s → ∃ t, Account φ δ k t d.cur ∧
      Wide (width n k) d.ref ∧ t+weight U φ δ k s*n ≤ clock n k := by
  obtain ⟨v,r,t,a,time⟩ := hs
  rw [Nat.succ_mul] at time
  have ps := pick_cost z.room z.cheap (inbox r) s.cur
  simp only [Nat.mul_zero,Nat.le_zero] at ps
  simp only [Follows,Device.go,cost_bind,val_bind,cost_tick,ps,zero_add]
  cases (pickC U e.q s.ref s.cur).val with
  | none => simp
  | some xy =>
    obtain ⟨x,y⟩ := xy
    have sp := small_cost z.room (inbox (a.wide lim.pos (by omega))) z.cheap (s.cur.contact U x y) x y
    simp only [Nat.mul_zero,Nat.le_zero] at sp
    simp only [Device.sweep,cost_bind,val_bind,sp,zero_add]
    cases (smallC e.q s.cur (s.cur.contact U x y) x y).val with
    | none => simp
    | some p =>
      obtain ⟨u,w⟩ := p
      let j := Nat.dist (s.cur.order.symm u).val (s.cur.order.symm w).val
      have le : j ≤ n := by unfold j Nat.dist;omega
      obtain ⟨cnt,post⟩ := walk z lim v.cur v.active r u
        (decide ((s.cur.order.symm u).val < (s.cur.order.symm w).val)) j a (by omega)
      unfold j at cnt post
      dsimp only
      rw [cnt,zero_add]
      split
      · simp
      · rename_i f d eq
        obtain ⟨l,ac,lo⟩ := post f d eq
        change l ≤ t+j at lo
        refine ⟨rfl,?_⟩;intro b hb;change Outcome.more _ = Outcome.more _ at hb;cases hb
        refine ⟨l,ac,?_,by omega⟩
        dsimp only;split;exact ac.wide lim.pos (by omega);exact r

lemma dec (ht : IsUnitri U) : Descent (e.go 0 U) (State U e φ δ k) (weight U φ δ k) := by
  constructor;intro s d hs eq
  obtain ⟨v,lt⟩ := (transition lim.toModel ht 0 k).next hs.1 eq
  obtain ⟨t,h,r,le⟩ := (advance z lim hs).2 d eq
  exact ⟨⟨v,r,t,h,(Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _).trans le⟩,lt⟩

lemma loop_zero (ht : IsUnitri U) (h : (initial e).val.2 = true) (acc : Acc (Follows (e.go 0 U)) (first e)) :
    (loop (e.go 0 U) (first e) acc).cost = 0 := by
  have it : Account φ δ k 1 (first e).cur := by simpa [first] using init lim
  have state : State U e φ δ k (first e) := by
    refine ⟨initial_valid h lim.start, it.wide lim.pos (by unfold clock;omega),1,it,?_⟩
    have w := Nat.mul_le_mul_right n ((weight_lt U φ δ k (first e)).trans_le (span_le n k))
    unfold clock;rw [add_comm 1];exact Nat.add_le_add_right w _
  have c := (dec z lim ht).cost (C:=0) (fun _ u => (advance z lim u).1.le) state acc
  simpa using c
end QuiverMutation.Plane.Free.Ledger
