import QuiverMutation.TwoPages.Schedule
import QuiverMutation.TwoPages.ProbeCost

/-! Per-trial polynomial accounting on *arbitrary* inputs. Only the checked
coordinate box and polynomial coefficient spans are propagated. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Costed Matrix DyadicDescent
variable {n β J w C : ℕ} {U : Mat n} {b d ref : Basis n} {q : Reader n}

lemma range_cost (r : Room U J w) (h : Affordable q w C) (hb : inBox J b) :
    (inRange q b).cost ≤ n*C := by
  simp only [inRange,cost_bind,cost_pure,add_zero]
  exact batch_le fun i => h.test _ ((room_col r hb i).mono (by unfold probeW;omega))

lemma strict_cost (r : Room U J w) (h : Affordable q w C) (hb : inBox J b)
    (hd : inBox J d) (m : Plane.Move n) : (strictTests q b d m).cost ≤ 4*C := by
  obtain ⟨x,y,act⟩ := m
  have h1 := (raw_pair r hb h.sign y x).1
  obtain ⟨h2,h3⟩ := guard_pair r h.sign hb hd y
  have h4 := h.test _ (((room_col r hb y).sub (room_col r hb x)).mono (by unfold probeW;omega))
  cases act <;> simp only [strictTests,cost_bind,cost_pure] <;> omega

lemma passed_cost (r : Room U J w) (h : Affordable q w C) (hb : inBox J b)
    (hd : inBox J d) (m : Plane.Move n) : (passed U q b d m).cost ≤ n*C+4*C := by
  rw [passed,cost_bind];apply Nat.add_le_add (range_cost r h hd)
  split
  · exact Nat.zero_le _
  · simpa only [cost_bind,cost_pure,add_zero] using strict_cost r h hb hd m

/-- Charge the entire computation; require `I` only on success. -/
structure Paid {α : Type} (x : Costed (Option α)) (B : ℕ) (I : α → Prop) : Prop where
  bill : x.cost ≤ B
  keeps : ∀ a, x.val = some a → I a

namespace Paid
variable {α γ : Type} {x : Costed (Option α)} {f : α → Costed (Option γ)}
  {I : α → Prop} {K : γ → Prop} {D E : ℕ}
lemma fail : Paid (pure none) D I := ⟨Nat.zero_le _,by simp⟩
lemma done {a : α} (h : I a) : Paid (pure (some a)) D I := ⟨Nat.zero_le _,by simpa⟩
lemma mono (h : Paid x D I) (b : D ≤ E) : Paid x E I := ⟨h.bill.trans b,h.keeps⟩
lemma bind {a : Costed α} {g : α → Costed (Option γ)} (ha : a.cost ≤ D) (h : Paid (g a.val) E K) :
    Paid (a >>= g) (D+E) K := ⟨Nat.add_le_add ha h.bill,h.keeps⟩
lemma chain (h : Paid x D I) (hf : ∀ a, I a → Paid (f a) E K) : Paid (follow x f) (D+E) K := by
  unfold follow;apply Paid.bind h.bill
  cases he : x.val with
  | none => exact fail
  | some a => exact hf a (h.keeps a he)
end Paid

def crossingBill (w n C : ℕ) := (w+w+8)*C + ((n*C+4*C) + 5*(n*C))

theorem crossing_paid (r : Room U J w) (h : Affordable q w C) (hr : inBox J ref) (hb : inBox J b)
    (t z : Fin n) : Paid (crossing U q J ref b t z) (crossingBill w n C) (fun p => inBox J p.2) := by
  unfold crossing crossingBill
  apply Paid.bind (move_cost r h.sign hb t z)
  cases a : (moveC q.sign b (b.contact U t z) t z J).val with
  | none => exact .fail
  | some m =>
    dsimp only
    cases e : Plane.step U b m with
    | none => exact .fail
    | some d =>
      have _width := proposal r hb (move_size r.pos a) e
      simp only [store_eq];split
      · rename_i hd
        apply Paid.bind (passed_cost r h hb hd m)
        constructor
        · simp only [cost_bind,cost_pure,add_zero];exact tests_cost r h.sign hr hb hd
        · intro p hp
          simp only [val_bind,val_pure] at hp
          split at hp
          · obtain ⟨flag,_,ep⟩ := Option.map_eq_some_iff.mp hp
            cases ep;exact hd
          · cases hp
      · exact .fail

lemma travel_paid (D : ℕ) (r : Room U J w) (h : Affordable q w C) (hr : inBox J ref)
    (t : Fin n) (dir : Bool) (k : ℕ) (hb : inBox J b) :
    Paid (travelC D U q J ref t dir k b) (k*(D+crossingBill w n C)) (fun p => inBox J p.2) := by
  induction k generalizing b with
  | zero => exact .done hb
  | succ k ih =>
    rw [travelC,Nat.succ_mul,add_comm,add_assoc]
    apply Paid.bind (le_refl (tick D).cost)
    cases hi : nbSlot (b.order.symm t) dir with
    | none => exact .fail
    | some i =>
      apply (crossing_paid r h hr hb t (b.order i)).chain
      intro p hp;split
      · exact .done hp
      · exact ih hp

lemma sweep_paid (D : ℕ) (r : Room U J w) (h : Affordable q w C) (hr : inBox J ref)
    (hb : inBox J b) (x y : Fin n) :
    Paid (sweep D U q J ref b x y) (2*C+n*(D+crossingBill w n C)) (fun p => inBox J p.2) := by
  unfold sweep follow
  apply Paid.bind (small_cost r hb h.sign (b.contact U x y) x y)
  cases (smallC q.sign b (b.contact U x y) x y).val with
  | none => exact .fail
  | some p =>
    have le : Nat.dist (b.order.symm p.1).val (b.order.symm p.2).val ≤ n := by unfold Nat.dist;omega
    exact (travel_paid D r h hr p.1 _ _ hb).mono (Nat.mul_le_mul_right _ le)

def roundBill (D w n C : ℕ) := D + n*(n*C) + (2*C+n*(D+crossingBill w n C))

lemma round_paid (D : ℕ) (r : Room U J w) (h : Affordable q w C) (hr : inBox J ref)
    (k : ℕ) (hb : inBox J b) :
    Paid (roundC D U q J ref k b) (k*roundBill D w n C) (fun v => inBox J v.basis) := by
  induction k generalizing b with
  | zero => exact .fail
  | succ k ih =>
    rw [roundC,Nat.succ_mul,add_comm,roundBill,add_assoc,add_assoc]
    apply Paid.bind (le_refl (tick D).cost)
    apply Paid.bind (pick_cost r h.sign hr b)
    cases (pickC U q.sign ref b).val with
    | none => exact .done hb
    | some pair =>
      obtain ⟨x,y⟩ := pair
      apply (sweep_paid D r h hr hb x y).chain
      intro p hp;split
      · exact .done hp
      · exact ih hp

lemma epochs_paid (D : ℕ) (r : Room U J w) (h : Affordable q w C) (k : ℕ) (hb : inBox J b) :
    Paid (epochs D U q J k b) (k*((n*(n-1)/2+1)*roundBill D w n C)) (fun d => inBox J d) := by
  induction k generalizing b with
  | zero => exact .fail
  | succ k ih =>
    rw [epochs,Nat.succ_mul,add_comm (k*_)]
    apply (round_paid D r h hb _ hb).chain
    rintro (d|d) hd
    · exact .done hd
    · exact ih hd

def recoveryBill (n s : ℕ) :=
  let D := scratch n s
  let C := probeBill n s
  D + (n*C + (n*C + ((1+n*(boxExp n s+1))*((n*n+1)*roundBill D (work n s) n C)+D)))

theorem recover_cost (r : Room U (box n β) (work n β.size))
    (h : Affordable q (work n β.size) (probeBill n β.size)) :
    (recover (scratch n β.size) U q β).cost ≤ recoveryBill n β.size := by
  have hb := start_box r (raw q.sign)
  simp only [recoveryBill,recover,cost_bind,cost_tick,start_val]
  apply Nat.add_le_add_left
  apply Nat.add_le_add (start_cost h.sign)
  apply Nat.add_le_add (range_cost r h hb)
  split
  · simp only [cost_bind,cost_tick]
    apply Nat.add_le_add
    · apply (epochs_paid _ r h _ hb).bill.trans
      have le : n*(n-1)/2 ≤ n*n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
      gcongr
    · split <;> simp
  · exact Nat.zero_le _
end QuiverMutation.TwoPages
