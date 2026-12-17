import QuiverMutation.TwoPages.Crossing

/-! The strict scheduler. At each level the proof forgets the extra tests
and compares successes with the schedule verified by the barrier lemma. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Costed Matrix DyadicDescent ST
variable {n β : ℕ} {U : Mat n} {q : Reader n} {b ref : Basis n} {t : Fin n}

/-- Stop the trial immediately on failure. -/
def follow {α γ : Type} (a : Costed (Option α)) (f : α → Costed (Option γ)) : Costed (Option γ) := do
  match ← a with
  | none => pure none
  | some v => f v

lemma follow_val {α γ : Type} (a : Costed (Option α)) (f : α → Costed (Option γ)) :
    (follow a f).val = a.val.bind fun x => (f x).val := by
  rw [follow,val_bind];cases a.val <;> rfl

def travelC (D : ℕ) (U : Mat n) (q : Reader n) (J : ℕ) (ref : Basis n) (t : Fin n) (right : Bool) :
    ℕ → Basis n → Costed (Option (Bool × Basis n))
  | 0, b => pure (some (false,b))
  | k+1,b => do
    tick D
    match nbSlot (b.order.symm t) right with
    | none => pure none
    | some i => follow (crossing U q J ref b t (b.order i)) fun p =>
      if p.1 then pure (some p) else travelC D U q J ref t right k p.2

def sweep (D : ℕ) (U : Mat n) (q : Reader n) (J : ℕ) (ref b : Basis n) (x y : Fin n) :=
  follow (smallC q.sign b (b.contact U x y) x y) fun p =>
    let i := (b.order.symm p.1).val
    let j := (b.order.symm p.2).val
    travelC D U q J ref p.1 (decide (i<j)) (Nat.dist i j) b

def roundC (D : ℕ) (U : Mat n) (q : Reader n) (J : ℕ) (ref : Basis n) :
    ℕ → Basis n → Costed (Option (Result n))
  | 0, _ => pure none
  | k+1,b => do
    tick D
    match ← pickC U q.sign ref b with
    | none => pure (some (.done b))
    | some (x,y) => follow (sweep D U q J ref b x y) fun p =>
      if p.1 then pure (some (.restart p.2)) else roundC D U q J ref k p.2

def epochs (D : ℕ) (U : Mat n) (q : Reader n) (J : ℕ) : ℕ → Basis n → Costed (Option (Basis n))
  | 0, _ => pure none
  | k+1, b => follow (roundC D U q J b (n*(n-1)/2+1) b) fun res =>
    match res with
    | .done d => pure (some d)
    | .restart d => epochs D U q J k d

/-- Signed coordinate basis, magnitudes checked from the start. -/
def recover (D : ℕ) (U : Mat n) (q : Reader n) (β : ℕ) : Costed (Option (Mat n)) := do
  tick D
  let b ← startC q.sign
  if ← inRange q b then do
    let out ← epochs D U q (box n β) (1+n*(boxExp n β.size+1)) b
    tick D
    match out with
    | none => pure none
    | some d => pure (if ∀ i j, i ≠ j → d.contact U i j ≤ 0 then some (gramM U d.slots) else none)
  else pure none

lemma travel_sim (D : ℕ) (dir : Bool) (k : ℕ) :
    Follows (Live U β q b) (fun p => Live U β q p.2)
      (travelC D U q (box n β) ref t dir k b).val
      (walkC D U q.sign (box n β) ref t dir k b).val := by
  induction k generalizing b with
  | zero => exact .done id
  | succ k ih =>
    rw [travelC,walkC,val_bind,val_bind]
    cases h : nbSlot (b.order.symm t) dir with
    | none => exact .fail
    | some i =>
      dsimp only
      rw [follow_val,val_bind]
      have H := crossing_sim (q := q) (U := U) (β := β) (ref := ref) (adj_nb h)
      let g := fun p : Bool × Basis n => if p.1 then some p else
        (walkC D U q.sign (box n β) ref t dir k p.2).val
      generalize (attempt U q.sign (box n β) ref b t (b.order i)).val = prev at H ⊢
      suffices Follows (Live U β q b) (fun p => Live U β q p.2)
          ((crossing U q (box n β) ref b t (b.order i)).val.bind fun p =>
            (if p.1 then pure (some p) else travelC D U q (box n β) ref t dir k p.2).val)
          (prev.bind g) by
        rcases prev with _|⟨flag,d⟩; exact this
        cases flag <;> exact this
      apply H.bind
      rintro ⟨flag,d⟩;cases flag
      · exact ih
      · exact .done id

lemma sweep_sim (D : ℕ) (x y) :
    Follows (Live U β q b) (fun p => Live U β q p.2)
      (sweep D U q (box n β) ref b x y).val (sweepC D U q.sign (box n β) ref b x y).val := by
  rw [sweep,follow_val,sweepC,val_bind]
  cases (smallC q.sign b (b.contact U x y) x y).val with
  | none => exact .fail
  | some p => obtain ⟨t,g⟩ := p;exact travel_sim _ _ _

lemma round_sim (D k : ℕ) :
    Follows (Live U β q b) (fun y => Live U β q y.basis)
      (roundC D U q (box n β) ref k b).val (epochC D U q.sign (box n β) ref k b).val := by
  induction k generalizing b with
  | zero => exact .fail
  | succ k ih =>
    simp only [roundC,epochC,val_bind]
    cases (pickC U q.sign ref b).val with
    | none => exact .done id
    | some pair =>
      obtain ⟨x,y⟩ := pair
      dsimp only
      rw [follow_val,val_bind]
      let g := fun p : Bool × Basis n => if p.1 then some (Result.restart p.2) else
        (epochC D U q.sign (box n β) ref k p.2).val
      have H := sweep_sim (U:=U) (β:=β) (q:=q) (b:=b) (ref:=ref) D x y
      generalize (sweepC D U q.sign (box n β) ref b x y).val = prev at H ⊢
      suffices Follows (Live U β q b) (fun y => Live U β q y.basis)
          ((sweep D U q (box n β) ref b x y).val.bind fun p =>
            (if p.1 then pure (some (Result.restart p.2)) else roundC D U q (box n β) ref k p.2).val)
          (prev.bind g) by
        rcases prev with _|⟨flag,d⟩;exact this
        cases flag <;> exact this
      apply H.bind
      rintro ⟨flag,d⟩;cases flag
      · exact ih
      · exact .done id

lemma epochs_sim (D k : ℕ) :
    Follows (Live U β q b) (Live U β q)
      (epochs D U q (box n β) k b).val (runC D U q.sign (box n β) k b).val := by
  induction k generalizing b with
  | zero => exact .fail
  | succ k ih =>
    rw [epochs,follow_val,runC,val_bind]
    let g := fun p : Result n => match p with
      | .done d => some d
      | .restart d => (runC D U q.sign (box n β) k d).val
    have H := round_sim (U:=U) (β:=β) (q:=q) (b:=b) (ref:=b) D (n*(n-1)/2+1)
    generalize (epochC D U q.sign (box n β) b (n*(n-1)/2+1) b).val = prev at H ⊢
    suffices Follows (Live U β q b) (Live U β q)
        ((roundC D U q (box n β) b (n*(n-1)/2+1) b).val.bind fun p =>
          (match p with
           | .done d => pure (some d)
           | .restart d => epochs D U q (box n β) k d).val)
        (prev.bind g) by
      rcases prev with _|res; exact this
      cases res <;> exact this
    apply H.bind
    intro res;cases res
    · exact .done id
    · exact ih

/-- Every weak success in the separated chamber lifts to strict recovery. -/
theorem recover_sim (D : ℕ) (U : Mat n) (q : Reader n) (β : ℕ) :
    Follows (∃ φ, Ready U β q φ) (fun _ => True) (recover D U q β).val
      (reduce U (raw q.sign) (box n β) (boxExp n β.size)) := by
  rw [←reduce_val D, recover, reduceC]
  simp only [val_bind,start_val]
  have h := epochs_sim (U:=U) (β:=β) (q:=q) (b:=start (raw q.sign)) D (1+n*(boxExp n β.size+1))
  constructor
  · rintro ⟨φ,p⟩ v hv
    have r : Plane.Reach U φ (raw q.sign) (start (raw q.sign)) := .init
    rw [if_pos (p.range r)]
    simp only [val_bind]
    cases he : (runC D U q.sign (box n β) (1+n*(boxExp n β.size+1)) (start (raw q.sign))).val with
    | none => rw [he] at hv;cases hv
    | some d => rw [he] at hv;rw [(h.up ⟨φ,p,r⟩ d he).1];exact ⟨hv,trivial⟩
end QuiverMutation.TwoPages
