import QuiverMutation.Plane.Bit.Walk
/-! Aggregate scheduler: stages are monadic loops, including rejection.
`D` pays for the local non-sign work per slot/sweep/epoch, and `C`
bounds the costed sign operation supplied by the caller. -/
namespace QuiverMutation.Plane.Bit
open Matrix Costed DyadicDescent
variable {n J w C : ℕ} {U : Mat n} {ref b : Basis n} {q : Ask n}

def sweepC (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref b : Basis n) (x y : Fin n) :
    Costed (Option (Bool × Basis n)) := do
  let p ← smallC q b (b.contact U x y) x y
  match p with
  | none => pure none
  | some (t,g) =>
    let i := (b.order.symm t).val
    let j := (b.order.symm g).val
    walkC D U q J ref t (decide (i<j)) (Nat.dist i j) b
@[simp] lemma sweep_val (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref b : Basis n) (x y) :
    (sweepC D U q J ref b x y).val = sweep U (raw q) J ref b x y := by
  rw [sweepC,val_bind,small_val,sweep]
  cases shorter (raw q) b (b.contact U x y) x y with
  | none => rfl
  | some p => obtain ⟨t,g⟩ := p;exact walk_val ..

lemma sweep_spec (D : ℕ) (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref) (hb : inBox J b) (i j) :
    (sweepC D U q J ref b i j).cost ≤ 2*C+n*crossBill D n w C ∧
    ∀ p ∈ (sweepC D U q J ref b i j).val, inBox J p.2 := by
  rw [sweepC,cost_bind,val_bind]
  have c1 := small_cost r hb h (b.contact U i j) i j
  cases (smallC q b (b.contact U i j) i j).val with
  | none => simp;omega
  | some p =>
    obtain ⟨x,y⟩ := p
    have le : Nat.dist (b.order.symm x).val (b.order.symm y).val ≤ n := by unfold Nat.dist;omega
    obtain ⟨c2,v⟩ := walk_spec D r h hr x (decide ((b.order.symm x).val < (b.order.symm y).val)) b hb (k :=
      Nat.dist (b.order.symm x).val (b.order.symm y).val)
    exact ⟨Nat.add_le_add c1 (c2.trans (Nat.mul_le_mul_right _ le)),v⟩

def epochC (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref : Basis n) :
    ℕ → Basis n → Costed (Option (Result n))
  | 0, _ => pure none
  | k+1,b => do
    tick D
    let pair ← pickC U q ref b
    match pair with
    | none => pure (some (.done b))
    | some (x,y) =>
      let opt ← sweepC D U q J ref b x y
      match opt with
      | none => pure none
      | some (true,d) => pure (some (.restart d))
      | some (false,d) => epochC D U q J ref k d

@[simp] lemma epoch_val (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref : Basis n) (k) (b : Basis n) :
    (epochC D U q J ref k b).val = epoch U (raw q) J ref k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [epochC,epoch,val_bind,pick_val]
    cases select U (raw q) ref b with
    | none => rfl
    | some p =>
      obtain ⟨x,y⟩ := p
      simp only [val_bind,sweep_val]
      cases sweep U (raw q) J ref b x y with
      | none => rfl
      | some p => obtain ⟨s,d⟩ := p;cases s;exact ih d;rfl

def paid (D n w C : ℕ) := D + n*(n*C) + (2*C+n*crossBill D n w C)

def goodResult (J : ℕ) : Result n → Prop
  | .done d | .restart d => inBox J d

theorem epoch_spec (D : ℕ) (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref)
    (k) (b : Basis n) (hb : inBox J b) :
    (epochC D U q J ref k b).cost ≤ k*paid D n w C ∧
    ∀ p ∈ (epochC D U q J ref k b).val, goodResult J p := by
  induction k generalizing b with
  | zero => simp [epochC]
  | succ k ih =>
    rw [epochC,cost_bind,val_bind,cost_tick,cost_bind,val_bind,Nat.succ_mul]
    have c1 := pick_cost r h hr b
    cases (pickC U q ref b).val with
    | none => simp [goodResult,hb];unfold paid;omega
    | some p =>
      obtain ⟨x,y⟩ := p
      rw [cost_bind,val_bind]
      obtain ⟨c2,good⟩ := sweep_spec D r h hr hb x y
      have sub : D + (pickC U q ref b).cost + (sweepC D U q J ref b x y).cost ≤ paid D n w C :=
        Nat.add_le_add (Nat.add_le_add_left c1 D) c2
      cases e : (sweepC D U q J ref b x y).val with
      | none => simp;omega
      | some p =>
        obtain ⟨s,d⟩ := p
        have hd : inBox J d := good (s,d) e
        cases s with
        | true => simp [goodResult,hd];omega
        | false => obtain ⟨c,g⟩ := ih d hd;dsimp only;exact ⟨by omega,g⟩

def runC (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) : ℕ → Basis n → Costed (Option (Basis n))
  | 0,_ => pure none
  | k+1,b => do
    let p ← epochC D U q J b (n*(n-1)/2+1) b
    match p with
    | none => pure none
    | some (.done d) => pure (some d)
    | some (.restart d) => runC D U q J k d

@[simp] lemma run_val (D : ℕ) (U : Mat n) (q : Ask n) (J k) (b : Basis n) :
    (runC D U q J k b).val = run U (raw q) J k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [runC,val_bind,epoch_val,run]
    cases epoch U (raw q) J b (n*(n-1)/2+1) b with
    | none => rfl
    | some p => cases p with
      | done => rfl
      | restart d => exact ih d

theorem run_spec (D : ℕ) (r : Room U J w) (h : Cheap q w C) (k) (b : Basis n) (hb : inBox J b) :
    (runC D U q J k b).cost ≤ k*((n*(n-1)/2+1)*paid D n w C) ∧
    ∀ d ∈ (runC D U q J k b).val, inBox J d := by
  induction k generalizing b with
  | zero => simp [runC]
  | succ k ih =>
    rw [runC,cost_bind,val_bind,Nat.succ_mul]
    obtain ⟨le,g⟩ := epoch_spec D r h hb (n*(n-1)/2+1) b hb
    cases e : (epochC D U q J b (n*(n-1)/2+1) b).val with
    | none => simp;omega
    | some p =>
      have ok := g p e
      cases p with
      | done d => simp [show inBox J d = true from ok];omega
      | restart d => obtain ⟨c,u⟩ := ih d ok;dsimp only;exact ⟨by omega,u⟩

/-- Materialized on-wall reduction. Charge one dense block both before
initialization and at the final Gram check. -/
def reduceC (D : ℕ) (U : Mat n) (q : Ask n) (J l : ℕ) : Costed (Option (Mat n)) := do
  tick D
  let b ← startC q
  let out ← runC D U q J (1+n*(l+1)) b
  tick D
  match out with
  | none => pure none
  | some d => pure (if ∀ i j, i ≠ j → d.contact U i j ≤ 0 then some (gramM U d.slots) else none)

@[simp] theorem reduce_val (D : ℕ) (U : Mat n) (q : Ask n) (J l : ℕ) :
    (reduceC D U q J l).val = reduce U (raw q) J l := by
  simp only [reduceC,start_val,run_val,reduce,bind,pure,Option.bind,start]
  cases run U (raw q) J (1+n*(l+1)) _ <;> rfl

theorem reduce_cost (D : ℕ) (r : Room U J w) (h : Cheap q w C) (a : Fin n) :
    (reduceC D U q J (levels U a J)).cost ≤ D + (n*C + (sweepLimit U a J * paid D n w C + D)) := by
  have le := (run_spec D r h (1+n*(levels U a J+1)) _ (start_box r (raw q))).1
  unfold sweepLimit;rw [Nat.mul_assoc]
  simp only [reduceC,cost_bind,cost_tick,start_val]
  refine Nat.add_le_add_left (Nat.add_le_add (start_cost h) (Nat.add_le_add le ?_)) _
  split <;> simp
end QuiverMutation.Plane.Bit
