import QuiverMutation.Plane.Bit.Array
import QuiverMutation.Plane.Bit.Tables
/-! A costed crossing and walk. The charge `D` pays for all non-query
work of one fixed block (specified at the end of this development).
Out-of-box results are rejected before the postcondition queries. -/
namespace QuiverMutation.Plane.Bit
open Costed Matrix DyadicDescent
variable {n J w C : ℕ} {U : Mat n} {ref b : Basis n} {q : Ask n}

def attempt (U : Mat n) (q : Ask n) (J : ℕ) (ref b : Basis n) (t z : Fin n) :
    Costed (Option (Bool × Basis n)) := do
  let opt ← chooseC q b (b.contact U t z) t z J
  match opt with
  | none => pure none
  | some m =>
    match step U b m with
    | none => pure none
    | some next =>
      let c := store next
      if inBox J c then do
        let opt' ← tests q ref b c
        pure (opt'.map fun stop => (stop,c))
      else pure none

lemma attempt_spec (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref) (hb : inBox J b) (t z) :
    (attempt U q J ref b t z).cost ≤ (w+7)*C + 5*(n*C) ∧
    ∀ p ∈ (attempt U q J ref b t z).val, inBox J p.2 := by
  have bound := choose_cost r hb h t z
  simp only [attempt,val_bind,cost_bind,choose_val]
  cases a : choose (raw q) b (b.contact U t z) t z J with
  | none => simp;omega
  | some m =>
    dsimp only
    cases e : step U b m with
    | none => simp;omega
    | some c =>
      have _size := proposal r hb (chosen_size a) e
      simp only [store_eq];split
      · rename_i hc
        have h2 := tests_cost r h hr hb hc
        simp only [cost_bind,cost_pure,add_zero,val_bind,val_pure]
        exact ⟨Nat.add_le_add bound h2,fun p hp => by
          cases eq : (tests q ref b c).val with
          | none => rw [eq] at hp;cases hp
          | some j => rw [eq] at hp;cases hp;exact hc⟩
      · simp;omega

def walkC (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref : Basis n) (t : Fin n) (right : Bool) :
    ℕ → Basis n → Costed (Option (Bool × Basis n))
  | 0, b => pure (some (false,b))
  | k+1,b => do
    tick D
    match nbSlot (b.order.symm t) right with
    | none => pure none
    | some i =>
      let pair ← attempt U q J ref b t (b.order i)
      match pair with
      | none => pure none
      | some (true,d) => pure (some (true,d))
      | some (false,d) => walkC D U q J ref t right k d

@[simp] theorem walk_val (D : ℕ) (U : Mat n) (q : Ask n) (J : ℕ) (ref : Basis n) (t : Fin n) (dir : Bool)
    (k) (b : Basis n) : (walkC D U q J ref t dir k b).val = walk U (raw q) J ref t dir k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [walkC,walk,val_bind];cases slot : nbSlot (b.order.symm t) dir with
    | none => rfl
    | some i =>
      conv_rhs => simp only [bind,Option.bind]
      simp only [val_bind,attempt,choose_val]
      cases a : choose (raw q) b (b.contact U t (b.order i)) t (b.order i) J with
      | none => rfl
      | some m =>
        dsimp only
        cases e : step U b m with
        | none => rfl
        | some c =>
          simp only [store_eq]
          cases v : inBox J c
          · rfl
          change (match (tests q ref b c).val.map (fun s => (s,c)) with
            | none => (pure none : Costed (Option (Bool × Basis n)))
            | some (true,d) => pure (some (true,d))
            | some (false,d) => walkC D U q J ref t dir k d).val = _
          rw [tests_val]
          cases good (raw q) b c <;> cases lost (raw q) ref c <;> first | rfl | exact ih _

def crossBill (D n w C : ℕ) := D + ((w+7)*C + 5*(n*C))

theorem walk_spec (D : ℕ) (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref) (t : Fin n) (dir : Bool)
    (k) (b : Basis n) (hb : inBox J b) :
    (walkC D U q J ref t dir k b).cost ≤ k*crossBill D n w C ∧
    ∀ p ∈ (walkC D U q J ref t dir k b).val, inBox J p.2 := by
  induction k generalizing b with
  | zero => simpa [walkC] using hb
  | succ k ih =>
    rw [walkC,cost_bind,val_bind,cost_tick,Nat.succ_mul]
    have hdr : D ≤ crossBill D n w C := Nat.le_add_right _ _
    cases slot : nbSlot (b.order.symm t) dir with
    | none => simp;omega
    | some i =>
      obtain ⟨le,ok⟩ := attempt_spec r h hr hb t (b.order i)
      have sum : D + (attempt U q J ref b t (b.order i)).cost ≤ crossBill D n w C := Nat.add_le_add_left le _
      rw [cost_bind,val_bind]
      cases a : (attempt U q J ref b t (b.order i)).val with
      | none => simp;omega
      | some p =>
        obtain ⟨s,d⟩ := p
        have hd : inBox J d := ok (s,d) a
        cases s with
        | true => simp [hd];omega
        | false => obtain ⟨v,u⟩ := ih d hd;dsimp only;exact ⟨by omega,u⟩
end QuiverMutation.Plane.Bit
