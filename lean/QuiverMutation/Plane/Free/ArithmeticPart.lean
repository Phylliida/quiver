import QuiverMutation.Plane.Free.Sampled
import QuiverMutation.Plane.Free.GameAll
/-! # Full arithmetic account for one connected input

The reference meter is only used for extensional equality; neither a large
bit weight nor the reference reduction is evaluated inside the rational loop.
The scalar unit is a bounded block, as for `Scalar.descent_seven`.
- Stage tables cost one charge per sign, plus linear crossing updates.
- Setup, reconstruction, dense selection and residual classification have
  separate charges. `classC` contributes its value, not its bit tariff.
- The source game and the spectral trial short-circuit independently.
-/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Dyadic Laurent Costed
variable {n l : ℕ} {B : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n}

def reference : Tariff := fun _ _ => ⟨1,1,1⟩

def finishTrial (p : Pack (companionAt B o)) (z : Start (companionAt B o) j ⟨1,1,1⟩) : Costed Bool :=
  let u := pointC p (maxAbs B).size
  let v := Fast.sampled z u.val (point_val p)
  ⟨match v.val with
   | none => false
   | some V => isConnectedB (V+Vᵀ),u.cost+v.cost⟩
lemma finish_spec (p : Pack (companionAt B o)) (z : Start (companionAt B o) j ⟨1,1,1⟩) :
    (finishTrial p z).val = (z.run (companion_isUnitri _)).val ∧
    (finishTrial p z).cost ≤ pointBill n (maxAbs B).size + Scalar.allowed n (maxAbs B).size := by
  obtain ⟨a,b⟩ := Fast.sampled_seven z _ (point_val p)
  refine ⟨?_,Nat.add_le_add (point_cost p _) b⟩
  simp only [finishTrial,Start.run,val_bind,val_pure,a];rfl

def inspectOrder (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (f : Poly) : Costed Bool := do
  let p ← setup (companionAt B o)
  let z ← check ⟨1,1,1⟩ p j f
  match z with
  | none => pure false
  | some t => finishTrial p t

def orderBill (n s : ℕ) := setupBill n s + (checkBill n s + (pointBill n s + Scalar.allowed n s))
lemma order_val (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (f : Poly) :
    (inspectOrder B o j f).val = (Free.trial ⟨1,1,1⟩ B o j f).val := by
  rw [inspectOrder,trial_eq,Free.scan,val_bind,val_bind,val_bind,val_bind,check_val,setup_val ⟨1,1,1⟩]
  cases (gate ⟨1,1,1⟩ (prepare ⟨1,1,1⟩ (companionAt B o)).val j f).val with
  | none => rfl
  | some z => exact (finish_spec _ z).1
lemma order_cost (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (f : Poly) :
    (inspectOrder B o j f).cost ≤ orderBill n (maxAbs B).size := by
  rw [inspectOrder,cost_bind,cost_bind,orderBill]
  apply Nat.add_le_add (setup_cost B o)
  apply Nat.add_le_add (check_cost _ _ _ _)
  split
  · exact Nat.zero_le _
  · exact (finish_spec _ _).2

variable {X : Mat (l+1)}
def wild (B K S : Mat (l+1)) : Costed Bool := do
  let (f,o) ← choose B K S 0
  match o with
  | none => pure false
  | some o => inspectOrder B o 0 f
lemma wild_value (X : Mat (l+1)) :
    (wild X (power X) (sym X)).val = (indefiniteC ⟨1,1,1⟩ X (power X) (sym X) 0 0).val := by
  simp only [wild,val_bind,choose_eq,indefinite_val]
  by_cases e : shortTail (l+1) (Laurent.char X)
  · rw [if_pos e];cases orderP X 0 <;> first | rfl | exact order_val ..
  · rw [if_neg e];cases orderP X 0 with
    | none => rfl
    | some o => exact (impossible _ _ _ _ e).symm
lemma wild_cost (hb : IsSkew X) (hc : IsConnected X) :
    (wild X (power X) (sym X)).cost ≤ selectBill (l+1) (maxAbs X).size + orderBill (l+1) (maxAbs X).size := by
  rw [wild,cost_bind];apply Nat.add_le_add (choose_cost hb hc 0)
  simp only [choose_eq];split
  · exact Nat.zero_le _
  · exact order_cost ..

/-- One block per recursive chord search. No input-width tariff here. -/
def chord (n : ℕ) := 32*(n+2)^4
def tree (B : Mat (l+1)) := batch fun i => batch (powerC B (chord (l+1)) i)
def treeCharge (n : ℕ) := n*(n*(chord n+2*n*chord n))
lemma tree_value (B : Mat (l+1)) : (tree B).val = power B := by simp only [tree,batch_val,power_val]
lemma tree_bound (hb : IsSkew X) (hc : IsConnected X) : (tree X).cost ≤ treeCharge (l+1) :=
  batch_le fun i => batch_le fun j => power_cost hb hc _ i j

/-- Dense acyclicity, forming S and n steps of Schur elimination in
addition to the traversed branch. -/
def partCharge (n s : ℕ) := overhead n + (treeCharge n +
    (selectBill n s + orderBill n s + (Game.node n + Game.sumBill n)))
def process (X : Mat (l+1)) : Costed Bool := do
  tick (overhead (l+1))
  if isAcyclicB X then pure true else
    let K ← tree X
    let S := fromSym X K
    match (classC (l+1) (ratM S) Finset.univ).val with
    | .wild => wild X K S
    | .regular v => Game.run X (v.getD 0)
    | .excess => pure false

def part : {n : ℕ} → Mat n → Costed Bool
  | 0,_ => pure true
  | _+1,X => process X

lemma part_value (B : Mat n) : (part B).val = (Free.part reference B).val := by
  cases n with
  | zero => rfl
  | succ l =>
    rw [part,process,Free.part,component_val,val_bind]
    split
    · rfl
    simp only [val_bind,tree_value,power_sym,class_val,branch,reference]
    cases Laurent.classify (l+1) (ratM (sym B)) Finset.univ with
    | wild => exact wild_value B
    | regular v => exact Game.run_eq ..
    | excess => rfl
lemma part_bound (hb : IsSkew B) (hc : IsConnected B) : (part B).cost ≤ partCharge n (maxAbs B).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ l =>
    rw [part,process,cost_bind,cost_tick,partCharge];apply Nat.add_le_add_left;split
    · exact Nat.zero_le _
    rw [cost_bind,tree_value,power_sym]
    apply Nat.add_le_add (tree_bound hb hc)
    dsimp only;split
    · exact (wild_cost hb hc).trans (Nat.le_add_right ..)
    · exact (Game.run_bound ..).trans (Nat.le_add_left ..)
    · exact Nat.zero_le _
end QuiverMutation.Plane.Free.Arithmetic
