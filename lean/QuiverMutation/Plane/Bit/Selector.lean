import QuiverMutation.Plane.Bit.Pencil
/-! Costed direct front end. The selector data `K` and `S` are concrete
dense tables shared with the semidefinite test. -/
namespace QuiverMutation.Plane.Bit
open Matrix Laurent Dyadic Costed
variable {n m : ℕ} {B : Mat (m+1)}

/-- Account separately for creation of the two dense tables from the
cochain and for Kahn, comparisons and the equality check on lists with
trailing zeros. No order enumeration. -/
def scans (n s : ℕ) := 128*(n+3)^5*(n+s+laurentW n s+4)^2

def findC (B K S : Mat (m+1)) (r : Fin (m+1)) :
    Costed (Poly × Option (Equiv.Perm (Fin (m+1)))) := do
  let s := (maxAbs B).size
  tick (scans (m+1) s)
  let M := fromPowers B K
  let f0 ← detC (laurentW (m+1) s) M
  let f := f0.drop ((m+1)*(m+1))
  let sg ← batch fun i => colC B M f i r
  pure (f,orderTable B S sg)

@[simp] theorem find_val (B : Mat (m+1)) (r) :
    (findC B (power B) (sym B) r).val = (Laurent.char B,orderP B r) := by
  have e := col_val B
  unfold Laurent.char at e
  simp only [findC,val_bind,val_pure,batch_val,power_cleared,det_val,e,order_eq];rfl

def findBill (n s : ℕ) :=
  scans n s + (detBill n (laurentW n s) + n * colBill n s)

theorem find_cost (hb : IsSkew B) (co : IsConnected B) (r : Fin (m+1)) :
    (findC B (power B) (sym B) r).cost ≤ findBill (m+1) (maxAbs B).size := by
  simp only [findC,cost_bind,cost_pure,cost_tick,power_cleared,det_val,add_zero]
  exact Nat.add_le_add_left (Nat.add_le_add (det_cost (short_cleared hb co)).1
    (batch_le (fun i => col_cost hb co i r))) _

def wildC (B K S : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  let (f,order) ← findC B K S r
  match order with
  | none => pure false
  | some o => onOrder B o a f

@[simp] lemma wild_val (B : Mat (m+1)) (r a) :
    (wildC B (power B) (sym B) r a).val = indefinite B r a := by
  simp only [wildC,val_bind,find_val,indefinite]
  cases orderP B r with
  | none => rfl
  | some o => exact onOrder_val B o a

lemma wild_cost (hb : IsSkew B) (co : IsConnected B) (r a) :
    (wildC B (power B) (sym B) r a).cost ≤ findBill (m+1) (maxAbs B).size + onBill (m+1) (maxAbs B).size := by
  simp only [wildC,cost_bind,find_val]
  apply Nat.add_le_add (find_cost hb co r)
  cases orderP B r with
  | none => exact Nat.zero_le _
  | some o => exact onOrder_cost B o a

/-- The source game already counts all mutation loops. Inside the game
entries have magnitude ≤2, or ≤6 transiently for the immediately rejected
mutation. Pay for indices and rank vectors too. -/
def gameWord (n : ℕ) := (8+4*n)^2
def gameC (B : Mat n) (v : Fin n) : Costed Bool :=
  if UnitAlgo.guardOK B then
    let x := UnitAlgo.extC B v
    ⟨x.val,x.cost*gameWord n⟩
  else pure false
@[simp] lemma game_val (B : Mat n) (v) : (gameC B v).val = oneGame B v := by
  rw [gameC,oneGame];cases UnitAlgo.guardOK B <;> simp
lemma game_cost (B : Mat n) (v) : (gameC B v).cost ≤ UnitAlgo.cExt n * gameWord n := by
  rw [gameC];split
  · exact Nat.mul_le_mul_right _ (UnitAlgo.cost_extC_le B v)
  · exact Nat.zero_le _

def partC (B : Mat (m+1)) (r a : Fin (m+1)) : Costed Bool := do
  tick (scans (m+1) (maxAbs B).size)
  if isAcyclicB B then pure true else
    let K ← treeC B
    let S := fromSym B K
    let mode ← classC (m+1) (ratM S) Finset.univ
    match mode with
    | .wild => wildC B K S r a
    | .regular v => gameC B (v.getD 0)
    | .excess => pure false

@[simp] lemma part_val (B : Mat (m+1)) (r a) : (partC B r a).val = connected B r a := by
  simp only [partC,val_bind,connected];split
  · rfl
  simp only [val_bind,tree_val,power_sym,class_val,branch]
  cases classify (m+1) (ratM (sym B)) Finset.univ <;> simp only [wild_val,game_val,val_pure]

def partBill (n s : ℕ) := scans n s + (treeBill n s + (n*pivotBill n (2*(ratW n (s+1)+1)) +
  ((findBill n s + onBill n s) + UnitAlgo.cExt n * gameWord n)))

theorem part_cost (hb : IsSkew B) (co : IsConnected B) (r a) :
    (partC B r a).cost ≤ partBill (m+1) (maxAbs B).size := by
  rw [partC,cost_bind,cost_tick,partBill];apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  simp only [cost_bind,tree_val,power_sym,class_val]
  apply Nat.add_le_add (tree_cost hb co)
  apply Nat.add_le_add (class_cost (A:=sym B) (s:=(maxAbs B).size+1) (mag_of_sym B) _ (initial _))
  cases classify (m+1) (ratM (sym B)) Finset.univ with
  | wild => exact (wild_cost hb co r a).trans (Nat.le_add_right _ _)
  | regular v => exact (game_cost B (v.getD 0)).trans (Nat.le_add_left _ _)
  | excess => exact Nat.zero_le _
end QuiverMutation.Plane.Bit
