import QuiverMutation.Plane.Bit.Tables
import QuiverMutation.Plane.Bit.LaurentSize
/-! Recursive chord splitting, charged at each visited node. A matrix of
powers is computed once and shared by the PSD and Laurent tests. -/
namespace QuiverMutation.Plane.Bit
open Laurent Dyadic Dyadic.Wind Costed
variable {m : ℕ} {B : Mat (m+1)}

/-- One chord-search block. At most n² candidate pairs of indices, each
using at most n+1 list inspections and an input entry comparison. -/
def treeBlock (n s : ℕ) := 32*(n+2)^4*(n+s+3)^2

def edgeC (B : Mat (m+1)) (D : ℕ) (a b : Fin (m+1)) : Costed ℤ :=
  let st := bfs B
  if isTreeE st.par (a,b) then pure 0 else
  let c := treePath st.par (depthF st) a b
  let p := counted B c.length c
  ⟨p.1,p.2*D⟩

lemma counted_val (B : Mat (m+1)) (k) (l) : (counted B k l).1 = splitSum B k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [counted,splitSum];cases findChordP B l with
    | none => rfl
    | some p => cases p;simp only [ih]

@[simp] lemma edge_val (B : Mat (m+1)) (D i j) : (edgeC B D i j).val = lower B i j := by
  unfold edgeC lower;dsimp only;split <;> simp [counted_val]

lemma edge_cost (hb : IsSkew B) (co : IsConnected B) {i j} (lt : i < j) (nz : B i j ≠ 0) (D) :
    (edgeC B D i j).cost ≤ 2*(m+1)*D := by
  unfold edgeC;dsimp only;split
  · exact Nat.zero_le _
  · rename_i ne
    have mem : (i,j) ∈ edgesL B := mem_edgesL.mpr ⟨lt,nz⟩
    have c := (fund_spec hb co mem ne).1
    have len := c.nodup.length_le_card;rw [Fintype.card_fin] at len
    have u := (counted_spec hb (treePath (bfs B).par (depthF (bfs B)) i j).length _ c).2.1
    apply Nat.mul_le_mul_right;omega

def powerC (B : Mat (m+1)) (D : ℕ) (i j : Fin (m+1)) : Costed ℤ := do
  tick D
  let k ← if B i j = 0 then pure 0 else if i < j then do
      let x ← edgeC B D i j
      pure (-x)
    else edgeC B D j i
  pure (k + if B i j < 0 then 1 else 0)

@[simp] lemma power_val (B : Mat (m+1)) (D i j) : (powerC B D i j).val = power B i j := by
  simp only [powerC,val_bind,power,coeff];split_ifs <;> simp [edge_val]
lemma power_cost (hb : IsSkew B) (co : IsConnected B) (D i j) :
    (powerC B D i j).cost ≤ D+2*(m+1)*D := by
  rw [powerC,cost_bind,cost_tick];apply Nat.add_le_add_left;dsimp only
  split
  · exact Nat.zero_le _
  · rename_i nz;split
    · rename_i ij;simp only [cost_bind,cost_pure,add_zero];exact edge_cost hb co ij nz D
    · rename_i lt
      have ji := lt_of_le_of_ne (le_of_not_gt lt) (ne_of_joined hb nz).symm
      rw [cost_bind,cost_pure,add_zero];exact edge_cost hb co ji (by rw [hb];omega) D

def treeBill (n s : ℕ) := let d := treeBlock n s; n*(n*(d+2*n*d))
def treeC (B : Mat (m+1)) : Costed (Mat (m+1)) :=
  batch fun i => batch (powerC B (treeBlock (m+1) (maxAbs B).size) i)
@[simp] lemma tree_val (B : Mat (m+1)) : (treeC B).val = power B := by
  simp only [treeC,batch_val,power_val]
lemma tree_cost (hb : IsSkew B) (co : IsConnected B) :
    (treeC B).cost ≤ treeBill (m+1) (maxAbs B).size :=
  batch_le fun i => batch_le fun j => power_cost hb co _ i j

end QuiverMutation.Plane.Bit
