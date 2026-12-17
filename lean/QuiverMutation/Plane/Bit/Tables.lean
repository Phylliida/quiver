import QuiverMutation.Plane.Bit.Choose
/-! Dense comparison tables for the reference permutation and pre- and
post-exchange guards. `batch` evaluates all entries and sums their charges. -/
namespace QuiverMutation.Plane.Bit
open Costed Matrix
variable {n J w C : ℕ} {U : Mat n} {ref b b' : Basis n} {q : Ask n}

def batch {α : Type} (f : Fin n → Costed α) : Costed (Fin n → α) :=
  let l := List.ofFn f
  let get := fun i : Fin n => l[i.val]'(by simp [l])
  ⟨fun i => (get i).val, (l.map Costed.cost).sum⟩

@[simp] lemma batch_val {α : Type} (f : Fin n → Costed α) :
    (batch f).val = fun i => (f i).val := by funext i;simp [batch]
lemma batch_le {α : Type} {f : Fin n → Costed α} (h : ∀ i, (f i).cost ≤ C) :
    (batch f).cost ≤ n*C := by
  unfold batch;simp only [List.map_ofFn,List.sum_ofFn]
  exact SelC.cost_tupG_le f h

def selected (U : Mat n) (b : Basis n) (cmp : Fin n → Fin n → SignType) : Option (Fin n × Fin n) := do
  let key := fun i j => decide (cmp i j = -1 ∨ (cmp i j = 0 ∧ i < j))
  let elig := fun j => (List.finRange n).filter fun i => key i j && decide (0 < b.contact U i j)
  let cand := (List.finRange n).filter fun j => !(elig j).isEmpty
  let j ← cand.find? fun j => cand.all fun k => !(key k j)
  let pos := fun i => (b.order.symm i).val
  let i ← (elig j).argmin fun i => toLex (Nat.dist (pos i) (pos j), i)
  return (i,j)

def pickC (U : Mat n) (q : Ask n) (ref b : Basis n) : Costed (Option (Fin n × Fin n)) := do
  let cmp ← batch fun i => batch fun j => q (ref.X i - ref.X j)
  pure (selected U b cmp)
@[simp] lemma pick_val (U : Mat n) (q : Ask n) (ref b : Basis n) :
    (pickC U q ref b).val = select U (raw q) ref b := by
  simp only [pickC,val_bind,batch_val,val_pure];rfl
lemma pick_cost (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref) (b : Basis n) :
    (pickC U q ref b).cost ≤ n*(n*C) := by
  simp only [pickC,cost_bind,cost_pure,add_zero]
  exact batch_le fun i => batch_le fun j => (raw_pair r hr h i j).1

/-- Report `none` on a rejected input and `some restart` otherwise. -/
def tests (q : Ask n) (ref b b' : Basis n) : Costed (Option Bool) := do
  let ds ← batch fun i => q (b'.X i)
  let fall ← batch fun i => q (b.X i-b'.X i)
  let old ← batch fun i => q (b.X i)
  let init ← batch fun i => q (ref.X i)
  let half ← batch fun i => q (ref.X i-(2:ℤ) • b'.X i)
  let ok := (List.finRange n).all fun i => decide (ds i ≠ -1 ∧ fall i ≠ -1 ∧ (old i = 0 → b.X i = b'.X i))
  let stop := (List.finRange n).any fun i => decide (init i = 1 ∧ half i ≠ -1)
  pure (if ok then some stop else none)
@[simp] lemma tests_val (q : Ask n) (ref b b' : Basis n) :
    (tests q ref b b').val = if good (raw q) b b' then some (lost (raw q) ref b') else none := by
  simp only [tests,val_bind,val_pure,batch_val];rfl
lemma tests_cost (r : Room U J w) (h : Cheap q w C) (hr : inBox J ref) (hb : inBox J b) (hd : inBox J b') :
    (tests q ref b b').cost ≤ 5*(n*C) := by
  simp only [tests,cost_bind,cost_pure,add_zero]
  have h1 := batch_le (f := fun i => q (b'.X i)) (fun i => (raw_pair r hd h i i).2.1)
  have h2 := batch_le (f := fun i => q (b.X i-b'.X i)) (fun i => (guard_pair r h hb hd i).1)
  have h3 := batch_le (f := fun i => q (b.X i)) (fun i => (raw_pair r hb h i i).2.1)
  have h4 := batch_le (f := fun i => q (ref.X i)) (fun i => (raw_pair r hr h i i).2.1)
  have h5 := batch_le (f := fun i => q (ref.X i-(2:ℤ) • b'.X i)) (fun i => (guard_pair r h hr hd i).2)
  omega

def startC (q : Ask n) : Costed (Basis n) := do
  let s ← batch fun i => q (simple i)
  pure (store (orient fun i => decide (s i = -1)))
@[simp] lemma start_val (q : Ask n) : (startC q).val = start (raw q) := by
  simp only [startC,val_bind,batch_val,val_pure,store_eq];rfl
lemma start_cost (h : Cheap q w C) : (startC q).cost ≤ n*C := by
  simp only [startC,cost_bind,cost_pure,add_zero]
  apply batch_le;intro i;apply h;intro j
  simp only [simple,Pi.single_apply];split
  · exact near.one _
  · rw [near,abs_zero];positivity
lemma start_box (r : Room U J w) (s : Query n) : inBox J (start s) := by
  simp only [inBox,decide_eq_true_eq,start,orient,Pi.smul_apply,smul_eq_mul,abs_mul]
  intro i j;have := r.pos
  simp only [simple,Pi.single_apply];split_ifs <;> norm_num <;> omega
end QuiverMutation.Plane.Bit
