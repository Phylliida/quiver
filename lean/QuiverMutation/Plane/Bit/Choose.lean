import QuiverMutation.Plane.Bit.Probe
/-! The adaptive action choices. The division probes depend on the
previous answers, so their charge comes from `floorSearchC`. -/
namespace QuiverMutation.Plane.Bit
open Costed Matrix
variable {n J w C : ℕ} {U : Mat n} {b : Basis n} {q : Ask n}

def smallC (q : Ask n) (b : Basis n) (c : ℤ) (i j : Fin n) : Costed (Option (Fin n × Fin n)) := do
  let t ← q (b.X i - b.X j)
  let a ← q (b.X i)
  pure (if t = 0 then (if c = 1 ∧ a = 1 then some (min i j, max i j) else none)
    else if t = -1 then some (i,j) else some (j,i))

@[simp] lemma small_val (q : Ask n) (b : Basis n) (c : ℤ) (i j) :
    (smallC q b c i j).val = shorter (raw q) b c i j := rfl
lemma small_cost (r : Room U J w) (hb : inBox J b) (h : Cheap q w C) (c : ℤ) (i j) :
    (smallC q b c i j).cost ≤ 2*C := by
  obtain ⟨u,v,_⟩ := raw_pair r hb h i j
  simp only [smallC,cost_bind,cost_pure,add_zero,two_mul];omega

def chooseC (q : Ask n) (b : Basis n) (c : ℤ) (i j : Fin n) (J : ℕ) : Costed (Option (Move n)) :=
  if c < 0 then pure none else if c = 0 then pure (some ⟨i,j,.sub⟩) else do
    let pair ← smallC q b c i j
    match pair with
    | none => pure none
    | some (x,y) =>
      let s ← q (b.X y - c • b.X x)
      if s = -1 then
        if c = 2 then do
          let q' ← divC q (b.X x) (b.X y-b.X x) J
          pure (q'.map fun k => ⟨x,y,.jump k⟩)
        else pure (some ⟨x,y,.flip⟩)
      else pure (some ⟨x,y,.sub⟩)

@[simp] theorem choose_val (q : Ask n) (b : Basis n) (c : ℤ) (i j J) :
    (chooseC q b c i j J).val = choose (raw q) b c i j J := by
  by_cases neg : c < 0
  · simp [chooseC,choose,neg]
  by_cases z : c = 0
  · simp [chooseC,choose,z]
  cases sh : shorter (raw q) b c i j with
  | none => simp [chooseC,choose,sh,neg,z]
  | some xy =>
    rcases xy with ⟨x,y⟩
    simp only [chooseC,if_neg neg,if_neg z,val_bind,small_val,sh]
    by_cases t : raw q (b.X y - c • b.X x) = -1
    · by_cases p : c = 2
      · have tv : (q (b.X y - c • b.X x)).val = -1 := t
        rw [if_pos tv,if_pos p,val_bind,div_val,val_pure]
        simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_pos t,if_pos p]
        cases divide (raw q) (b.X x) (b.X y-b.X x) J <;> rfl
      · have tv : (q (b.X y - c • b.X x)).val = -1 := t
        rw [if_pos tv,if_neg p,val_pure]
        simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_pos t,if_neg p]
    · have tv : (q (b.X y - c • b.X x)).val ≠ -1 := t
      rw [if_neg tv,val_pure]
      simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_neg t]

theorem choose_cost (r : Room U J w) (hb : inBox J b) (h : Cheap q w C) (i j) :
    (chooseC q b (b.contact U i j) i j J).cost ≤ (w+7)*C := by
  have rc := contact r hb i j
  have sm := room_col r hb
  have b1 := small_cost r hb h (b.contact U i j) i j
  rw [chooseC]
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  rw [cost_bind]
  cases (smallC q b (b.contact U i j) i j).val with
  | none => simp only [cost_pure,Nat.add_zero];exact b1.trans (Nat.mul_le_mul_right _ (by omega))
  | some p =>
    obtain ⟨x,y⟩ := p
    have b2 := h _ ((((sm y).mono (by omega : w ≤ 5*w+1+w)).sub ((sm x).smul rc)).mono
      (by unfold probeW;omega))
    have b3 := div_cost r h (sm x) (sm y)
    rw [cost_bind];split_ifs <;> simp only [cost_pure,cost_bind] <;>
      rw [show w+7 = (w+4)+3 by omega,Nat.add_mul] <;> omega

/-- Force a tuple before using it again (logical equality is extensional). -/
def tab {α : Type} (v : Fin n → α) : Fin n → α :=
  let xs := List.ofFn v
  have len : xs.length = n := List.length_ofFn
  fun i => xs[i.val]'(by rw [len];exact i.isLt)
@[simp] lemma tab_eq {α : Type} (v : Fin n → α) : tab v = v := by funext i;simp [tab]

def store (b : Basis n) : Basis n :=
  let f := tab (fun i => b.order i)
  let g := tab (fun i => b.order.symm i)
  ⟨⟨f,g,by simp [f,g,Function.LeftInverse], by simp [f,g,Function.RightInverse,Function.LeftInverse]⟩,
    tab (fun i => tab (b.X i))⟩
@[simp] theorem store_eq (b : Basis n) : store b = b := by rcases b with ⟨⟨_,_,_,_⟩,_⟩;simp [store]
end QuiverMutation.Plane.Bit
