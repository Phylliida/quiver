import QuiverMutation.Plane.Free.Frontier
/-! # Actual uncapped source-clearing steps with a quadratic search
All arrays are materialized between recursive calls. History lists annotate
certificates; their elements are vertex names, not charged rational data. -/
namespace QuiverMutation.Plane.Free.Game
open UnitAlgo Costed FreeGame
variable {n : ℕ} {M : Mat n} {H : Finset (Fin n)} {i a : Fin n} {ms : List (Fin n)}

def pick (M : Mat n) (H : Finset (Fin n)) (d i : Fin n) :=
  decide (i ∈ H ∧ 0 < M d i ∧ ∀ a ∈ Frontier.anc M H i, M d a = 0)
@[simp] lemma pick_eq (M : Mat n) (H : Finset (Fin n)) (d : Fin n) : pick M H d = pickB M H d := by
  funext i;simp only [pick,pickB,Frontier.anc_eq]

def earlier (M : Mat n) (H : Finset (Fin n)) (i : Fin n) :=
  let P := Frontier.anc M H i
  (List.finRange n).find? fun j => decide (j ∈ P) && isSrcB M H j
@[simp] lemma earlier_eq (M : Mat n) (H : Finset (Fin n)) (i : Fin n) : earlier M H i = smaller M H i := by
  rw [earlier,Frontier.anc_eq];rfl

def node (n : ℕ) := 128*(n+1)^2
def walkBill (n : ℕ) := (n+1)*(node n+cMut n)

def sweep (H : Finset (Fin n)) (i : Fin n) (hi : i ∈ H) (M : Mat n) (ms : List (Fin n))
    (h : Dag H M) : Costed (Option (Mat n × List (Fin n))) := do
  tick (node n)
  if Frontier.anc M H i = ∅ then pure (some (M,ms)) else
  match e : earlier M H i with
  | none => pure none
  | some a => do
    tick (cMut n)
    let N := arrMat (n:=n) (matArr (mutate a M))
    if guardOK N then sweep H i hi N (ms++[a]) (by
      rw [earlier_eq] at e;unfold N;rw [arrMat_matArr];exact h.next (picked e).2) else pure none
termination_by (ancSet M H i).card
decreasing_by rw [earlier_eq] at e;simp only [arrMat_matArr];exact (shrink h hi e).2

lemma sweep_spec {M : Mat n} (hi : i ∈ H) (h : Dag H M) (ms : List (Fin n)) :
    (sweep H i hi M ms h).val = (FreeGame.clear H i hi M ms h).val ∧
    (sweep H i hi M ms h).cost ≤ ((ancSet M H i).card+1)*(node n+cMut n) := by
  rw [sweep,FreeGame.clear]
  simp only [val_bind,cost_bind,cost_tick,Frontier.anc_eq]
  rw [Nat.succ_mul]
  split
  · simp;omega
  rename_i nonempty
  split
  · rename_i e;rw [earlier_eq] at e;split
    · simp;omega
    · grind
  · rename_i a e
    have e' := e;rw [earlier_eq] at e'
    have lt := (shrink h hi e').2
    have recu := sweep_spec hi (h.next (picked e').2) (ms++[a])
    have le := recu.2.trans (Nat.mul_le_mul_right _ lt)
    simp only [cost_bind,cost_tick,val_bind,arrMat_matArr]
    split <;> rename_i guard <;> split
    · grind
    · rename_i other eq; obtain rfl := Option.some.inj (eq.symm.trans e')
      simp only [val_bind,guard,if_true];exact ⟨recu.1,by omega⟩
    · grind
    · rename_i other eq; obtain rfl := Option.some.inj (eq.symm.trans e')
      simp only [val_bind,guard,cost_pure];exact ⟨rfl,by omega⟩
termination_by (ancSet M H i).card
decreasing_by assumption

def launch (H : Finset (Fin n)) (i : Fin n) (hi : i ∈ H) (M : Mat n) (ms : List (Fin n))
    (h : Dag H M) : Costed (Option (Mat n × List (Fin n))) := do
  let w ← sweep H i hi M ms h
  match w with
  | none => pure none
  | some (N,l) => mutG i N l
lemma launch_eq (hi : i ∈ H) (h : Dag H M) (ms : List (Fin n)) :
    (launch H i hi M ms h).val = (fire H i hi M ms h).val := by
  simp only [launch,fire,val_bind,(sweep_spec hi h ms).1];rfl
lemma launch_cost (hi : i ∈ H) (h : Dag H M) (ms : List (Fin n)) :
    (launch H i hi M ms h).cost ≤ walkBill n + cMut n := by
  have card : (ancSet M H i).card ≤ n := by simpa using Finset.card_le_univ (ancSet M H i)
  rw [launch,cost_bind]
  apply Nat.add_le_add ((sweep_spec hi h ms).2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ card)))
  split <;> simp [mutG]
end QuiverMutation.Plane.Free.Game
