import QuiverMutation.Plane.FreeGame.Guard
/-! Even the inner source-clearing pass has no fuel argument. Each actual
iteration removes a strict ancestor and cannot create another one. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ} {H : Finset (Fin n)} {M N : Mat n} {i a d : Fin n} {ms ls : List (Fin n)}

def smaller (M : Mat n) (H : Finset (Fin n)) (i : Fin n) :=
  (List.finRange n).find? fun j => decide (j ∈ ancSet M H i) && isSrcB M H j

structure Dag (H : Finset (Fin n)) (M : Mat n) : Prop where
  sk : IsSkew M
  ranked : ∃ r, RankIn M H r
lemma Dag.next (h : Dag H M) (src : ∀ j ∈ H, 0 ≤ M a j) : Dag H (mutate a M) := by
  obtain ⟨r,hr⟩ := h.ranked
  exact ⟨mutate_isSkew h.sk,_,rankOn_mutate_src h.sk hr src⟩

lemma picked (e : smaller M H i = some a) : a ∈ ancSet M H i ∧ ∀ j ∈ H, 0 ≤ M a j := by
  have eq := List.find?_some e
  simpa only [Bool.and_eq_true,isSrcB,decide_eq_true_eq] using eq

lemma shrink (h : Dag H M) (hi : i ∈ H) (e : smaller M H i = some a) :
    ancSet (mutate a M) H i ⊆ (ancSet M H i).erase a ∧
    (ancSet (mutate a M) H i).card < (ancSet M H i).card := by
  obtain ⟨r,hr⟩ := h.ranked
  obtain ⟨ha,src⟩ := picked e
  have ne : a ≠ i := fun t => not_mem_ancSet_self hr hi (t ▸ ha)
  have sub := ancSet_mutate_subset h.sk (ancSet_subset ha) src ne hi
  exact ⟨sub,lt_of_le_of_lt (Finset.card_le_card sub) (Finset.card_erase_lt_of_mem ha)⟩

def clear (H : Finset (Fin n)) (i : Fin n) (hi : i ∈ H) (M : Mat n) (ms : List (Fin n))
    (h : Dag H M) : Costed (Option (Mat n × List (Fin n))) := do
  tick (cSrc n)
  if ancSet M H i = ∅ then pure (some (M,ms)) else
  match e : smaller M H i with
  | none => pure none
  | some a => do
    tick (cMut n)
    let N := arrMat (n:=n) (matArr (mutate a M))
    if guardOK N then clear H i hi N (ms++[a]) (by
      unfold N;rw [arrMat_matArr];exact h.next (picked e).2) else pure none
termination_by (ancSet M H i).card
decreasing_by simp only [arrMat_matArr];exact (shrink h hi e).2

lemma clear_eq (hi : i ∈ H) (h : Dag H M) (f : ℕ) (big : (ancSet M H i).card < f) :
    clear H i hi M ms h = ancLoop H i f M ms := by
  induction f generalizing M ms with
  | zero => omega
  | succ f ih =>
    rw [clear,ancLoop]
    apply congrArg (fun g => Bind.bind _ g);funext u
    split
    · rfl
    · split
      · rename_i e;unfold smaller at e;rw [e]
      · rename_i a e;have sm := (shrink h hi e).2
        have k := ih (ms := ms++[a]) (h.next (picked e).2) (by omega)
        unfold smaller at e
        simp only [arrMat_matArr,k,e,mutG,Bind.bind,tick]
        cases guardOK (mutate a M) <;> rfl

def fire (H : Finset (Fin n)) (i : Fin n) (hi : i ∈ H) (M : Mat n) (ms : List (Fin n))
    (h : Dag H M) : Costed (Option (Mat n × List (Fin n))) := do
  let w ← clear H i hi M ms h
  match w with
  | none => pure none
  | some (N,l) => mutG i N l

lemma fire_eq (hi : i ∈ H) (h : Dag H M) : fire H i hi M ms h = fireC H i M ms := by
  obtain ⟨r,hr⟩ := h.ranked
  have le := Finset.card_le_univ (insert i (ancSet M H i))
  rw [Finset.card_insert_of_notMem (not_mem_ancSet_self hr hi),Fintype.card_fin] at le
  rw [fire,fireC,clear_eq hi h n le]
  cases (ancLoop H i n M ms) with | mk v w => cases v <;> rfl
end QuiverMutation.Plane.FreeGame
