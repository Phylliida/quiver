import QuiverMutation.Seven.Subdivision.Expand

/-! # Reversing the sign at a terminal leaf

A degree-≤2 source or sink occupying a *fixed* vertex of an occurrence
must be one of the two terminal leaves. This is a test of the finite
set of labelled templates, not of the whole diagram. -/
namespace QuiverMutation.Seven
open Patterns
variable {n m : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)}

def Pole (B : Mat n) (i : Fin n) := (∀ j, 0 ≤ B i j) ∨ (∀ j, B i j ≤ 0)

def LeafOK (Q : Mat m) (H : Finset (Fin m)) (i : Fin m) := i ∉ H ∧ (links Q i).card ≤ 2 ∧
  ((∀ j, j ∉ H → 0 ≤ Q i j) ∨ (∀ j, j ∉ H → Q i j ≤ 0))

instance (Q : Mat m) (H : Finset (Fin m)) (i : Fin m) : Decidable (LeafOK Q H i) := by
  unfold LeafOK;infer_instance

def switchAt (Q : Mat m) (k : Fin m) : Mat m := fun i j => if i=k ∨ j=k then -Q i j else Q i j

def Fork (h : Head) (s : Stem) (q : Mat (tip h s + 2)) :=
  q = matrix h s .out ∨ q = matrix h s .outIn ∨ q = matrix h s .inOut ∨ q = matrix h s .inward

def LeafList (h : Head) (s : Stem) (t : Tip) : Prop :=
  let Q := matrix h s t
  let H := slots h s t
  ∀ i, LeafOK Q H i → (∀ j ∈ H, Q i j = 0) ∧
    match t with
    | .cycle => False
    | .out => Fork h s (switchAt (matrix h s .out) i)
    | .outIn => Fork h s (switchAt (matrix h s .outIn) i)
    | .inOut => Fork h s (switchAt (matrix h s .inOut) i)
    | .inward => Fork h s (switchAt (matrix h s .inward) i)

set_option synthInstance.maxSize 2048 in
instance (h : Head) (s : Stem) (t : Tip) : Decidable (LeafList h s t) := by
  cases t <;> unfold LeafList <;> dsimp only <;> try unfold Fork
  all_goals infer_instance

set_option maxHeartbeats 24000000 in
lemma leaves (h : Head) (s : Stem) (t : Tip) : LeafList h s t := by
  cases h <;> cases s <;> cases t <;> decide +kernel

lemma no_twin : ∀ i, ¬LeafOK twin {3} i := by decide +kernel
end QuiverMutation.Seven
