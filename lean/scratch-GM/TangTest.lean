import QuiverMutation.GadgetMin.Defs
open QuiverMutation Tang GadgetMin Matrix

def tangM : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 2, 0, -2, -2, 0;
     -2, 0, 2, 0, 2, -2;
     0, -2, 0, 2, -2, 2;
     2, 0, -2, 0, 2, 0;
     2, -2, 2, -2, 0, 0;
     0, 2, -2, 0, 0, 0]

def tangG : Matrix (Idx 4) (Idx 4) ℤ := fun x y => tangM (finSumFinEquiv x) (finSumFinEquiv y)

example : gmutateSeq ([0, 2, 1, 3].map Sum.inl) tangG = tangG + (8 : ℤ) • sh01 4 := by decide
example : GIsSkew tangG := by unfold GIsSkew; decide
example : ∀ r : Fin 2, (Finset.univ.gcd fun a => tangG (.inr r) (.inl a)) ∈ ({2, 4} : Finset ℤ) := by decide
example : ∀ a : Fin 4, tangG (.inl a) ≠ 0 ∧ Finset.univ.gcd (tangG (.inl a)) ≤ 4 := by decide
