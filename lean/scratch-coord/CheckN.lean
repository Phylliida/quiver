import QuiverMutation.WordProblem.Main
open WordProblem

-- INTERFACE.md statements, restated verbatim
example (c : Nat.Partrec.Code) (n : ℕ) : (c.eval n).Dom ↔ IsTrivial nbRels (nbWord c n) := nbWord_spec c n
example : Computable₂ nbWord := nbWord_computable
example : ∃ (k : ℕ) (rels : List (Word k)),
    ∀ A : ℕ → Prop, REPred A →
      ∃ f : ℕ → Word k, Computable f ∧ ∀ n, A n ↔ IsTrivial rels (f n) := novikovBoone
example {k : ℕ} (rels : List (Word k)) (w : Word k) :
    IsTrivial rels w ↔ FreeGroup.mk w ∈ Subgroup.normalClosure {g | ∃ r ∈ rels, FreeGroup.mk r = g} := Iff.rfl

#print axioms nbWord_spec
#print axioms nbWord_computable
#print axioms novikovBoone
