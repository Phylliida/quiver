import QuiverMutation.Tang.Main
open QuiverMutation Tang

-- INTERFACE.md Track Q statements, restated verbatim
example : IsSkew tangB0 := tangB0_skew
example (c : Nat.Partrec.Code) (n : ℕ) : (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n) := tangQuiver_spec c n
example : Computable₂ tangQuiver := tangQuiver_computable
example : ¬ ComputablePred (fun B : Mat tangN => MutEquiv tangB0 B) := mutEquiv_undecidable
example : REPred (fun B : Mat tangN => MutEquiv tangB0 B) ∧
    ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (fun B : Mat tangN => MutEquiv tangB0 B) := mutEquiv_reComplete
example : ∃ (N : ℕ) (B₀ : Mat N), IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B) :=
  exists_undecidable_source

-- the definitions the statements rest on
#print QuiverMutation.mutate
#print QuiverMutation.mutateSeq
#print QuiverMutation.relabel
#print MutEquiv
#print QuiverMutation.IsSkew

#print axioms tangB0_skew
#print axioms tangQuiver_spec
#print axioms tangQuiver_computable
#print axioms mutEquiv_undecidable
#print axioms mutEquiv_reComplete
#print axioms exists_undecidable_source
