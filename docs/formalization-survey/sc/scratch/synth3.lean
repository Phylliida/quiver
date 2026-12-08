import QuiverMutation.SignCoh.Par
instance lexLexOrd (n : ℕ) : @IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ)))
    (@AddCommGroup.toAddCommMonoid _ instAddCommGroupLex)
    (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ Pi.Lex.linearOrder)) where
  add_le_add_left a b h c := (inferInstance : IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ)))).add_le_add_left a b h c
noncomputable def foo {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (x : Γ) : Γ := x
noncomputable example (n : ℕ) (x : Lex (Fin n → Lex (Fin n → ℤ))) := foo x
