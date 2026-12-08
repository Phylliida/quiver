import QuiverMutation.SignCoh.Par
example (n : ℕ) : IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ))) := inferInstance
example (n : ℕ) : IsOrderedAddMonoid (Lex (Fin n → ℤ)) := inferInstance
example (n : ℕ) : LinearOrder (Lex (Fin n → Lex (Fin n → ℤ))) := inferInstance
