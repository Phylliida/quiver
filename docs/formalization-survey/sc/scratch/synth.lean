import Mathlib
#synth AddCommGroup (Lex (Fin 3 → Lex (Fin 3 → ℤ)))
#synth LinearOrder (Lex (Fin 3 → Lex (Fin 3 → ℤ)))
#synth IsOrderedAddMonoid (Lex (Fin 3 → Lex (Fin 3 → ℤ)))
example (n : ℕ) : IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ))) := inferInstance
