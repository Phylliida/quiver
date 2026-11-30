import QuiverMutation.Tang.GMat
abbrev Kp (K : Type*) := K × Bool
abbrev Fr (K R : Type*) := K ⊕ R
abbrev Gad (K R : Type*) := (Fr K R × Fr K R) × Fin 4
abbrev Act (K R : Type*) := Kp K ⊕ Gad K R
abbrev I6 (K R : Type*) := Act K R ⊕ Fr K R
variable {K R : Type*} [DecidableEq K] [DecidableEq R] [Fintype K] [Fintype R]
instance instDecEqI6 : DecidableEq (I6 K R) := instDecidableEqSum
example : DecidableEq (I6 K R) := inferInstance
example : Fintype (I6 K R) := inferInstance
example (ks : List (I6 K R)) (B : Matrix (I6 K R) (I6 K R) ℤ) : Matrix (I6 K R) (I6 K R) ℤ := Tang.gmutateSeq ks B
