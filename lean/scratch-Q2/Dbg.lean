import QuiverMutation.Tang.GMat
abbrev Kp (K : Type*) := K × Bool
abbrev Fr (K R : Type*) := K ⊕ R
abbrev Gad (K R : Type*) := (Fr K R × Fr K R) × Fin 4
abbrev Act (K R : Type*) := Kp K ⊕ Gad K R
abbrev I6 (K R : Type*) := Act K R ⊕ Fr K R
variable {K R : Type*} [DecidableEq K] [DecidableEq R]
example : DecidableEq (Kp K) := inferInstance
example : DecidableEq (Fr K R) := inferInstance
example : DecidableEq (Gad K R) := inferInstance
example : DecidableEq (Act K R) := inferInstance
example : DecidableEq (I6 K R) := inferInstance
example : DecidableEq (I6 K R) := instDecidableEqSum
set_option synthInstance.maxSize 1024 in
example : DecidableEq (I6 K R) := inferInstance
