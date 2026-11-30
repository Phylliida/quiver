import QuiverMutation.Tang.Unfreeze
import QuiverMutation.Tang.Gadget
#check @dvd_antisymm_of_normalize_eq
#check @Int.nonneg_of_normalize_eq_self
#check @Fintype.exists_ne_of_one_lt_card
#check @Finset.exists_ne_zero_of_sum_ne_zero
#check @Finset.le_sup
#check @Int.natAbs_le
abbrev I7 (K R : Type*) := Tang.I6 K R ⊕ Tang.Tri (Tang.Fr K R)
variable {K R : Type*} [DecidableEq K] [DecidableEq R]
example : DecidableEq (I7 K R) := inferInstance
example : DecidableEq (Tang.Act K R) := inferInstance
