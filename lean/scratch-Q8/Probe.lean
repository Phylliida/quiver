import Mathlib
#check @FreeGroup.invRev
#print FreeGroup.invRev
#check @FreeGroup.inv_mk
#check @FreeGroup.mul_mk
#check @FreeGroup.of
#check @Matrix.SpecialLinearGroup.coe_mul
#check @ZMod.intCast_eq_intCast_iff'
#check @Set.smul_set_subset_iff
#check @Matrix.det_fin_two
#check @Matrix.det_fin_two_of
#check @Matrix.mulVec_mulVec
#check @Matrix.SpecialLinearGroup.coe_one
#check @Matrix.adjugate_mul
#check @FreeGroup.mk_append
example : FreeGroup.of (3 : ℕ) = FreeGroup.mk [(3, true)] := rfl
