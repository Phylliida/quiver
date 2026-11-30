import Mathlib
import QuiverMutation.Basic

open Matrix

#check @FreeGroup.injective_lift_of_ping_pong
#check @Monoid.CoprodI.lift_injective_of_ping_pong
#check @FreeGroup.lift
#check @FreeGroup.mk
#check @FreeGroup.ext_hom
#check @FreeGroup.map
#check @FreeGroup.closure_range_of
#check @FreeGroup.induction_on
#check @Subgroup.normalClosure
#check @Subgroup.normalClosure_le_normal
#check @Subgroup.subset_normalClosure
#check @Subgroup.normalClosure_normal
#check @Subgroup.Normal.comap
#check @Subgroup.mem_center_iff
#check @Subgroup.center
#check @QuotientGroup.eq_one_iff
#check @QuotientGroup.ker_mk'
#check @QuotientGroup.rightRel
#check @QuotientGroup.rightRel_apply
#check @Submonoid.exists_list_of_mem_closure
#check @Subgroup.closure_induction
#check @MulEquiv.prodComm
#check @Matrix.adjugate_fin_two
#check @Matrix.adjugate_mul_distrib
#check @Matrix.SpecialLinearGroup
#check @CongruenceSubgroup.Gamma
#check @CongruenceSubgroup.Gamma_mem
#check @Primrec.dom_finite
#check @Primrec.fin_curry
#check @Primrec.fin_curry₁
#check @Primrec.list_foldl
#check @Partrec.rfind
#check @Nat.rfind_dom
#check @Partrec.dom_re
#check @Nat.Partrec.Code.exists_code
#check @ComputablePred.halting_problem
#check @ComputablePred.computable_of_manyOneReducible
#check @Primrec.decode
#check @Primrec.option_casesOn
#check @Primrec.eq
#check @Primrec.to_comp
#check @finSumFinEquiv
#check @finProdFinEquiv
#check @finTwoEquiv
#check @Matrix.reindex
#check @Finset.gcd_dvd
#check @Finset.dvd_gcd
#check @Equiv.Perm.sumCongr
#check @Equiv.sumCongr
#check @PresentedGroup
#check @Int.natAbs
#check @Monoid.CoprodI.Word.equiv
#check @Equiv.Perm.subtypePerm
#check @Computable.comp₂
#check @Computable₂.comp
#check @REPred
#check @Primrec.list_map
#check @Primrec.sumCasesOn

instance (N : ℕ) : Primcodable (QuiverMutation.Mat N) := Primcodable.finArrow

example : Primcodable ℤ := inferInstance
example : Primcodable (List (Fin 3 × Bool)) := inferInstance

-- SL2 action on vectors?
example : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (Fin 2 → ℤ) := inferInstance

-- computability of a def using finSumFinEquiv
def testE : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv
#eval testE.symm 3
def testP : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv
#eval testP.symm 4
