import Mathlib

open Turing

#check @Nat.Partrec.Code.eval
#check @Nat.Partrec.Code.eval_part
#check @Nat.Partrec.Code.exists_code
#check (inferInstance : Denumerable Nat.Partrec.Code)
#check @Nat.Partrec'.part_iff₁
#check @Turing.ToPartrec.Code.exists_code
#check @Turing.PartrecToTM2.tr
#check @Turing.PartrecToTM2.init
#check @Turing.PartrecToTM2.tr_eval
#check @Turing.PartrecToTM2.tr_supports
#check @Turing.PartrecToTM2.trList
#check @Turing.PartrecToTM2.trNat
#check @Turing.PartrecToTM2.codeSupp
#check @Turing.TM2to1.tr
#check @Turing.TM2to1.trInit
#check @Turing.TM2to1.tr_eval_dom
#check @Turing.TM2to1.tr_supports
#check @Turing.TM2to1.trSupp
#check @Turing.TM1to0.tr
#check @Turing.TM1to0.tr_eval
#check @Turing.TM1to0.tr_supports
#check @Turing.TM1to0.trStmts
#check @Turing.TM0.Machine.map
#check @Turing.TM0.Machine.map_respects
#check @Turing.TM0.map_init
#check @StateTransition.tr_eval_dom
#check @StateTransition.mem_eval
#check @StateTransition.reaches_total
#check @REPred
#check @Computable₂
#check @ComputablePred
#check @ManyOneReducible
#check @Primrec.nat_strong_rec
#check @Primrec.list_append
#check @Primrec.list_reverse
#check @Primrec.list_map
#check @Primrec.list_length
#check @Primrec.list_getD
#check @Primrec.list_foldr
#check @Primrec.list_foldl
#check @Primrec.nat_div
#check @Primrec.nat_mod
#check @Primrec₂.natPair
#check @Primrec.encode
#check @Primrec.list_replicate
#check @Primrec.list_cons
#check @Primrec.nat_add
#check @Primrec.nat_mul
#check @Primrec.ite
#check @Computable.comp₂
#check @Primrec.to_comp
#check @Nat.bits
#check (inferInstance : Primcodable (Fin 5 × Bool))
#check (inferInstance : Primcodable (List (Fin 5 × Bool)))
#print REPred
#check @Turing.PartrecToTM2.K'
#check (inferInstance : Fintype Turing.PartrecToTM2.Γ')
example : Fintype Turing.PartrecToTM2.K' := inferInstance
