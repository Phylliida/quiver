import QuiverMutation.Tang.REMutEquiv

open Tang QuiverMutation

#print axioms primrec_int_toSum
#print axioms primrec_int_ofSum
#print axioms primrec_int_neg
#print axioms primrec_int_add
#print axioms primrec_int_sub
#print axioms primrec_int_mul
#print axioms primrec_int_pos
#print axioms primrec_int_sum
#print axioms primrec_finMatMul
#print axioms primrec_mutate
#print axioms primrec_mutateSeq
#print axioms mutEquiv_iff_test
#print axioms rePred_mutEquiv

def Bt : Mat 2 := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
#eval mutEquivTest Bt Bt (encodeWP 2 ([], id))                     -- true
#eval mutEquivTest Bt (mutate 0 Bt) (encodeWP 2 ([0], id))         -- true
#eval mutEquivTest Bt (mutate 0 Bt) (encodeWP 2 ([], id))          -- false
#eval mutEquivTest Bt (relabel (Equiv.swap 0 1) Bt) (encodeWP 2 ([], ⇑(Equiv.swap (0 : Fin 2) 1)))  -- false? relabel π B' with π = swap: need B = relabel σ B'
