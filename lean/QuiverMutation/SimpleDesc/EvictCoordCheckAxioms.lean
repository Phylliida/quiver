import QuiverMutation.SimpleDesc.EvictCoordBucket
import QuiverMutation.SimpleDesc.EvictCoordCostD

/-! Axiom check for the LEVICT coordinate sorts (agent LEVICT4a). Only `propext`, `Classical.choice`,
`Quot.sound` may appear. -/

open QuiverMutation.SimpleDesc.EvictCoord

#print axioms Model.coord_fire
#print axioms Model.normId
#print axioms Model.endpoint_pd
#print axioms Model.endpoint_aff
#print axioms Model.tot_aff
#print axioms affData_At
#print axioms move_At
#print axioms affData_Dt
#print axioms move_Dt
#print axioms reach_DS_flipEven
#print axioms coordA_spec
#print axioms coordD_spec
#print axioms coordAt_spec
#print axioms coordDt_spec
#print axioms stepA_val
#print axioms stepA_cost
#print axioms stepA_cost_entrant
#print axioms pos_count_le
#print axioms bucketC_val
#print axioms bucketC_cost
#print axioms bucketC_cost_small
#print axioms rot_eq
#print axioms atSort_bucket
#print axioms stepDC_val
#print axioms stepDC_cost
#print axioms desc_lamD
#print axioms stepDC_cost_entrant
