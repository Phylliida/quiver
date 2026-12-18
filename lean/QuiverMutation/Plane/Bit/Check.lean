import QuiverMutation.Plane.Bit.Degree
import QuiverMutation.Plane.Bit.Word
/-! Audit the component, bit-size and aggregation theorems independently. -/
open Matrix QuiverMutation QuiverMutation.Plane QuiverMutation.Plane.Bit
#print axioms store_fast_eq
#print axioms backed_eq
#print axioms row_cached_eq
#print axioms moment_fast_eq
#print axioms proposal
#print axioms div_cost
#print axioms guard_pair
#print axioms attempt_spec
#print axioms walk_spec
#print axioms epoch_spec
#print axioms reduce_val
#print axioms reduce_cost
#print axioms berk_span
#print axioms col_list
#print axioms Residual.fraction
#print axioms Residual.entry
#print axioms class_cost
#print axioms shift_size
#print axioms shift_len
#print axioms midpoint_safe
#print axioms endpoints_safe
#print axioms query_val
#print axioms query_cost
#print axioms cert_cost
#print axioms cache_cheap
#print axioms onOrder_cost
#print axioms tree_cost
#print axioms det_cost
#print axioms part_cost
#print axioms components_cost
#print axioms directC_val
#print axioms directC_iff
#print axioms cell_degree
#print axioms directC_bit_bound
#print axioms direct_in_P

namespace QuiverMutation.Plane.Bit.Regression

def triangle (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
def trial (B : Mat 3) (expected : Bool) :=
  let x := directC B
  x.val == expected && decide (0 < x.cost) && decide (x.cost ≤ bitFactor * (6+(maxAbs B).size)^67)
#guard (directC (0 : Mat 0)).val
#guard (directC (0 : Mat 2)).val
#guard trial (triangle 1 1 1) true
#guard trial (triangle 2 1 1) true
#guard trial (triangle 2 2 2) false
#guard trial (triangle 1 1 0) true
-- Both inputs enter the indefinite branch. First: nonidentity order, zeros.
#guard trial (triangle 3 1 3) true
#guard trial (triangle 3 3 3) false
-- A rational root of 1−3t+2t², evaluated exactly on the root and on both sides.
#guard (queryC 2 8 4 4 [1,-3,2] [-1,1]).val = 0
#guard (queryC 2 8 4 4 [1,-3,2] [-3,2]).val = -1
#guard (queryC 2 8 4 4 [1,-3,2] [-1,2]).val = 1

def q (x : Vec 2) : Costed SignType := ⟨if x 0 < 0 then -1 else if x 0 = 0 then 0 else 1,1⟩
#guard (divC q ![5,0] ![1,0] 32).val = some 5
#guard (divC q ![5,0] ![1,0] 2).val = none
#guard (divC q ![5,0] ![1,0] 32).cost > 2
#guard (divC q ![5,0] ![1,0] 32).cost ≤ Nat.size 64 + 2
end QuiverMutation.Plane.Bit.Regression
