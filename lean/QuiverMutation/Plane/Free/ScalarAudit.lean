import QuiverMutation.Plane.Free.ScalarParts
/-! Verify that the two cost models cannot be conflated. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Costed

/-- A limitation of the existing conservative *charge*, not a complexity
lower bound for mutation-acyclicity or for any implementation. -/
theorem bit_meter_not_linear (C : ℕ) :
    ∃ B : Mat 2, IsSkew B ∧ C*2^7*((maxAbs B).size+1) < (projectedC B).cost := by
  let h := C * 2^7
  let B : Mat 2 := !![0,(2:ℤ)^h; -(2:ℤ)^h,0]
  refine ⟨B,?_,?_⟩
  · intro i j;fin_cases i <;> fin_cases j <;> simp [B]
  have hi : 2^h ≤ maxAbs B := by
    have p := abs_le_maxAbs B 0 1
    change |(2:ℤ)^h| ≤ _ at p
    rw [abs_of_nonneg (by positivity)] at p;exact_mod_cast p
  have big := Nat.lt_size_self (maxAbs B)
  have w : h < (maxAbs B).size := lt_of_not_ge fun hs => (not_le.mpr big)
    ((Nat.pow_le_pow_right (by decide) hs).trans hi)
  have low : Bit.splitBill 2 (maxAbs B).size ≤ (projectedC B).cost := by
    rw [projectedC,components,cost_bind,cost_tick];exact Nat.le_add_right _ _
  apply lt_of_lt_of_le _ low
  change h * ((maxAbs B).size+1) < _
  have hi' := Nat.mul_lt_mul_of_pos_right w (Nat.succ_pos (maxAbs B).size)
  apply hi'.trans_le
  unfold Bit.splitBill; nlinarith

#print axioms sharp_start
#print axioms loop_pay
#print axioms descent_seven
#print axioms descents_spec
#print axioms all_descents_seven
#print axioms bit_meter_not_linear

private def yes : Mat 3 := !![0,12,-10; -12,0,2;10,-2,0]
private def no : Mat 4 := !![0,0,0,0;0,0,3,-3;0,-3,0,3;0,3,-3,0]
#guard (descents 3 yes).val
#guard 0 < (descents 3 yes).cost
#guard !(descents 4 no).val
#guard (descents 0 (0 : Mat 0)).val
#eval (descents 3 yes).cost
end QuiverMutation.Plane.Free.Scalar
