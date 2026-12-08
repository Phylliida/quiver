import QuiverMutation.TangNP.Main

/-! Axiom check for the strong NP-hardness formalization (agent NPH). Expected: only `propext`,
`Classical.choice`, `Quot.sound`. Also a small evaluation showing `tangReduce` is computable. -/

open TangNP

#print axioms tang_strong_np
#print axioms tangReduce_correct
#print axioms X3C.main_no
#print axioms X3C.main_yes
#print axioms X3C.run_coverWord
#print axioms tangReduce_order_main
#print axioms X3C.X_entry_le
#print axioms X3C.Y_entry_le
#print axioms tangReduceC_val
#print axioms tangReduceC_cost
#print axioms unarySize_le
#print axioms no_direction
#print axioms tracked_closed
#print axioms excursion
#print axioms pingpong
#print axioms ell_Psi
#print axioms unfreeze_forward_perm
#print axioms X3C.isExactCover_iff

/-- A YES instance: `E = {0,1,2}`, triples `{0,1,2}`, `{0,1,2}`. -/
def exYes : X3C := ⟨1, [{0, 1, 2}, {0, 1, 2}], by decide⟩

-- Order `N = m + 21K + 12 = 7 + 21 + 12 = 40`.
#eval (tangReduce exYes).1
-- First row of the source (control `u_0`): `0` to controls, `-a/2 = -8` to the clones, `a = 16` to `q`.
#eval (toRows (tangReduce exYes).2.1).head?
