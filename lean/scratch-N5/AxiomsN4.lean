import QuiverMutation.WordProblem.BaseGroup
import QuiverMutation.WordProblem.Defs

open WordProblem

#print axioms tt_eq
#print axioms commute_XY
#print axioms θ_tt
#print axioms θ_T0
#print axioms θ_X
#print axioms θ_Y
#print axioms θ_injective
#print axioms mem_Cl_iff
#print axioms of_mem_Cl_iff
#print axioms map_mem_Cl_iff
#print axioms mem_TS_iff
#print axioms tt_mem_TS
#print axioms θ_mem_TS_iff
#print axioms θ_mem_TS_iff_of_preimage
#print axioms liftG_T0
#print axioms liftG_X
#print axioms liftG_Y
#print axioms hom_ext_G
#print axioms ModMachine.tgt_right_eq_aff

-- N6-style usage: goodness of T_Halting for an R-quadruple
example (mm : ModMachine) (a b c : ℕ) (hq : (a, b, c, Turing.Dir.right) ∈ mm.quads) (g : G) :
    θ mm.M mm.M a b g ∈ TS mm.Halting ↔ θ ((mm.M : ℤ) ^ 2) 1 c 0 g ∈ TS mm.Halting := by
  have hM : (mm.M : ℤ) ≠ 0 := by exact_mod_cast mm.M_pos.ne'
  refine θ_mem_TS_iff_of_preimage _ hM hM (pow_ne_zero 2 hM) one_ne_zero ?_ g
  have h := mm.src_preimage_halting hq
  rw [ModMachine.src_eq_aff, ModMachine.tgt_right_eq_aff] at h
  exact h

-- N6-style: θ on tt agrees with src
example (mm : ModMachine) (q : ℕ × ℕ × ℕ × Turing.Dir) (w : ℤ × ℤ) :
    θ mm.M mm.M q.1 q.2.1 (tt w.1 w.2) = tt (mm.src q w).1 (mm.src q w).2 :=
  θ_tt_aff _ _ _ _ w

-- N7-style: tt_eq matches evalW_tWord under a hom
example {Q : Type} [Group Q] (n : ℕ) (f : G →* Q) (α β : ℕ) :
    f (tt α β) = evalW (genFun (f T0) (f X) (f Y) (fun _ : Fin n => 1) 1) (tWord n α β) := by
  rw [evalW_tWord, tt_eq]
  simp
