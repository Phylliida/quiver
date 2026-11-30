import QuiverMutation.WordProblem.Defs
import QuiverMutation.WordProblem.ModMachine

open WordProblem

#print axioms isTrivial_iff_mk
#print axioms evalW_invWord
#print axioms evalW_tWord
#print axioms evalW_commWord
#print axioms evalW_conjW
#print axioms evalW_kComm
#print axioms gen_cases
#print axioms genFun_gR
#print axioms genFun_gK
#print axioms ModMachine.mem_quads
#print axioms ModMachine.step_src
#print axioms ModMachine.step_decomp
#print axioms ModMachine.halting_src_iff
#print axioms ModMachine.zero_mem_halting
#print axioms ModMachine.step_nonneg

-- computability sanity checks
#eval commWord 2 1 1
#eval conjW (gR (n := 2) 1) (tWord 2 1 0) (tWord 2 0 1)
#eval kComm (gR (n := 3) 2)

def toyMM : ModMachine where
  M := 3
  δ a b := if a = 1 ∧ b = 2 then some (4, .right) else if a = 2 then some (0, .left) else none
  M_pos := by decide
  δ00 := by decide

#eval toyMM.quads.length
#eval toyMM.step (7, 5)   -- 7 = 2*3+1, 5 = 1*3+2 : quadruple (1,2,4,R) -> (2*9+4, 1) = (22, 1)
#eval toyMM.step (-1, 0)  -- -1 = -1*3 + 2 : (2,0,0,L) -> (-1, 0*9+0) = (-1, 0)

-- consistency with the N4 affine maps: θ M N a b has affine map w ↦ (M*w.1 + a, N*w.2 + b)
example (mm : ModMachine) (a b c : ℕ) (D : Turing.Dir) (w : ℤ × ℤ) :
    mm.src (a, b, c, D) w = ((mm.M : ℤ) * w.1 + a, (mm.M : ℤ) * w.2 + b) := rfl
