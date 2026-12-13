import QuiverMutation.Irrational.Main

namespace Persistent.Gen
open Matrix Tang QuiverMutation QuiverMutation.PolyArea
noncomputable section

def Cg (m : ℤ) : Mat 4 := !![0,2*m,0,-(2*m); -(2*m),0,2*m,0; 0,-(2*m),0,2*m; 2*m,0,-(2*m),0]

lemma mut02 {m : ℤ} (hm : 0 < m) : gmutateSeq [0,2] (Cg m) = -Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmutateSeq, gmutate, Cg, pos] <;> omega
lemma mut13 {m : ℤ} (hm : 0 < m) : gmutateSeq [1,3] (-Cg m) = Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmutateSeq, gmutate, Cg, pos] <;> omega
lemma mutT {m : ℤ} (hm : 0 < m) : gmutateSeq T (Cg m) = Cg m := by
  rw [show T = [0,2] ++ [1,3] from rfl, gmutateSeq_append, mut02 hm, mut13 hm]

lemma rot {m : ℤ} (hm : 0 < m) (a b : ℝ) :
    walk ⟨Cg m, sq a b⟩ T = ⟨Cg m, sq (2*m*b-a) ((4*m^2-1)*b-2*m*a)⟩ := by
  unfold walk; rw [mutT hm]; congr 1
  have p1 : pos (2*m) = 2*m := max_eq_left (by omega)
  have p2 : pos (-(2*m)) = 0 := max_eq_right (by omega)
  have e2 : gmutate 2 (gmutate 0 (Cg m)) = -Cg m := mut02 hm
  have r2 : ∀ j, gmutate 0 (Cg m) 2 j = Cg m 2 j := gmutate_row_of_zero (by decide) (by simp [Cg])
  have r3 : ∀ j, gmutate 1 (-Cg m) 3 j = (-Cg m) 3 j := gmutate_row_of_zero (by decide) (by simp [Cg])
  simp only [T, rtransportSeq, e2]
  simp only [rtransport, Fin.sum_univ_four, r2, r3]
  funext i; fin_cases i <;> simp [Cg, sq, Function.update, p1, p2] <;> ring
end
end Persistent.Gen
