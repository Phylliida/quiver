import QuiverMutation.WordProblem.PowerPresStd
import QuiverMutation.Exec.StdMachines
#print axioms StdSim.simStd_c_lt
#print axioms StdSim.cmax_simStd
#print axioms StdSim.presRelsP_simStd_length
#print axioms StdSim.isTrivial_commWordP_std
example : (WordProblem.presRelsP (StdSim.simStd Exec.antihydraTM)).length = 186 := by
  rw [StdSim.presRelsP_simStd_length]; decide
