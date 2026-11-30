import QuiverMutation.WordProblem.PowerPres
import QuiverMutation.Exec.StdMachines
import QuiverMutation.WordProblem.SimulateStd
#print axioms WordProblem.isTrivial_presRelsP_iff
#print axioms WordProblem.isTrivial_commWordP
#print axioms WordProblem.presRelsP_length
open WordProblem in
#eval let mm := StdSim.simStd Exec.antihydraTM
  (mm.M, cmax mm, nE mm, kP mm, (presRelsP mm).length, ((presRelsP mm).map List.length).foldr max 0)
