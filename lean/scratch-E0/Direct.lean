import QuiverMutation.Exec.PerProgram
open Exec WordProblem Tang
set_option profiler true
#eval sizesDef toyT
#eval (simMachine antihydra).quads.length
#eval (presRels (simMachine antihydra)).length
