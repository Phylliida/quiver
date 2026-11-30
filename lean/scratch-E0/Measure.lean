import QuiverMutation.Exec.PerProgram
open Exec WordProblem Tang
set_option profiler true
def toyRels := presRels (simMachine toyT)
#eval let g := gList toyRels; ((g.map List.length).foldl max 0, (g.map List.length).sum)
#eval let r := presRels (simMachine antihydra); ((r.map List.length).foldl max 0, (r.map List.length).sum)
#eval (allGens 37).map Gen.idx |>.foldl max 0
def longest : GWord ((simMachine toyT).quads.length + 4) :=
  (gList toyRels).foldl (fun acc w => if w.length > acc.length then w else acc) []
#eval longest.length
#eval (wmat (longest.take 8)) 0 0
#eval (wmat (longest.take 12)) 0 0
#eval (wmat (longest.take 16)) 0 0
