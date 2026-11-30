import QuiverMutation.Exec.PerProgram
open Exec
#synth DecidableEq StdEntry
#synth DecidableEq (List StdEntry)
#synth DecidableEq (ℕ × List StdEntry)
#synth DecidableEq (Option (ℕ × ℕ × List StdEntry))
set_option synthInstance.maxSize 1024 in
#synth DecidableEq (Option (ℕ × ℕ × List StdEntry))
