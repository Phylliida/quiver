import Lake
open Lake DSL

package «quiverMutation» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "2f9133abd9b05667d66a6f624311c5f5e6868ab7"

@[default_target]
lean_lib «QuiverMutation» where
  globs := #[.andSubmodules `QuiverMutation]

/-- Opt-in library with very expensive kernel-checked certificates (FN Prop 16.12 for `E_6,7,8^(1,1)`, about
10 CPU-hours). Not built by default; build with `lake build QuiverMutationHeavy`. -/
lean_lib «QuiverMutationHeavy» where
  globs := #[.andSubmodules `QuiverMutationHeavy]

lean_exe group2quiver where
  root := `QuiverMutation.Exec.Group2Quiver

lean_exe group2quiverS where
  root := `QuiverMutation.Exec.Group2QuiverS

lean_exe collatzquiver where
  root := `QuiverMutation.Exec.ExportCollatz
