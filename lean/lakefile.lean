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

lean_exe group2quiver where
  root := `QuiverMutation.Exec.Group2Quiver

lean_exe group2quiverS where
  root := `QuiverMutation.Exec.Group2QuiverS

lean_exe collatzquiver where
  root := `QuiverMutation.Exec.ExportCollatz
