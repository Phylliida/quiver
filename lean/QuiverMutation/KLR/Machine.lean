import QuiverMutation.KLR.Machine.FixedTuringMachine
import QuiverMutation.KLR.Machine.SupportedTM1Thue

/-
Backported from https://github.com/32805433/Adian-Rabin, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185,
original path `GroupUndecidability/Machine.lean`. MIT License, © 2026 Qiuyu Ren (see `QuiverMutation/KLR/LICENSE`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits.
-/

set_option autoImplicit true

/-! Machine models and the finite-alphabet reductions used by the Thue construction. -/
