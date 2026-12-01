import QuiverMutation.KLR.GroupTheory.CoprodILemmas
import QuiverMutation.KLR.GroupTheory.HNNLemmas
import QuiverMutation.KLR.GroupTheory.MultipleHNN.FlatUniqueness

/-
Backported from https://github.com/32805433/Adian-Rabin, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185,
original path `GroupUndecidability/GroupTheory.lean`. MIT License, © 2026 Qiuyu Ren (see `QuiverMutation/KLR/LICENSE`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits.
-/

set_option autoImplicit true

/-! Shared group-theoretic infrastructure used by the constructions. -/
