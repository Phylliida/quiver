/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Simulator/Recognition/CoefficientTransport.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Simulator.Recognition.BCoefficients
public import QuiverMutation.Ren.UniversalGroup.Simulator.Recognition.FiniteRank.NormalForms

@[expose] public section

set_option autoImplicit true

namespace Ren

/-! Coefficient factorizations in the rebased simulator, specialized to Valiev codes. -/

namespace UniversalGroup.SimulatorCoefficientTransport

open SimulatorIntersectionB BorisovCStage

noncomputable section
set_option maxHeartbeats 800000

variable (G : PreparedInput) (D : ValievDatum G)

abbrev attaching := SimulatorModel.qSubgroup D.toCodeWords D.F_support D.E_support
abbrev marker := SimulatorDModel.marker D.toCodeWords D.F_support D.E_support
abbrev left := TwistedCentralizer.left (attaching G D) (marker G D)
abbrev right := TwistedCentralizer.right (attaching G D) (marker G D) (f G D)
abbrev phi := UniversalGroup.rangeEquiv (left G D) (right G D)
  (TwistedCentralizer.left_injective _ _) (TwistedCentralizer.right_injective _ _ _)
abbrev Rebased := SimulatorDModel.Rebased D.toCodeWords D.F_support D.E_support
abbrev toLiteral : Rebased G D →* (simulatorL D.toCodeWords).Group :=
  SimulatorDModel.toLiteral D.toCodeWords D.F_support D.E_support
abbrev coefficients := SimulatorDModel.coefficients D.toCodeWords D.F_support D.E_support

theorem left_coefficient_factorization (b a : FStage G D)
    (ha : a ∈ coefficients G D) (h : b⁻¹ * a ∈ (left G D).range) :
    ∃ u v : Core G D, u ∈ CD G D ∧ v ∈ CE G D ∧
      b = ofCore G D (u * pCore G D * v * (pCore G D)⁻¹) :=
  HigmanSimulatorB.left_coefficient_factorization (finiteRankData G D) b a ha h

theorem right_coefficient_factorization (b a : FStage G D)
    (ha : a ∈ coefficients G D) (h : b⁻¹ * a ∈ (right G D).range) :
    ∃ u v : Core G D, u ∈ CD G D ∧ v ∈ CE G D ∧
      b = (f G D)⁻¹ * ofCore G D (u * pCore G D * v * (pCore G D)⁻¹) * f G D :=
  HigmanSimulatorB.right_coefficient_factorization (finiteRankData G D) b a ha h

end

end UniversalGroup.SimulatorCoefficientTransport

end Ren
