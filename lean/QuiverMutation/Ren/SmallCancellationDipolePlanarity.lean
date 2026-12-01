/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/SmallCancellationDipolePlanarity.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.SmallCancellationDipolePlanarBands
public import QuiverMutation.Ren.SmallCancellationGeometryCorridorEndpointsEuler

/-!
# Full-row dipole deletion preserves spherical Euler characteristic

The actual matched-row cuts form a spherical band ribbon. Suppressing all its moving
corridors and discarding closed bands gives precisely the previously defined deletion,
including its original remaining cyclic row orders and first-return edge pairing.
-/

@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.RelativeSmallCancellation.Geometry.BasedRowRibbon.Dipole

variable {O X Q : Type} [Group Q] {words : O → List (SignedLetter X)}
    {q : FreeGroup X →* Q} {P : BasedRowRibbon words q} (D : P.Dipole)

theorem deletionRibbon_corridor (d : D.CutDarts) (hd : D.deletionBands.corridor d ≠ d) :
    D.deletionRibbon.rotation d = D.deletionBands.corridor d := by
  rcases d with d | (d | d)
  · exact (hd rfl).elim
  · rfl
  · rfl

variable [Finite O]

/-- A genuine full-row dipole can be deleted without introducing a positive-genus component. -/
theorem delete_euler (hplanar : P.map.EulerEquality) : D.delete.map.EulerEquality := by
  classical
  let := Fintype.ofFinite D.CutDarts
  have hh := D.deletionBands.endpointRibbon_euler D.deletionRibbon (fun _ ↦ rfl)
    D.deletionRibbon_corridor (D.deletionRibbon_euler hplanar)
  apply (D.delete.map.relabel_euler_iff
    (D.deletionBands.endpointRibbon D.deletionRibbon D.deletionRibbon_corridor)
    D.retainedEndpoints ?_ ?_).mpr hh
  · intro d
    change D.retainedEndpoints (D.retainedEndpoints.symm
      (D.deletionBands.endpointPairing (D.retainedEndpoints d))) = _
    exact D.retainedEndpoints.apply_symm_apply _
  · intro d
    apply Subtype.ext
    rfl

end SmallPresentationStatements.RelativeSmallCancellation.Geometry.BasedRowRibbon.Dipole

end Ren
