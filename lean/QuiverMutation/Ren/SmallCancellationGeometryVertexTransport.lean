/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/SmallCancellationGeometryVertexTransport.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.SmallCancellationGeometryRelativeFaces
public import QuiverMutation.Ren.SmallCancellationBandPieces

/-! Exact forward and reverse readings under an injective map of vertex rotations. -/

@[expose] public section

set_option autoImplicit true

namespace Ren

attribute [-simp] Equiv.Perm.iterate_eq_pow -- port: not a simp lemma in the upstream Mathlib

namespace SmallPresentationStatements.RelativeSmallCancellation.Geometry.RibbonLabelling

variable {D E X H : Type*} [Finite D] [Group H]
    {P : RibbonMap D} {Q : RibbonMap E} (L : RibbonLabelling P X H)
    (M : RibbonLabelling Q X H) (f : D → E) (hinj : Function.Injective f)
    (hrot : ∀ d, f (P.rotation d) = Q.rotation (f d))
    (harc : ∀ d, M.arc (f d) = L.arc d)
    (hcorner : ∀ d, M.corner (f d) = L.corner d)

omit [Group H] in
include hinj hrot harc hcorner in
/-- A vertex embedding retains the ordered forward word, independently of its edge pairing. -/
theorem vertexWord_map (d : D) : M.vertexWord (f d) = L.vertexWord d := by
  have hh := PermutationCycles.cycleBoundary_map_injective P.rotation Q.rotation f hinj hrot d
  change (P.vertexBoundary d).map f = Q.vertexBoundary (f d) at hh
  rw [vertexWord, vertexWord, ← hh, List.map_map]
  congr 1
  funext e
  simp only [Function.comp_def, harc, hcorner]

include hinj hrot harc hcorner in
/-- The reverse reading also retains the predecessor's inverse coefficient in its exact order. -/
theorem reverseVertexWord_map (d : D) : M.reverseVertexWord (f d) = L.reverseVertexWord d := by
  have hh := PermutationCycles.cycleBoundary_map_injective P.rotation Q.rotation f hinj hrot d
  have hp : Function.minimalPeriod Q.rotation (f d) = Function.minimalPeriod P.rotation d := by
    have hl := congrArg List.length hh
    simpa only [List.length_map, PermutationCycles.cycleBoundary, List.length_ofFn] using hl.symm
  have hs (e : D) : f (P.rotation.symm e) = Q.rotation.symm (f e) := by
    apply Q.rotation.injective
    rw [← hrot, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hi (k : ℕ) : f (P.rotation.symm^[k] d) = Q.rotation.symm^[k] (f d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hs, ih, Function.iterate_succ_apply']
  simp only [reverseVertexWord, hp]
  apply congrArg List.ofFn
  funext k
  rw [← hi, ← hi, harc, hcorner]
  rfl

end SmallPresentationStatements.RelativeSmallCancellation.Geometry.RibbonLabelling

end Ren
