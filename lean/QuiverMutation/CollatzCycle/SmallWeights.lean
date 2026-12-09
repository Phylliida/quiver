import QuiverMutation.CollatzCycle.Centered
import QuiverMutation.CollatzCycle.SmallWeightsCert
import QuiverMutation.NormRoute.QuiverN3
import QuiverMutation.Tang.Sanov

/-!
# The 134-vertex cycle pair with smaller arrow multiplicities

The centered presentation shortens the relators and the query. The certificate
uses shorter words, and the faithful representation sends the free generators
to the lower elementary shear and a power of it times the negative upper shear.
-/

namespace CollatzCycle.SmallWeights

open Centered NormRoute Tang QuiverMutation Matrix

/-- The norm words of the centered presentation. -/
def normals := GN presentation words

/-- The second letter is `T⁻²` times the negative upper shear. -/
def representation := repSanovShift (-2)

def frame : Fin 33 → V4 → ℤ := representation.vJ normals

def pairing : Matrix (Fin 33 × Bool) (Fin 33 × Bool) ℤ := EmatS frame σtri

private theorem frame0 : frame 0 = vec2 1 := rfl

private theorem frame1 : frame 1 = vec2 !![1, 0; 4, 1] := by
  change vec2 (representation.wmat [(0, true)]) = _
  rw [RepJ.wmat, List.map_singleton, List.prod_singleton]
  exact congrArg vec2 (repSanovShift_mat0 (-2))

private theorem frame2 : frame 2 = vec2 !![1, -4; -8, 33] := by
  change vec2 (representation.wmat [(1, true)]) = _
  rw [RepJ.wmat, List.map_singleton, List.prod_singleton]
  exact congrArg vec2 repSanovShift_negTwo_mat1

private theorem frame3 : frame 3 = vec2 !![1, -4; 8, -31] := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

private theorem frame_hyp : FrameHyp 33 frame := by
  refine representation.frameHyp_vJ (G := normals) (by decide) ?_
  intro z hz
  change ∀ i : Fin 33, bil z (frame i) = 0 at hz
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  rw [frame0] at h0
  rw [frame1] at h1
  rw [frame2] at h2
  rw [frame3] at h3
  simp [Tang.bil, vec2] at h0 h1 h2 h3
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith

private theorem pairing_admissible : AdmE frame pairing := admE_tri frame_hyp

private theorem pairing_injective : ∀ z, pairing *ᵥ z = 0 → z = 0 := by
  refine EmatS_tri_inj frame_hyp (by decide) (by decide) ?_ ?_ ?_
  · change 0 < bil (frame 0) (frame 1)
    rw [frame0, frame1]
    decide
  · change 0 < bil (frame 0) (frame 2)
    rw [frame0, frame2]
    decide
  · change 0 < bil (frame 1) (frame 2)
    rw [frame1, frame2]
    decide

/-- The two quivers differ in their data rows, which are moved by this isometry. -/
def queryMatrix : Matrix (Fin 2) (Fin 2) ℤ := representation.wmat (zW words query)

/-- The source quiver with 134 vertices. -/
def source : Mat 134 := quiverOfSC3E pairing fun c => fRow frame (Y3 c)

/-- The target quiver with 134 vertices. -/
def target : Mat 134 := quiverOfSC3E pairing (YofP3 frame queryMatrix)

theorem source_skew : IsSkew source := quiverOfSC3E_skew _ frame_hyp pairing_admissible _

theorem target_skew : IsSkew target := quiverOfSC3E_skew _ frame_hyp pairing_admissible _

/-- The two smaller-weight quivers are mutation equivalent iff a nontrivial positive cycle exists. -/
theorem collatzCycle_iff_mutEquiv : NontrivialCollatzCycle ↔ MutEquiv source target := by
  rw [← query_trivial_iff, normThm presentation words words_windows words_reduced query,
    representation.mem_NJ_iff_refl2 0 (repSanovShift_mat0 (-2)) (hasGensJ_TLN presentation words) _
      (expQ_zW words query)]
  exact refl2_iff_mutEquivSC3E frame_hyp pairing_admissible pairing_injective (by decide)
    (representation.vJ_mod4 normals) ⟨0, frame0⟩ _ _ (representation.lamJ_mul_inv _)
    (representation.lamJ_inv_mul _) (representation.lamJ_mod4 _) (lam_iso _ (representation.det_wmat _))

end CollatzCycle.SmallWeights
