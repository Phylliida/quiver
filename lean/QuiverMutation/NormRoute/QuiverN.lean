import QuiverMutation.NormRoute.NormFwd
import QuiverMutation.NormRoute.OddInj
import QuiverMutation.SmallCancel.QuiverJ

/-!
# The `r + 6` norm-route quiver instance (norm route, N3)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. The normals are `[] :: TLN rels ξ` (`1, T, G, T⁴G, acd, adc, q_r T`), so
`m = r + 6` and the stage-2 quivers have `4m + 4 = 4r + 28` vertices. For odd `r` (Collatz `r = 7`, KLR `r = 9`) the
count `m` is odd, and the pairing matrix is `EN = EmatS v σtri` (`OddInj.lean`), injective for every such `v`.

* `span_GN`: the head normals `1, T, G, T⁴G` span (`bil` is nondegenerate);
* `A₀₁ = 2`, `A₀₂ = 2`, `A₁₂ = 66` (`amat01`, `amat02`, `amat12`);
* **`isTrivial_iff_mutEquivN`**: for any presentation with an odd number of relators and certificate words `ξ`
  (`WinHyp` for the doubled family, reduced), `u = 1 ↔ srcN ∼ tgtN u` on `4(r + 6) + 4` vertices.
-/

namespace NormRoute

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ Tang QuiverMutation Matrix
  WordProblem

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

/-- The words `[] :: TLN`. -/
def GN : List W2 := [] :: TLN rels ξ

/-- The normals. -/
def vN : Fin (GN rels ξ).length → V4 → ℤ := repF2.vJ (GN rels ξ)

/-- The pairing matrix. -/
def EN : Matrix (Fin (GN rels ξ).length × Bool) (Fin (GN rels ξ).length × Bool) ℤ := EmatS (vN rels ξ) σtri

/-- Source rows. -/
def XN : V4 → Fin (GN rels ξ).length × Bool → ℤ := fun a => fRow (vN rels ξ) (Pi.single a 1)

/-- The target matrix `Λ(ρ z_u, 1)`. -/
def LN (u : Word k) : Matrix V4 V4 ℤ := Lam (repF2.wmat (zW ξ u)) 1

/-- Target rows. -/
def YN (u : Word k) : V4 → Fin (GN rels ξ).length × Bool → ℤ :=
  fun a => fRow (vN rels ξ) (LN ξ u *ᵥ Pi.single a 1)

/-- The source quiver. -/
def srcN : Mat (NSC2of (GN rels ξ).length) := quiverOfSC2E (EN rels ξ) (XN rels ξ)

/-- The target quiver of `u`. -/
def tgtN (u : Word k) : Mat (NSC2of (GN rels ξ).length) := quiverOfSC2E (EN rels ξ) (YN rels ξ u)

theorem length_GN : (GN rels ξ).length = rels.length + 6 := by
  rw [GN, List.length_cons, length_TLN]

theorem NSC2of_GN : NSC2of (GN rels ξ).length = 4 * rels.length + 28 := by
  rw [NSC2of_eq, length_GN]; ring

theorem vN_head (i : ℕ) (hi : i < 4) :
    vN rels ξ ⟨i, by rw [length_GN]; omega⟩ = vec2 (repF2.wmat ([[], [(0, true)], [(1, true)], t4gW].get ⟨i, by simpa⟩)) := by
  interval_cases i <;> rfl

theorem vN0 : vN rels ξ ⟨0, by rw [length_GN]; omega⟩ = vec2 (I4.toMat ⟨1, 0, 0, 1⟩) := by
  rw [vN_head rels ξ 0 (by omega), ← toMat_w4]; rfl

theorem vN1 : vN rels ξ ⟨1, by rw [length_GN]; omega⟩ = vec2 (I4.toMat ⟨1, 0, 4, 1⟩) := by
  rw [vN_head rels ξ 1 (by omega), ← toMat_w4]; rfl

theorem vN2 : vN rels ξ ⟨2, by rw [length_GN]; omega⟩ = vec2 (I4.toMat ⟨9, -16, 4, -7⟩) := by
  rw [vN_head rels ξ 2 (by omega), ← toMat_w4]; rfl

theorem vN3 : vN rels ξ ⟨3, by rw [length_GN]; omega⟩ = vec2 (I4.toMat ⟨9, -16, 148, -263⟩) := by
  rw [vN_head rels ξ 3 (by omega), ← toMat_w4]; rfl

/-- **The spanning condition**: `1, T, G, T⁴G` span. -/
theorem span_GN : ∀ z, (∀ i, Tang.bil z (vN rels ξ i) = 0) → z = 0 := by
  intro z hz
  have e0 := hz ⟨0, by rw [length_GN]; omega⟩
  have e1 := hz ⟨1, by rw [length_GN]; omega⟩
  have e2 := hz ⟨2, by rw [length_GN]; omega⟩
  have e3 := hz ⟨3, by rw [length_GN]; omega⟩
  rw [vN0] at e0
  rw [vN1] at e1
  rw [vN2] at e2
  rw [vN3] at e3
  simp only [Tang.bil, vec2, I4.toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at e0 e1 e2 e3
  have h01 : z (0, 1) = 0 := by linarith
  have h11 : z (1, 1) = -z (0, 0) := by linarith
  have h10 : z (1, 0) = z (0, 0) := by linarith
  have h00 : z (0, 0) = 0 := by linarith
  funext q
  rcases q with ⟨q1, q2⟩
  fin_cases q1 <;> fin_cases q2 <;> simp <;> linarith

theorem amat01 : Amat (vN rels ξ) ⟨0, by rw [length_GN]; omega⟩ ⟨1, by rw [length_GN]; omega⟩ = 2 := by
  rw [Amat, vN0, vN1]; decide

theorem amat02 : Amat (vN rels ξ) ⟨0, by rw [length_GN]; omega⟩ ⟨2, by rw [length_GN]; omega⟩ = 2 := by
  rw [Amat, vN0, vN2]; decide

theorem amat12 : Amat (vN rels ξ) ⟨1, by rw [length_GN]; omega⟩ ⟨2, by rw [length_GN]; omega⟩ = 66 := by
  rw [Amat, vN1, vN2]; decide

theorem frameHyp_vN : FrameHyp (GN rels ξ).length (vN rels ξ) :=
  repF2.frameHyp_vJ (by rw [length_GN]; omega) (span_GN rels ξ)

theorem admE_EN : AdmE (vN rels ξ) (EN rels ξ) := admE_tri (frameHyp_vN rels ξ)

theorem EN_inj (hodd : Odd rels.length) : ∀ z, EN rels ξ *ᵥ z = 0 → z = 0 := by
  have hm : Odd (GN rels ξ).length := by
    rw [length_GN]; obtain ⟨t, ht⟩ := hodd; exact ⟨t + 3, by rw [ht]; ring⟩
  have h3 : 3 ≤ (GN rels ξ).length := by rw [length_GN]; omega
  exact EmatS_tri_inj (frameHyp_vN rels ξ) hm h3 (by rw [amat01]; norm_num) (by rw [amat02]; norm_num)
    (by rw [amat12]; norm_num)

/-- **The norm theorem + the stage-2 quiver**: `u = 1` in `⟨Fin k | rels⟩` iff the source and target quivers
(`4 (r + 6) + 4` vertices) are mutation equivalent. -/
theorem isTrivial_iff_mutEquivN {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (hodd : Odd rels.length) (u : Word k) :
    IsTrivial rels u ↔ MutEquiv (srcN rels ξ) (tgtN rels ξ u) := by
  rw [normThm rels ξ hW hred u, repF2.mem_NJ_iff_refl (hasGensJ_TLN rels ξ)]
  have h3 : 3 ≤ (GN rels ξ).length := by rw [length_GN]; omega
  exact refl_iff_mutEquivSC2E (EN rels ξ) (frameHyp_vN rels ξ) (admE_EN rels ξ) (EN_inj rels ξ hodd) h3
    (repF2.vJ_mod4 _) _ _ (repF2.lamJ_mul_inv _) (repF2.lamJ_inv_mul _) (repF2.lamJ_mod4 _)

end NormRoute
