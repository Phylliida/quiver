import QuiverMutation.AccelInput
import QuiverMutation.Affine.Spec

/-!
# ACCEL-R in the input frame with the elementary affine macro

`accel_input_good` with the affine macro `Affine.affMacro` in both frames: its seed-frame specification is
`Affine.affMacro_affSpec`, so only the frame change of the macro (`haff`) remains as a hypothesis.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- **The computable ACCEL-R in the input frame, with the elementary affine macro, at a good value.** -/
theorem accel_input_affine {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {T U : Mat n} (hgram : Tᵀ * companion B * T = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => T *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (T *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    (O' : Oracle ψ)
    (haff : ∀ S y Γ P, (Affine.affMacro (cartan B) (Oracle.ofSpec (phiU sd u)) S y (tr T Γ) P).val =
      tr T (Affine.affMacro (U + Uᵀ) O' S y Γ P).val)
    {E Ub : ℕ} (hE : Bn * (n.factorial * (max 1 Bn) ^ n) ≤ E) (hUb : ∀ r < n, ubd r Bn ≤ Ub) :
    ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
      (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' (U + Uᵀ) (Affine.affMacro (U + Uᵀ) O') (capOK E) E Ub budget Finset.univ
          (fun a => normPos ψ (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  have hgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  exact accel_input_good hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hHpos hH hBn
    O' (affM := fun S y => Affine.affMacro (cartan B) (Oracle.ofSpec (phiU sd u)) S y) haff
    (fun Γ0 S y hy hS => Affine.affMacro_affSpec _ hskew hgen Γ0 hy hS) hE hUb

end Accel

end QuiverMutation
