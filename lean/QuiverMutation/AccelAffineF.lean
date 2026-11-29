import QuiverMutation.AccelInput
import QuiverMutation.Affine.SpecF
import QuiverMutation.Affine.TransportF
import QuiverMutation.Affine.CostPoly

/-!
# ACCEL-R in the input frame with the fueled affine macro

`accel_input_good` with the fueled macro `Affine.affMacroF … X` in both frames, for fuel `X` with `B ≤ 2^X`. Its
seed-frame specification is `Affine.affMacroF_affSpecH_le` (heights `≤ h_min · 2^X`), its frame change is
`Affine.affMacroF_tr`, and its cost is bounded on every input (`Affine.cost_affMacroF_le_poly`).

Caveat: `w0` is existentially quantified without constraint here, so the conclusion `T Γ'' = w₀ Δ` carries no
information by itself; the chamber-frame versions are `accel_input_good_at` / `accel_input_affineF_at` and
`CertStage.cert_stage` (in `CertStage.lean`).
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- **The computable ACCEL-R in the input frame, with the fueled affine macro, at a good value.** -/
theorem accel_input_affineF {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {T U : Mat n} (hgram : Tᵀ * companion B * T = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => T *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (T *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    (O' : Oracle ψ) {X : ℕ} (hX : Bn ≤ 2 ^ X)
    {E Ub : ℕ} (hE : Bn * (n.factorial * (max 1 Bn) ^ n) ≤ E) (hUb : ∀ r < n, ubd r Bn ≤ Ub) :
    ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
      (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (capOK E) E Ub budget
          Finset.univ (fun a => normPos ψ (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  have hgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have haff : ∀ S y Γ P,
      (Affine.affMacroF (cartan B) (Oracle.ofSpec (phiU sd u)) S y X (tr T Γ) P).val =
        tr T (Affine.affMacroF (U + Uᵀ) O' S y X Γ P).val := fun S y Γ P =>
    Affine.affMacroF_tr (Oracle.ofSpec (phiU sd u)) O' (frame_of hskew hup hgram hη hψ) S y X Γ P
  have hXr : (Bn : ℝ) ≤ 2 ^ X := by exact_mod_cast hX
  exact accel_input_good hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hHpos hH hBn
    O' (affM := fun S y => Affine.affMacroF (cartan B) (Oracle.ofSpec (phiU sd u)) S y X) haff
    (fun hmin hm hmle Γ0 S y hy hS hH0 => Affine.affMacroF_affSpecH_le _ hskew hgen Γ0 hy hS hm hmle
      fun i => (hH0 i).trans (mul_le_mul_of_nonneg_left hXr hm.le)) hE hUb

end Accel

end QuiverMutation
