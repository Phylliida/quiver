import QuiverMutation.DyadicDecide.Rad
import QuiverMutation.UserImpl.No

/-!
# Python's eigenrows are multiples of Sage's echelonized eigenvectors (DYAD2)

At a transported order `σ` (`U = U(B, σ)`), `UserImpl.beaconOK_exists` gives Sage's eigen data
`EigenOK U ρ ρ⁻¹ v₊ v₋` with echelonized `v₊`, `v₋`; Python's rows are `λ₊ = a v₊`, `λ₋ = b v₋` with `a, b ≠ 0`
(simple eigenvalues: `eq_smul_of_eigvec`).
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

section Eig

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
  (sd : SpectralData B0)

include hskew hup hconn hwild in
theorem eigen_data {B : Mat n} {σ : Equiv.Perm (Fin n)} {L : Mat n} {e : EO n}
    (hgram : Lᵀ * companion B0 * L = e.U) (heU : e.U = companionAt B σ)
    (hP0 : lamP e sd.ρ ≠ 0) (hM0 : lamM e sd.ρ ≠ 0) :
    ∃ (vp0 vm0 : Fin n → ℝ), UserImpl.EigenOK (companionAt B σ) sd.ρ sd.ρ⁻¹ vp0 vm0 ∧ UserImpl.IsEchelon vp0 ∧
      UserImpl.IsEchelon vm0 ∧ ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ lamP e sd.ρ = a • vp0 ∧ lamM e sd.ρ = b • vm0 := by
  have hU : IsUnitri e.U := by rw [heU]; exact companion_isUnitri _
  set B' := relabel σ B with hB'
  have hUc : companionAt B σ = companion B' := rfl
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B0) hU hgram
  have hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly := by
    have := charpoly_eq_of_conj hdetL (coxP hskew hup hgram hU)
    rw [this, heU]; rfl
  obtain ⟨-, -, lp, lm, vp0, vm0, he, ep, em, -⟩ :=
    UserImpl.beaconOK_exists hskew hup hconn hwild sd B' hcp (s := 1) one_pos
  obtain ⟨hlp, hlm⟩ := UserImpl.eigenOK_lambda hskew hup hconn hwild sd B' hcp he
  subst hlp hlm
  refine ⟨vp0, vm0, he, ep, em, ?_⟩
  obtain ⟨hvp0, hvp, hvm0, hvm, -⟩ := he
  have hUB : IsUnitri (companion B') := companion_isUnitri B'
  rw [UserImpl.coxQ_real hUB] at hvp hvm
  have hPe := lamP_eig hskew hup sd hgram hU
  have hMe := lamM_eig hskew hup sd hgram hU
  rw [heU] at hPe hMe
  set c := reflProd (companion B' + (companion B')ᵀ) simple
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hs1 : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  obtain ⟨a, ha⟩ := eq_smul_of_eigvec hs1 (by rw [mulVec_transpose, hvp]) hvp0
    (by rw [mulVec_transpose]; exact hPe)
  have hs2 : ((toReal (coxPow hUB (-1)))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, charpoly_coxInv' B', hcp]
    exact sd.simple
  have hi : ∀ v : Fin n → ℝ, v ᵥ* toReal c = sd.ρ⁻¹ • v →
      (toReal (coxPow hUB (-1)))ᵀ *ᵥ v = sd.ρ • v := by
    intro v hv
    rw [mulVec_transpose, UserImpl.vecMul_coxInv hUB (inv_ne_zero hρ0) hv, inv_inv]
  obtain ⟨b, hb⟩ := eq_smul_of_eigvec hs2 (hi vm0 hvm) hvm0 (hi _ hMe)
  refine ⟨a, b, fun h => hP0 (by rw [ha, h, zero_smul]), fun h => hM0 (by rw [hb, h, zero_smul]), ha, hb⟩

end Eig

end QuiverMutation.Dyadic
