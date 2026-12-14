import QuiverMutation.DyadicDecide.Eigen
import QuiverMutation.DyadicDecide.SelectComplete
import QuiverMutation.UserImpl.Cap.CapSetup

/-!
# The selected order is in the scope of the cap chain (DYAD2)

`signTest_of_lamTest`: the passed sign test on `sgn(a v)` gives Sage's `SignTest U v`. With Sage's eigen data
(`eigen_data`) this yields `SageSelected U`, hence `InScope (maxAbs B) B σ` and, for Sage's beacon
`ψ = beaconOfR U (sageS n) v₊ v₋`, a `CapSetup B σ ψ` (`capSetup_of_selected`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

lemma signTest_of_lamTest {U : Mat n} {v : Fin n → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : E2E.A.lamTest U (fun k => SignType.sign (a * v k)) = true) : UserImpl.SignTest U v := by
  simp only [E2E.A.lamTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hnz, hst⟩ := h
  have hv : ∀ k, v k ≠ 0 := fun k h0 => hnz k (by rw [h0, mul_zero, sign_zero])
  have hs : ∀ k, E2E.A.sgnOf (SignType.sign (a * v k)) = sgnZ a * sgnZ (v k) := by
    intro k
    unfold E2E.A.sgnOf sgnZ
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne (hv k) with hv' | hv'
    · rw [sign_pos (mul_pos_of_neg_of_neg ha' hv')]; simp [not_lt.2 ha'.le, not_lt.2 hv'.le]
    · rw [sign_neg (mul_neg_of_neg_of_pos ha' hv')]; simp [not_lt.2 ha'.le, hv']
    · rw [sign_neg (mul_neg_of_pos_of_neg ha' hv')]; simp [ha', not_lt.2 hv'.le]
    · rw [sign_pos (mul_pos ha' hv')]; simp [ha', hv']
  have hg : sgnZ a = 1 ∨ sgnZ a = -1 := by unfold sgnZ; split_ifs <;> simp
  refine ⟨hv, ?_⟩
  rcases hst with h | h
  · refine ⟨sgnZ a, hg, ?_⟩
    convert h using 2 with k; rw [hs k]
  · refine ⟨-sgnZ a, by rcases hg with h' | h' <;> rw [h'] <;> simp, ?_⟩
    convert h using 2 with k; rw [hs k]; ring

/-- **Sage's data at the selected order and the cap setup bundle.** -/
theorem capSetup_of_selected {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) {B : Mat n} {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hΛ : InLambda B σ) {L : Mat n}
    (hL : IsTransport B0 (companionAt B σ) L) {e : EO n} (heU : e.U = companionAt B σ)
    (hlam : E2E.A.lamTest e.U (rowSigns e.U e.rp) = true) (hP0 : lamP e sd.ρ ≠ 0) (hM0 : lamM e sd.ρ ≠ 0) :
    ∃ (vp0 vm0 : Fin n → ℝ) (a b : ℝ), UserImpl.EigenOK (companionAt B σ) sd.ρ sd.ρ⁻¹ vp0 vm0 ∧
      UserImpl.IsEchelon vp0 ∧ UserImpl.IsEchelon vm0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ lamP e sd.ρ = a • vp0 ∧
      lamM e sd.ρ = b • vm0 ∧ UserImpl.InScope (maxAbs B) B σ ∧
      Nonempty (UserImpl.CapSetup B σ (UserImpl.beaconOfR (companionAt B σ) (UserImpl.sageS n) vp0 vm0)) := by
  have hgram : Lᵀ * companion B0 * L = e.U := by rw [heU]; exact hL.1
  have hU : IsUnitri e.U := by rw [heU]; exact companion_isUnitri _
  obtain ⟨vp0, vm0, he, ep, em, a, b, ha, hb, hPa, hMb⟩ :=
    eigen_data hskew hup hconn hwild sd hgram heU hP0 hM0
  refine ⟨vp0, vm0, a, b, he, ep, em, ha, hb, hPa, hMb, ?_⟩
  have hsig : rowSigns e.U e.rp = fun k => SignType.sign (a * vp0 k) := by
    funext k
    show sgnR e.U (lpPoly e.U e.rp k) = _
    rw [sgnR_eq hskew hup sd hgram hU]
    have := congrFun hPa k
    simp only [lamP, lpRow, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
  rw [hsig, heU] at hlam
  have hst := signTest_of_lamTest ha hlam
  have hin : UserImpl.InScope (maxAbs B) B σ :=
    ⟨⟨B0, ks, π, hskew, hup, hconn, hwild, hks⟩, le_rfl, hΛ, ⟨sd.ρ, sd.ρ⁻¹, vp0, vm0, he, ep, em, Or.inl hst⟩⟩
  exact ⟨hin, UserImpl.capSetup_exists hin ⟨UserImpl.sageS_pos n, sd.ρ, sd.ρ⁻¹, vp0, vm0, he, ep, em, rfl⟩⟩

end QuiverMutation.Dyadic
