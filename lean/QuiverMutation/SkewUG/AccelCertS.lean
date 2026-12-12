import QuiverMutation.SkewUG.AccelInputCS
import QuiverMutation.SkewSel.CertStageAsmS

/-!
# ACCEL-R and the certificate stage at a species seed order (SKEWAFF5)

`accel_cert_stageS` combines `SkewSel.cert_stageS` with `accel_at_goodS`: at a species seed order there are
adjugate rows `r₊, r₋`, signs and a grid index `j ≤ 2n` such that, for every exact oracle of the grid functional
`ψ = σs ψ_j`, the computable input-frame ACCEL-R (explicit parameters from `Bn = BnCS n β D`) started at
`normPos ψ e_a` returns vectors `Γ''` on which the certificate stage `certStageCS` succeeds whenever the order
passes the `λ₊` test (`StOk`).
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP QuiverMutation.SkewSel
  Accel

variable {n : ℕ}

/-- **ACCEL-R and the certificate stage at a species seed order.** -/
theorem accel_cert_stageS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hd : IsSymz d B') (hprod : ∏ i, d i = ∏ i, d0 i)
    (hS : SeedHypsS d0 d B0 B' σ L) {β D : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D)
    (hD0 : ∀ i, d0 i ≤ D) {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    ∃ (rp rm : Fin n) (σs ε : ℤ) (j : ℕ), (σs = 1 ∨ σs = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ O' : Oracle ((σs : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t),
        ∃ (Γ'' : Fin n → Vec n) (rest : ℕ),
          accelVS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O' (Nat.size (BnCS n β D))
            (capOK (eS n (BnCS n β D))) (BnCS n β D) (fuelR2 (BnCS n β D)) (ubdS n (BnCS n β D))
            (budS n (BnCS n β D)) Finset.univ
            (fun a => normPos ((σs : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t)
              (simple a)) = some (Γ'', rest) ∧
          (StOk (companionAtS d B' σ) (fun a => if 0 < ev (ellPS d0 sd) (L *ᵥ simple a) then 1 else -1) →
            (certStageCS d B' σ (coxeterAtS B' σ) (XcS n β D) (SkewSel.fuelS n β) Γ'').val = true) := by
  obtain ⟨rp, rm, σs, ε, j, w0, hσ, hε, hj, ⟨η, u, hh, hη, -, hhpos, hψ, hgen, hw0, hP, hsimple, hH⟩, hcert⟩ :=
    cert_stageS h0 hup hconn hwild sd hd hprod hS hβ hD hD0 ht htq
  refine ⟨rp, rm, σs, ε, j, hσ, hε, hj, fun O' => ?_⟩
  obtain ⟨Γ'', rest, ⟨π, hπ⟩, hrun⟩ := accel_at_goodS h0 hup hS hgen hw0 hP hη hhpos hsimple hψ hH O'
  exact ⟨Γ'', rest, hrun, fun hst => hcert hst Γ'' π hπ⟩

end QuiverMutation.SkewUG.AccS
