import QuiverMutation.CapsClosed
import QuiverMutation.AccelAffineF
import QuiverMutation.AdjEval

/-!
# The computable ACCEL-R at a seed order: end to end

At the order of a seed of an acyclic connected wild quiver (transport data `L`, `U`), with the adjugate data computed
by `LinAlg.adjC` and `t = ρ^{1/(2n+1)}`: there are adjugate rows `r±`, signs `σ, ε` and a grid index `j ≤ 2n`
(`exists_nonzero_rows`, `psiF_phiU`, `exists_good_grid`) such that, for **any** exact oracle of
`σ ψ_j = σ psiF … j t`, fuel `X` with `BnC ≤ 2^X`, entry cap `E ≥ BnC·n!·max(1, BnC)ⁿ` and macro budget
`Ub ≥ ubd(r, BnC)`, the computable input-frame loop with the fueled affine macro returns vectors whose `L`-images
are the simple system `w₀ Δ`, within `n log₂ BnC + n (ubd(n, BnC) + 1)(n log₂ BnC + 1)` charged steps
(`seed_run`). All constants are explicit, and `log₂ BnC = O((n+1)⁵ log βin)` (`Caps.size_BnC`).

Caveat: `w0` is existentially quantified without constraint here, so the conclusion `T Γ'' = w₀ Δ` carries no
information by itself; the chamber-frame versions are `accel_input_good_at` / `accel_input_affineF_at` and
`CertStage.cert_stage` (in `CertStage.lean`).
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

/-- **The computable ACCEL-R at a seed order, end to end.** -/
theorem seed_run {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E → (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          ∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hBs := fun μ i k => adjugate_scalar_sub_eq (reflProd (U + Uᵀ) simple) μ i k
  obtain ⟨⟨rp, hp0⟩, ⟨rm, hm0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  obtain ⟨σ, ε, κ, A, j, hσ, hε, hκ, hA, hj, hψ, hgood, hwt, hHpos, hH⟩ :=
    Caps.caps_closed_height hskew hup hconn hwild sd i0 hgram hU hcox hBs ht htq hp0 hm0 hroots hgenL hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  have hρ1 := sd.one_lt
  have hlog := Real.log_pos hρ1
  exact Accel.accel_input_affineF hskew hup hconn hwild sd i0 hwt hgram hU hroots hgenL (by positivity)
    (by positivity) (by positivity) hgood hψ hHpos hH le_rfl O' hX hE hUb

end QuiverMutation
