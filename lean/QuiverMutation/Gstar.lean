import QuiverMutation.SmallWild
import QuiverMutation.NuTransport

/-!
# Lemma `gstar`: heights of simple roots on the axis are bounded below

Let `B` be upper labelled, connected and wild with weights `≤ β`, and let `u` be `δ`-good. The
chamber of `φ_u` is a slice chamber (Corollary `slicechamber`) with simple roots `w e_v`, and

  `φ_u(w e_v) / √u ≥ min(δ, 2) · √(νlow(n, T) · |ℓ⁺·y⁺|)`,  `T = n + n(1+β)ⁿ`.

So `g_* = inf_u g(u) > 0` with an explicit bound (writeup Lemma `gstar` and the second part of
Lemma `heights`). The proof combines Lemma `heights`, the invariance of `ν` under slice transport,
Lemma `lower`(d) for the slice quiver, and the trace bound for its weights.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

namespace DerivedModel

variable (D : DerivedModel B)

/-- **Lemma `gstar`** (explicit form). -/
theorem gstar (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (D.uT sd x)|) :
    ∃ w : Mat n, IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧ ∀ v,
      min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) ≤
        ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u := by
  have hgen : ∀ x, D.uT sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  obtain ⟨-, -, -, w, σs, hw, hPos, hG1, hG2, ksQ, πQ, hmut⟩ :=
    D.slicechamber hskew hup hconn hwild sd hu i0 hgen
  set P := colMat fun a => w *ᵥ simple (σs a)
  set G := Pᵀ * companion B * P with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox : coxeter B * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp := charpoly_eq_of_conj hdetP hcox
  have hQwild := isWild_of_coxPoly_eq (coxPoly_eq_of_charpoly hcp ℂ) hwild
  obtain ⟨sd'⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  obtain ⟨D'⟩ := derivedModel_nonempty hQskew hQup hQconn hQwild
  -- weights of the slice quiver
  have htr : trace (coxeter B) ≤ n * (1 + β) ^ n := by
    have hΦ : coxeter B = reflProd (companion B + (companion B)ᵀ) simple := by
      show reflProd (cartan B) simple = _; rw [cartan_eq_companion_add hskew hup]
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i, coxeter B i i ≤ ∑ i, |coxeter B i i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => by
          rw [hΦ]; exact cox_abs_le hβ i i
      _ = n * (1 + β) ^ n := by simp
  have hsum := sum_sq_le_trace hQskew hQup
  rw [← trace_eq_of_charpoly_eq hcp] at hsum
  have hT : ∀ i j, |quiverOfGram G i j| ≤ (wT n β : ℤ) :=
    weights_le hQskew (by unfold wT; push_cast; linarith)
  refine ⟨w, hw, hPos, fun v => ?_⟩
  set a := σs.symm v
  have hPa : P *ᵥ simple a = w *ᵥ simple v := by
    rw [colMat_mulVec_simple]; simp [a]
  have hmem : w *ᵥ simple v ∈ PosSys B (phiU sd u) := by
    rw [hPos]
    exact ⟨simple v, ⟨IsRealRoot.simple v, fun i => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  have hh := D.heights hskew hup hconn hwild sd i0 hu hgood hmem
  -- `ν` at `w e_v` is `ν` of the slice quiver at `e_a`
  have htrans := nuF_transport hskew hup sd hGdef.symm hG1 hG2 sd' (simple a)
  rw [hPa] at htrans
  have hlow := D'.nu_lower hQskew hQup hQconn hQwild sd' i0 hT a
  have hvRs : vR (simple a : Vec n) = Pi.single a 1 := by
    ext i; simp [vR, simple, Pi.single_apply]
  have hnu' : nuF sd' (simple a) = ellP sd' a * ellM sd' a / (ellP sd' ⬝ᵥ sd'.yp) := by
    simp only [nuF, hvRs, dotProduct_single, mul_one]
  have hE : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_ne_zero hskew hup hconn hwild sd)
  have hkey : nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp| ≤
      |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
    have h1 : nuLow n (wT n β) ≤ |nuF sd (w *ᵥ simple v)| := by
      rw [htrans, hnu', abs_div, abs_mul]; rw [abs_mul] at hlow; exact hlow
    have h2 : |nuF sd (w *ᵥ simple v)| * |ellP sd ⬝ᵥ sd.yp| =
        |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
      simp only [nuF, pF, qF, ev_eq_dotProduct, neg_dotProduct, abs_div, abs_mul, abs_neg]
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 hE.le
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkey) (le_min hδ.le (by norm_num))

end DerivedModel

end QuiverMutation
