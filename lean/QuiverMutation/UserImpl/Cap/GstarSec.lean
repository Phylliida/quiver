import QuiverMutation.Gstar

/-!
# Sharpened `gstar` (CAP-LEAN-BLUEPRINT M4)

`gstar_sec` is `gstar` (Gstar.lean) with the weight bound `wT n β` of the slice quiver replaced by `β`: the slice
quiver of the section `k` is `relabel σs (secQ B k)` (`SecFrame.sliceChamber`), whose entries are `±B a b`. It also
returns the section, the cut `tu x < u ↔ x.1 ≤ k x.2` and the frame. Same proof otherwise.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-- **Sharpened `gstar`** (CAP-LEAN-BLUEPRINT M4): the weight bound of the slice quiver is `β` itself. -/
theorem gstar_sec (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) :
    ∃ (k : Fin n → ℤ) (w : Mat n), IsSection B k ∧ (∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ k x.2) ∧
      SecFrame B k w ∧ IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧ ∀ v,
      min δ 2 * Real.sqrt (nuLow n β * |ellP sd ⬝ᵥ sd.yp|) ≤
        ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  obtain ⟨k, w, hk, hcut, hwf, -, hPos, -⟩ := axis_chamber hskew hup hconn hwild sd hu hgen
  set σs := Tuple.sort (secKey k)
  obtain ⟨⟨hw, hG1, hG2, ksQ, πQ, hmut⟩, hQsec⟩ := hwf.sliceChamber hskew hup hk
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
  -- weights of the slice quiver: `quiverOfGram G = relabel σs (secQ B k)`
  have hT : ∀ i j, |quiverOfGram G i j| ≤ (β : ℤ) := fun i j => by
    rw [hGdef, hQsec, relabel_apply]
    unfold secQ
    split_ifs
    · exact hβ _ _
    · rw [abs_neg]; exact hβ _ _
  refine ⟨k, w, hk, hcut, hwf, hw, hPos, fun v => ?_⟩
  set a := σs.symm v
  have hPa : P *ᵥ simple a = w *ᵥ simple v := by
    rw [colMat_mulVec_simple]; simp [a]
  have hmem : w *ᵥ simple v ∈ PosSys B (phiU sd u) := by
    rw [hPos]
    exact ⟨simple v, ⟨IsRealRoot.simple v, fun i => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  have hh := TF.heights hskew hup hconn hwild sd hu hδ hgood hmem
  -- `ν` at `w e_v` is `ν` of the slice quiver at `e_a`
  have htrans := nuF_transport hskew hup sd hGdef.symm hG1 hG2 sd' (simple a)
  rw [hPa] at htrans
  have hpq := pq_ne_zero hQskew hQup hQconn hQwild sd' (IsRealRoot.simple (S := cartan (quiverOfGram G)) a)
  have hlow := nu_lower_of hQskew hQup hQconn hQwild sd' hT a
    (fun h => hpq.1 (by rw [ev_simple, pF, Pi.neg_apply, h, neg_zero]))
    (fun h => hpq.2 (by rw [ev_simple, qF, Pi.neg_apply, h, neg_zero]))
  have hvRs : vR (simple a : Vec n) = Pi.single a 1 := by
    ext i; simp [vR, simple, Pi.single_apply]
  have hnu' : nuF sd' (simple a) = ellP sd' a * ellM sd' a / (ellP sd' ⬝ᵥ sd'.yp) := by
    simp only [nuF, hvRs, dotProduct_single, mul_one]
  have hE : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_ne_zero hskew hup hconn hwild sd)
  have hkey : nuLow n β * |ellP sd ⬝ᵥ sd.yp| ≤
      |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
    have h1 : nuLow n β ≤ |nuF sd (w *ᵥ simple v)| := by
      rw [htrans, hnu', abs_div, abs_mul]; rw [abs_mul] at hlow; exact hlow
    have h2 : |nuF sd (w *ᵥ simple v)| * |ellP sd ⬝ᵥ sd.yp| =
        |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
      simp only [nuF, pF, qF, ev_eq_dotProduct, neg_dotProduct, abs_div, abs_mul, abs_neg]
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 hE.le
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkey) (le_min hδ.le (by norm_num))

end QuiverMutation
