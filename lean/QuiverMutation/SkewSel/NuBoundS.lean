import QuiverMutation.SkewSel.KBoundS
import QuiverMutation.SkewSel.AdjMinusS

/-!
# `ν` lower bound and transported scale bound (species `NuBound`, `Accel.K_transport`)

`IsSymz d B`, `B` upper labelled, connected and wild with spectral data `sd`, `ℓ⁺ = ellPS d sd`,
`ℓ⁻ = ellMS d sd = y⁺ᵀ U` (`U = companionS d B`).

* `nu_lower_ofS` (Lemma `lower`(d), species form): if the entries of `B` are at most `β` and `0 < d_i ≤ D`,
  then for every `v` with `ℓ⁺_v ℓ⁻_v ≠ 0`: `KgS n β D ≤ |ℓ⁺_v ℓ⁻_v| / |ℓ⁺·y⁺|`.
* `nu_lowerS`: the same at every vertex (`ℓ±` do not vanish at simple roots).
* `K_transportS`: at a species seed order (`SeedHypsS d0 d B0 B' σ L`, the input entries `≤ β`,
  `0 < d_i ≤ D`), `|ℓ⁺(L e_a) ℓ⁻(L e_a)| / |ℓ⁺·y⁺| ≤ KcS n β D`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

/-- **Lemma `lower`(d), species form.** -/
theorem nu_lower_ofS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {β D : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    (hd : ∀ i, d i ≤ D) (v : Fin n) (hPv : ellPS d sd v ≠ 0) (hMv : ellMS d sd v ≠ 0) :
    KgS n β D ≤ |ellPS d sd v * ellMS d sd v| / |ellPS d sd ⬝ᵥ sd.yp| := by
  have hcv := coxUnitS_val_eq h hup
  have hsimple : (toReal (coxUnitS B).val).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [hcv, charpoly_toReal_coxeter]; exact sd.simple
  have hyE : toReal (coxUnitS B).val *ᵥ sd.yp = sd.ρ • sd.yp := by rw [hcv]; exact sd.yp_eig
  have hℓE : (toReal (coxUnitS B).val)ᵀ *ᵥ ellPS d sd = sd.ρ • ellPS d sd := by
    rw [hcv]; exact transpose_mulVec_eq_of_left (ellPS_coxeter h hup sd)
  have hℓ0 := ellPS_ne_zero h hup hconn hwild sd
  have hℓy := (axisFactsS h hup hconn hwild sd).ellP_yp
  exact K_geS hβ (fun i => ⟨h.pos i, hd i⟩) hsimple hyE
    (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos) hℓE hℓ0 hℓy.ne' v v (mul_ne_zero hPv hMv)

/-- **Lemma `lower`(d), species form**, at every vertex. -/
theorem nu_lowerS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {β D : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    (hd : ∀ i, d i ≤ D) (v : Fin n) :
    KgS n β D ≤ |ellPS d sd v * ellMS d sd v| / |ellPS d sd ⬝ᵥ sd.yp| := by
  refine nu_lower_ofS h hup hconn hwild sd hβ hd v ?_ ?_
  · have := ell_neS h hup hconn hwild sd (IsRealRoot.simple v)
    rwa [ev_simple] at this
  · have := ellM_neS h hup hconn hwild sd (IsRealRoot.simple v)
    rwa [ev_simple] at this

/-- **Transport of the adjugate ratio** (species `Accel.K_transport`). -/
theorem K_transportS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hS : SeedHypsS d0 d B0 B' σ L) (hd : IsSymz d B') {β D : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D) (a : Fin n) :
    |ev (ellPS d0 sd) (L *ᵥ simple a) * ev (ellMS d0 sd) (L *ᵥ simple a)| / |ellPS d0 sd ⬝ᵥ sd.yp| ≤
      KcS n β D := by
  have hβ' : ∀ i j, |relabel σ B' i j| ≤ β := fun i j => by simpa [relabel_apply] using hβ (σ i) (σ j)
  have hd' : ∀ i, 0 < (d ∘ σ) i ∧ (d ∘ σ) i ≤ D := fun i => ⟨hd.pos (σ i), hD (σ i)⟩
  have hdetL := hS.det
  set c := coxeterAtS B' σ with hcdef
  have hcox : coxeter B0 * L = L * c := hS.coxeter
  set Li := (toReal L)⁻¹ with hLi
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hR1 : toReal L * Li = 1 := mul_nonsing_inv _ hdetP
  have hR2 : Li * toReal L = 1 := nonsing_inv_mul _ hdetP
  have hcR : toReal c = Li * toReal (coxeter B0) * toReal L := by
    have h' := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h'
    calc toReal c = Li * (toReal L * toReal c) := by rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
      _ = _ := by rw [← h', Matrix.mul_assoc]
  set y := Li *ᵥ sd.yp with hy
  set ℓ := ellPS d0 sd ᵥ* toReal L with hℓ
  have hLy : toReal L *ᵥ y = sd.yp := by rw [hy, mulVec_mulVec, hR1, one_mulVec]
  have hsimple : (toReal c).charpoly.rootMultiplicity sd.ρ = 1 := by
    have h1 : (coxeter B0).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
    have h2 : (toReal c).charpoly = coxPoly ℝ B0 := by
      rw [toReal, Matrix.charpoly_map, ← h1]; rfl
    rw [h2]; exact sd.simple
  have hyE : toReal c *ᵥ y = sd.ρ • y := by
    rw [hcR, hy, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hR1,
      Matrix.mul_one, ← mulVec_mulVec, sd.yp_eig, mulVec_smul]
  have hy0 : y ≠ 0 := by
    intro h0
    have := hLy; rw [h0, mulVec_zero] at this
    have hp := sd.yp_pos ⟨0, Fin.pos_iff_nonempty.2 ⟨a⟩⟩
    rw [← this] at hp; simp at hp
  have hEP : ellPS d0 sd ᵥ* toReal (coxeter B0) = sd.ρ • ellPS d0 sd := by
    ext i
    have := ellPS_coxeter h0 hup sd (Pi.single i 1)
    rw [dotProduct_mulVec] at this
    simpa [dotProduct, Pi.single_apply] using this
  have hℓE : (toReal c)ᵀ *ᵥ ℓ = sd.ρ • ℓ := by
    rw [mulVec_transpose, hcR, hℓ, vecMul_vecMul,
      show toReal L * (Li * toReal (coxeter B0) * toReal L) = toReal (coxeter B0) * toReal L by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR1, Matrix.one_mul],
      ← vecMul_vecMul, hEP, smul_vecMul]
  have hℓy : ℓ ⬝ᵥ y = ellPS d0 sd ⬝ᵥ sd.yp := by
    rw [hℓ, ← dotProduct_mulVec, hLy]
  have hpos := (axisFactsS h0 hup hconn hwild sd).ellP_yp
  have hℓ0 : ℓ ≠ 0 := by
    intro h0'; rw [h0', zero_dotProduct] at hℓy; linarith
  have hℓy0 : ℓ ⬝ᵥ y ≠ 0 := by rw [hℓy]; exact hpos.ne'
  have key := K_leS (d := d ∘ σ) (B := relabel σ B') hβ' hd' (ρ := sd.ρ) hsimple (y := y) (ℓ := ℓ)
    hyE hy0 hℓE hℓ0 hℓy0 a a
  have hyU : y ᵥ* toReal (companionS (d ∘ σ) (relabel σ B')) = ellMS d0 sd ᵥ* toReal L := by
    have hG : toReal (companionS (d ∘ σ) (relabel σ B')) =
        (toReal L)ᵀ * toReal (companionS d0 B0) * toReal L := by
      rw [← toReal_transpose, ← toReal_mul, ← toReal_mul, hS.frame.1]; rfl
    rw [hG, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hLy]
    rfl
  rw [hyU, hℓy, hℓ, Accel.vecMul_toReal_apply, Accel.vecMul_toReal_apply] at key
  exact key

end QuiverMutation.SkewSel
