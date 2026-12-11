import QuiverMutation.SkewSel.AxisFactsS

/-! # Dominant-limit sign estimates for species -/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

lemma spectral_dominantS (h : IsSymz d B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (μ : ℂ) (hμ : (coxPoly ℂ B0).IsRoot μ) (hne : μ ≠ (sd.ρ : ℂ)) :
    ‖μ‖ < sd.ρ := by
  obtain ⟨e, he, hg⟩ := exists_primitive h (pos_of_spectralData sd)
  obtain ⟨st, hρ, -, -⟩ := spectralData_liftS he hconn hg sd
  have hw : IsWild (Bt e B0) := by
    obtain ⟨v, hv, hv1⟩ := hwild
    exact ⟨v, isRoot_coxPoly_Bt he hv, hv1⟩
  rw [← hρ]
  exact spectral_dominant (Bt_skew he) Bt_upper (isConnected_Bt he hconn hg) hw st μ
    (isRoot_coxPoly_Bt he hμ) (by rw [hρ]; exact hne)

/-- The normalized Coxeter powers converge to the forward Perron projection. -/
theorem perron_limit_plusS (h : IsSymz d B0) (hup : UpperLabelled B0) (hc : IsConnected B0)
    (hw : IsWild B0) (sd : SpectralData B0) (x : Fin n → ℝ) :
    Filter.Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ x)) Filter.atTop
      (nhds ((ellPS d sd ⬝ᵥ x / ellPS d sd ⬝ᵥ sd.yp) • sd.yp)) := by
  have hne : ellPS d sd ≠ 0 := by
    intro he
    have hpos := (axisFactsS h hup hc hw sd).ellP_yp
    simp [he] at hpos
  refine dominant_limit (lt_trans zero_lt_one sd.one_lt) (by rw [charpoly_toReal_coxeter]; exact sd.simple)
    ?_ sd.yp_eig (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos) (ellPS_coxeter h hup sd) hne x
  intro μ hμ hμne
  rw [charpoly_toReal_coxeter, coxPoly_map_complex] at hμ
  exact spectral_dominantS h hc hw sd μ hμ hμne

/-- For large `k`, `Φ^k w` has the sign of `ℓ⁺(w)` (Perron limit). -/
lemma eventual_signS (hskew : IsSymz d B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (w : Fin n → Vec n)
    (hℓne : ∀ a, ev (ellPS d sd) (w a) ≠ 0) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ a,
      (Nonneg (coxeter B0 ^ k *ᵥ w a) ↔ 0 < ev (ellPS d sd) (w a)) := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ∀ a i, 0 < ev (ellPS d sd) (w a) *
      ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp
      (perron_limit_plusS hskew hup hconn hwild sd (vR (w a)))
    have hpos : 0 < ev (ellPS d sd) (w a) *
        ((ellPS d sd ⬝ᵥ vR (w a) / ellPS d sd ⬝ᵥ sd.yp) • sd.yp) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← ev_eq_dotProduct]
      have := sd.yp_pos i
      have hyp := (axisFactsS hskew hup hconn hwild sd).ellP_yp
      have h2 : 0 < ev (ellPS d sd) (w a) * ev (ellPS d sd) (w a) := mul_self_pos.2 (hℓne a)
      have : ev (ellPS d sd) (w a) * (ev (ellPS d sd) (w a) / ellPS d sd ⬝ᵥ sd.yp * sd.yp i) =
          (ev (ellPS d sd) (w a) * ev (ellPS d sd) (w a)) / ellPS d sd ⬝ᵥ sd.yp * sd.yp i := by ring
      rw [this]; positivity
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, fun k hk a => ?_⟩
  have hcoord : ∀ i, 0 < ev (ellPS d sd) (w a) * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
    intro i
    have h := hK k hk a i
    have e : ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i =
        (sd.ρ ^ k)⁻¹ * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
      rw [← DerivedModel.toReal_pow, toReal_mulVec]; simp [vR]
    rw [e] at h
    have hρk : 0 < (sd.ρ ^ k)⁻¹ := by have := sd.one_lt; positivity
    nlinarith
  constructor
  · intro hnn
    by_contra hle; push Not at hle
    have := hcoord i0
    have h0 : (0 : ℝ) ≤ ((coxeter B0 ^ k *ᵥ w a) i0 : ℝ) := by exact_mod_cast hnn i0
    rcases eq_or_lt_of_le hle with h | h
    · exact hℓne a h
    · nlinarith
  · intro hpos i
    have := hcoord i
    have : (0 : ℝ) < ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := pos_of_mul_pos_right this hpos.le
    exact_mod_cast this.le

end QuiverMutation.SkewSel
