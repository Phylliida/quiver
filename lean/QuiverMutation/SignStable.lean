import QuiverMutation.TauShift
import QuiverMutation.ClusterCat
import QuiverMutation.Slices
import QuiverMutation.AxisFacts

/-!
# Proposition `signstable` (writeup §5.7)

By Lemma `tau-shift` (`TauShift.lean`, a theorem), every seed `t` has, up to relabelling, a *sign-stable* version `t*`:
every `c`-vector `w` of `t*` is positive exactly when `q(w) > 0`. Indeed the `c`-vectors of `t'_k`
are `Φ^{-k} c'_a`, and `ρ^{-k} Φ^{-k} x → (ℓ⁻(x)/ℓ⁻(y⁻)) y⁻` with `y⁻ > 0`, `ℓ⁻(y⁻) < 0`, and
`q = -ℓ⁻` does not vanish on real roots (Lemma `perron`).
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ} {B : Mat n}

/-- **Proposition `signstable`**, from Lemma `tau-shift` (no derived or cluster category). -/
theorem signstable_of_tauShift (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (hF : AxisFacts sd) (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B ks').B = relabel π (seedOf B ks).B ∧
      ∀ a, (Nonneg ((seedOf B ks').cvec a) ↔ 0 < ev (qF sd) ((seedOf B ks').cvec a)) := by
  obtain ⟨ks1, π, hB1, hshift⟩ := tauShift hskew hup hconn hwild ks
  set c' : Fin n → Vec n := (seedOf B ks1).cvec
  have hroot : ∀ a, IsRealRoot (cartan B) (c' a) :=
    ((speyerThomas B hskew hup c').1 ⟨ks1, 1, fun _ => rfl⟩).1
  have hq0 : ∀ a, ev (qF sd) (c' a) ≠ 0 :=
    fun a => (hF.pq_ne (hroot a)).2
  have hym := ellM_ym_eq hskew hup sd
  have hyp := hF.ellP_yp
  have hymneg : ellM sd ⬝ᵥ sd.ym < 0 := by rw [hym]; nlinarith [sd.one_lt]
  set d : Fin n → ℝ := fun a => ellM sd ⬝ᵥ vR (c' a) / ellM sd ⬝ᵥ sd.ym
  have hd : ∀ a, d a = ev (qF sd) (c' a) / (-(ellM sd ⬝ᵥ sd.ym)) := by
    intro a
    simp only [d, ev_eq_dotProduct, qF, neg_dotProduct]
    rw [div_neg, neg_div, neg_neg]
  have hdpos : ∀ a, 0 < d a * ev (qF sd) (c' a) := by
    intro a; rw [hd]
    have := mul_self_pos.2 (hq0 a)
    rw [div_mul_eq_mul_div]
    exact div_pos (by nlinarith) (by linarith)
  have hlim : ∀ a, Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((coxInvR B) ^ k *ᵥ vR (c' a))) atTop
      (𝓝 (d a • sd.ym)) := fun a => perron_limit_minus hskew hup hconn hwild sd (vR (c' a))
  have hev : ∀ᶠ k : ℕ in atTop, ∀ a i,
      0 < ev (qF sd) (c' a) * ((sd.ρ ^ k)⁻¹ • ((coxInvR B) ^ k *ᵥ vR (c' a))) i := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp (hlim a)
    have hpos : 0 < ev (qF sd) (c' a) * (d a • sd.ym) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := sd.ym_pos i
      have := hdpos a
      nlinarith
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  have hk := hk0 k0 le_rfl
  obtain ⟨ksk, hC, hB⟩ := hshift k0
  refine ⟨ksk, π, by rw [hB, hB1], fun a => ?_⟩
  -- the `c`-vectors of `t'_{k₀}` are `Φ^{-k₀} c'_a`
  have hcv : (seedOf B ksk).cvec a = coxPow (companion_isUnitri B) (-(k0 : ℤ)) *ᵥ c' a := by
    ext i; simp only [Seed.cvec, hC, mul_apply, mulVec, dotProduct, c']
  have hR : vR ((seedOf B ksk).cvec a) = (coxInvR B) ^ k0 *ᵥ vR (c' a) := by
    rw [hcv, vR_mulVec]
    congr 1
    rw [coxInvR, ← DerivedModel.toReal_pow]
    congr 1
    simp only [coxPow]
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val]
  have hρk : 0 < (sd.ρ ^ k0)⁻¹ := inv_pos.2 (pow_pos (by linarith [sd.one_lt]) k0)
  have hsign : ∀ i, 0 < ev (qF sd) (c' a) * ((seedOf B ksk).cvec a i : ℝ) := by
    intro i
    have h1 := hk a i
    rw [← hR] at h1
    simp only [Pi.smul_apply, smul_eq_mul, vR] at h1
    have : ev (qF sd) (c' a) * ((sd.ρ ^ k0)⁻¹ * ((seedOf B ksk).cvec a i : ℝ)) =
        (sd.ρ ^ k0)⁻¹ * (ev (qF sd) (c' a) * ((seedOf B ksk).cvec a i : ℝ)) := by ring
    rw [this] at h1
    exact pos_of_mul_pos_right h1 hρk.le
  have hq' : ev (qF sd) ((seedOf B ksk).cvec a) = sd.ρ ^ (-(-(k0 : ℤ))) * ev (qF sd) (c' a) := by
    rw [hcv, ev_qF_coxPow hskew hup]
  have hρpow : 0 < sd.ρ ^ (-(-(k0 : ℤ))) := zpow_pos (by linarith [sd.one_lt]) _
  have hn : 0 < n := pos_of_spectralData sd
  rcases lt_or_gt_of_ne (hq0 a) with hneg | hpos
  · -- negative: the `c`-vector is negative and `q < 0`
    have hv : ∀ i, (seedOf B ksk).cvec a i < 0 := by
      intro i; have := hsign i
      have : ((seedOf B ksk).cvec a i : ℝ) < 0 := by nlinarith
      exact_mod_cast this
    constructor
    · intro hnn; have := hnn ⟨0, hn⟩; have := hv ⟨0, hn⟩; omega
    · intro h; rw [hq'] at h; nlinarith
  · have hv : ∀ i, 0 < (seedOf B ksk).cvec a i := by
      intro i; have := hsign i
      have : (0 : ℝ) < (seedOf B ksk).cvec a i := by nlinarith
      exact_mod_cast this
    exact ⟨fun _ => by rw [hq']; exact mul_pos hρpow hpos, fun _ i => (hv i).le⟩

namespace DerivedModel

variable (D : DerivedModel B)

include D in
/-- `q` does not vanish on real roots (Lemma `perron`(e) and positivity on `T`). -/
lemma ev_qF_ne_zero [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : Vec n}
    (hβ : IsRealRoot (cartan B) β) : ev (qF sd) β ≠ 0 := by
  rcases D.realRoot_cases hskew hup hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
  · exact (D.qv_tobj_pos sd hskew hup x).ne'
  · rw [ev_neg, neg_ne_zero]; exact (D.qv_tobj_pos sd hskew hup x).ne'
  · exact (D.perron_regular hskew hup hconn hwild sd i0 hR).2.ne'
  · rw [ev_neg, neg_ne_zero]; exact (D.perron_regular hskew hup hconn hwild sd i0 hR).2.ne'

-- `C` and `i0` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Proposition `signstable`**, with a cluster category `C` for `D` (not used any more: the proof
is `signstable_of_tauShift`). -/
theorem signstable_of_cluster (C : D.ClusterModel) (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (hF : AxisFacts sd) (i0 : Fin n)
    (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B ks').B = relabel π (seedOf B ks).B ∧
      ∀ a, (Nonneg ((seedOf B ks').cvec a) ↔ 0 < ev (qF sd) ((seedOf B ks').cvec a)) :=
  signstable_of_tauShift hskew hup hconn hwild sd hF ks

-- `D` and `i0` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
include D in
/-- **Proposition `signstable`** (from Lemma `tau-shift`; the model `D` is not used). -/
theorem signstable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (hF : AxisFacts sd) (i0 : Fin n) (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B ks').B = relabel π (seedOf B ks).B ∧
      ∀ a, (Nonneg ((seedOf B ks').cvec a) ↔ 0 < ev (qF sd) ((seedOf B ks').cvec a)) := by
  exact signstable_of_tauShift hskew hup hconn hwild sd hF ks

end DerivedModel

end QuiverMutation
