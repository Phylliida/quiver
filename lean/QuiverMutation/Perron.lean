import QuiverMutation.PerronLimit
import QuiverMutation.Transjective

/-!
# Lemma `perron` (b), (c), (e) and the function `u` on the transjective component

* `p(Φ^m x) = ρ^m p(x)` and `q(Φ^m x) = ρ^{-m} q(x)` for `m ∈ ℤ`;
* `p, q > 0` on the classes of `τ^m P_i`, and `u(τ^m P_i) = ρ^{2m} u(P_i)`;
* (c) `ℓ⁺(y⁺) > 0`, because `Φ^k [P_i]` is a nonpositive vector for `k ≥ 1`;
* (e) `p(R) < 0 < q(R)` for every regular module `R` (de la Peña–Takane, through (d)).
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ} {B : Mat n}

/-- `p/q` on an integer vector. -/
noncomputable def uval (sd : SpectralData B) (v : Vec n) : ℝ := ev (pF sd) v / ev (qF sd) v

lemma vR_mulVec (M : Mat n) (v : Vec n) : vR (M *ᵥ v) = toReal M *ᵥ vR v :=
  (toReal_mulVec M v).symm

lemma coxPow_one_eq (hskew : IsSkew B) (hup : UpperLabelled B) :
    coxPow (companion_isUnitri B) 1 = coxeter B := by
  simp [coxPow, coxUnit, coxeter, cartan_eq_companion_add hskew hup]

lemma ev_pF_coxeter (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (v : Vec n) :
    ev (pF sd) (coxeter B *ᵥ v) = sd.ρ * ev (pF sd) v := by
  rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, pF, neg_dotProduct, neg_dotProduct,
    ellP_coxeter hskew hup]
  ring

lemma ev_qF_coxeter (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (v : Vec n) :
    ev (qF sd) (coxeter B *ᵥ v) = sd.ρ⁻¹ * ev (qF sd) v := by
  rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, qF, neg_dotProduct, neg_dotProduct,
    ellM_coxeter hskew hup]
  ring

/-- `p(Φ^m v) = ρ^m p(v)`. -/
lemma ev_pF_coxPow (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (v : Vec n) : ev (pF sd) (coxPow (companion_isUnitri B) m *ᵥ v) = sd.ρ ^ m * ev (pF sd) v := by
  have hU := companion_isUnitri B
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have h1 : ∀ w, ev (pF sd) ((coxUnit hU).val *ᵥ w) = sd.ρ * ev (pF sd) w := fun w => by
    rw [show (coxUnit hU).val = coxeter B from coxPow_one_eq hskew hup ▸ by simp [coxPow]]
    exact ev_pF_coxeter hskew hup sd w
  have h2 : ∀ w, ev (pF sd) (((coxUnit hU)⁻¹ : (Mat n)ˣ).val *ᵥ w) = sd.ρ⁻¹ * ev (pF sd) w := by
    intro w
    have := h1 ((((coxUnit hU)⁻¹ : (Mat n)ˣ).val) *ᵥ w)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    field_simp; linarith
  have hnat : ∀ k : ℕ, ∀ w, ev (pF sd) (((coxUnit hU) ^ k).val *ᵥ w) = sd.ρ ^ k * ev (pF sd) w ∧
      ev (pF sd) ((((coxUnit hU)⁻¹) ^ k).val *ᵥ w) = (sd.ρ⁻¹) ^ k * ev (pF sd) w := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro w
      simp only [pow_succ, Units.val_mul, ← mulVec_mulVec]
      rw [(ih _).1, (ih _).2, h1, h2]
      constructor <;> ring
  unfold coxPow
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]; exact (hnat k v).1
  · rw [zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]; exact (hnat k v).2

/-- `q(Φ^m v) = ρ^{-m} q(v)`. -/
lemma ev_qF_coxPow (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (v : Vec n) :
    ev (qF sd) (coxPow (companion_isUnitri B) m *ᵥ v) = sd.ρ ^ (-m) * ev (qF sd) v := by
  have hU := companion_isUnitri B
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have h1 : ∀ w, ev (qF sd) ((coxUnit hU).val *ᵥ w) = sd.ρ⁻¹ * ev (qF sd) w := fun w => by
    rw [show (coxUnit hU).val = coxeter B from coxPow_one_eq hskew hup ▸ by simp [coxPow]]
    exact ev_qF_coxeter hskew hup sd w
  have h2 : ∀ w, ev (qF sd) (((coxUnit hU)⁻¹ : (Mat n)ˣ).val *ᵥ w) = sd.ρ * ev (qF sd) w := by
    intro w
    have := h1 ((((coxUnit hU)⁻¹ : (Mat n)ˣ).val) *ᵥ w)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    field_simp at this ⊢; linarith
  have hnat : ∀ k : ℕ, ∀ w, ev (qF sd) (((coxUnit hU) ^ k).val *ᵥ w) = (sd.ρ⁻¹) ^ k * ev (qF sd) w ∧
      ev (qF sd) ((((coxUnit hU)⁻¹) ^ k).val *ᵥ w) = sd.ρ ^ k * ev (qF sd) w := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro w
      simp only [pow_succ, Units.val_mul, ← mulVec_mulVec]
      rw [(ih _).1, (ih _).2, h1, h2]
      constructor <;> ring
  unfold coxPow
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]; exact (hnat k v).1
  · rw [zpow_neg, zpow_natCast, ← inv_pow, neg_neg, zpow_natCast]; exact (hnat k v).2

lemma pF_tclass (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : ev (pF sd) (tclass B m i) = sd.ρ ^ m * (sd.ρ⁻¹ * sd.ym i) := by
  rw [tclass, ev_pF_coxPow hskew hup, pF_projClass hskew hup]

lemma qF_tclass (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : ev (qF sd) (tclass B m i) = sd.ρ ^ (-m) * (sd.ρ * sd.yp i) := by
  rw [tclass, ev_qF_coxPow hskew hup, qF_projClass hskew hup]

lemma pF_tclass_pos (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : 0 < ev (pF sd) (tclass B m i) := by
  have := sd.one_lt
  rw [pF_tclass hskew hup]
  exact mul_pos (zpow_pos (by linarith) _) (mul_pos (inv_pos.2 (by linarith)) (sd.ym_pos i))

lemma qF_tclass_pos (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : 0 < ev (qF sd) (tclass B m i) := by
  have := sd.one_lt
  rw [qF_tclass hskew hup]
  exact mul_pos (zpow_pos (by linarith) _) (mul_pos (by linarith) (sd.yp_pos i))

/-- `u(τ^m P_i) = ρ^{2m} u(P_i)`. -/
lemma uval_tclass (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : uval sd (tclass B m i) = sd.ρ ^ (2 * m) * uval sd (tclass B 0 i) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  simp only [uval, pF_tclass hskew hup, qF_tclass hskew hup, zpow_zero, neg_zero, one_mul]
  have hq : sd.ρ * sd.yp i ≠ 0 := mul_ne_zero hρ (sd.yp_pos i).ne'
  rw [zpow_neg, two_mul, zpow_add₀ hρ]
  field_simp

lemma uval_tclass_pos (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ)
    (i : Fin n) : 0 < uval sd (tclass B m i) :=
  div_pos (pF_tclass_pos hskew hup sd m i) (qF_tclass_pos hskew hup sd m i)

/-! ### (c) and (e), in the model -/

namespace DerivedModel

variable (D : DerivedModel B)

lemma coxPow_natCast (k : ℕ) :
    coxPow (companion_isUnitri B) (k : ℤ) = (coxPow (companion_isUnitri B) 1) ^ k := by
  unfold coxPow
  rw [zpow_natCast, zpow_one, Units.val_pow_eq_pow_val]

lemma toReal_pow (M : Mat n) (k : ℕ) : toReal (M ^ k) = toReal M ^ k :=
  map_pow (RingHom.mapMatrix (Int.castRingHom ℝ)) M k

include D in
/-- For `k ≥ 1`, `Φ^k [P_i] = -[I]` is a nonpositive vector. -/
lemma tclass_nonpos (hskew : IsSkew B) (hup : UpperLabelled B) {m : ℤ} (hm : 1 ≤ m) (i : Fin n) :
    Nonpos (tclass B m i) := by
  have h := D.cls_mod_nonneg _ (D.sh_tobj_isMod (x := (m, i)) hm)
  rw [D.cls_sh, D.cls_tobj hskew hup] at h
  intro j; have := h j; simp at this; linarith

include D in
/-- **Lemma `perron`(c)**: `ℓ⁺(y⁺) > 0`. -/
theorem ellP_yp_pos (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i : Fin n) : 0 < ellP sd ⬝ᵥ sd.yp := by
  have hne := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hlim := perron_limit_plus hskew hup hconn hwild sd (vR (projClass B i))
  set c := ellP sd ⬝ᵥ vR (projClass B i) / ellP sd ⬝ᵥ sd.yp
  -- the terms are eventually nonpositive in coordinate `i`
  have hev : ∀ᶠ k : ℕ in atTop,
      ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B)) ^ k *ᵥ vR (projClass B i))) i ≤ 0 := by
    refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
    have : (toReal (coxeter B)) ^ k *ᵥ vR (projClass B i) = vR (tclass B k i) := by
      rw [tclass, coxPow_natCast, coxPow_one_eq hskew hup, vR_mulVec, toReal_pow]
    rw [this]
    have hρk : 0 < (sd.ρ ^ k)⁻¹ := inv_pos.2 (pow_pos (by linarith [sd.one_lt]) k)
    simp only [Pi.smul_apply, smul_eq_mul, vR]
    exact mul_nonpos_of_nonneg_of_nonpos hρk.le (by
      exact_mod_cast D.tclass_nonpos hskew hup (by exact_mod_cast hk) i i)
  have hci : c * sd.yp i ≤ 0 := by
    have := (continuous_apply i).continuousAt.tendsto.comp hlim
    exact le_of_tendsto this hev
  have hc : c ≤ 0 := by
    by_contra h; push Not at h; exact absurd hci (not_le.2 (mul_pos h (sd.yp_pos i)))
  have hnum : ellP sd ⬝ᵥ vR (projClass B i) < 0 := by
    have := pF_projClass hskew hup sd i
    rw [ev_eq_dotProduct, pF, neg_dotProduct] at this
    have hp : 0 < sd.ρ⁻¹ * sd.ym i :=
      mul_pos (inv_pos.2 (by linarith [sd.one_lt])) (sd.ym_pos i)
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exfalso
    have : 0 < c := div_pos_of_neg_of_neg hnum h
    linarith
  · exact h

/-- **Lemma `perron`(e)**: `p(R) < 0 < q(R)` for a regular module `R`. -/
theorem perron_regular (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i : Fin n) {R : D.Obj} (hR : D.IsRegular R) :
    ev (pF sd) (D.cls R) < 0 ∧ 0 < ev (qF sd) (D.cls R) := by
  have hyp := D.ellP_yp_pos hskew hup hconn hwild sd i
  obtain ⟨c, hc, hlim⟩ := D.dlPT_plus sd R hR.1 hR.2.1 hR.2.2
  obtain ⟨c', hc', hlim'⟩ := D.dlPT_minus sd R hR.1 hR.2.1 hR.2.2
  have h1 := tendsto_nhds_unique hlim (perron_limit_plus hskew hup hconn hwild sd (vR (D.cls R)))
  have h2 := tendsto_nhds_unique hlim' (perron_limit_minus hskew hup hconn hwild sd (vR (D.cls R)))
  have e1 : c = ellP sd ⬝ᵥ vR (D.cls R) / ellP sd ⬝ᵥ sd.yp := by
    have := congrFun h1 i; simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ (sd.yp_pos i).ne' this
  have e2 : c' = ellM sd ⬝ᵥ vR (D.cls R) / ellM sd ⬝ᵥ sd.ym := by
    have := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ (sd.ym_pos i).ne' this
  have hym : ellM sd ⬝ᵥ sd.ym < 0 := by
    rw [ellM_ym_eq hskew hup]; nlinarith [sd.one_lt]
  constructor
  · rw [ev_eq_dotProduct, pF, neg_dotProduct, neg_lt_zero]
    have : ellP sd ⬝ᵥ vR (D.cls R) = c * (ellP sd ⬝ᵥ sd.yp) := by
      rw [e1, div_mul_cancel₀ _ hyp.ne']
    rw [this]; exact mul_pos hc hyp
  · rw [ev_eq_dotProduct, qF, neg_dotProduct, neg_pos]
    have : ellM sd ⬝ᵥ vR (D.cls R) = c' * (ellM sd ⬝ᵥ sd.ym) := by
      rw [e2, div_mul_cancel₀ _ hym.ne]
    rw [this]; exact mul_neg_of_pos_of_neg hc' hym

end DerivedModel

end QuiverMutation
