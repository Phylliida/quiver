import QuiverMutation.E2E.A_XTree

/-!
# E2E (A9): Theorem X′, the heights of the chamber (part 1)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9). For a `δ`-good `u` (`J = (1+δ)/δ`):

* `jbound`: every positive root `β` of `φ_u` has `|ℓ⁺(β)| ≤ J φ_u(β)` and `u|ℓ⁻(β)| ≤ J φ_u(β)` (the three kinds of
  positive roots of `posSys_phiU'`; `δ`-goodness keeps the walls `tu` at log-distance `≥ δ`);
* `iter_bound`: `|φ_u(Φ^k β)| ≤ 2 ρ^{n−1} J φ_u(β)` for `k ≤ n − 1`;
* `coord_lower`: a real root with a nonzero coordinate `j` in the chamber basis `w e_·` has `|φ_u| ≥ φ_u(w e_j)`;
* `sum_le_of_rec`, `coef_sum_le`: the section class `π_i = tclass B (k_i) i` has coordinates summing to
  `≤ (1+T)^n` (`T` bounds the weights; duality `χ(π_i, w e_b) = δ_ib` of `SecFrame`);
* `pi_height`: `φ_u(π_i) ≥ √u · min(δ,2) · √(y⁻_i y⁺_i)` (`TF.heights`, `p(π_i) q(π_i) = y⁻_i y⁺_i`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- **The recursion bound**: `V_d ≤ E_d + T Σ_{c<d} V_c` gives `Σ_{c<d} V_c ≤ (1+T)^d Σ_{c<d} E_c`. -/
lemma sum_le_of_rec {V Ev : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hE : ∀ d, 0 ≤ Ev d)
    (hrec : ∀ d, V d ≤ Ev d + T * ∑ c ∈ Finset.range d, V c) :
    ∀ d, ∑ c ∈ Finset.range d, V c ≤ (1 + T) ^ d * ∑ c ∈ Finset.range d, Ev c := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := hrec d
    have hE0 : 0 ≤ ∑ c ∈ Finset.range d, Ev c := Finset.sum_nonneg fun c _ => hE c
    have hp : 1 ≤ (1 + T) ^ (d + 1) := one_le_pow₀ (by linarith)
    have hEd := hE d
    calc ∑ c ∈ Finset.range d, V c + V d ≤ (1 + T) * ∑ c ∈ Finset.range d, V c + Ev d := by nlinarith
      _ ≤ (1 + T) * ((1 + T) ^ d * ∑ c ∈ Finset.range d, Ev c) + Ev d := by
          have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + T)
          linarith
      _ ≤ (1 + T) ^ (d + 1) * (∑ c ∈ Finset.range d, Ev c + Ev d) := by
          have h3 : Ev d ≤ (1 + T) ^ (d + 1) * Ev d := le_mul_of_one_le_left hEd hp
          have e : (1 + T) * ((1 + T) ^ d * ∑ c ∈ Finset.range d, Ev c) =
              (1 + T) ^ (d + 1) * ∑ c ∈ Finset.range d, Ev c := by ring
          rw [e, mul_add]; linarith

section Heights

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

lemma ev_pF_eq (v : Vec n) : ev (pF sd) v = -ev (ellP sd) v := by simp [pF, ev, Finset.sum_neg_distrib]

lemma ev_qF_eq (v : Vec n) : ev (qF sd) v = -ev (ellM sd) v := by simp [qF, ev, Finset.sum_neg_distrib]

/-- **The `δ`-margin bound** for every positive root of a `δ`-good `φ_u`. -/
theorem jbound {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    {β : Vec n} (hβ : β ∈ PosSys B (phiU sd u)) :
    |ev (ellP sd) β| ≤ (1 + δ) / δ * ev (phiU sd u) β ∧
      u * |ev (ellM sd) β| ≤ (1 + δ) / δ * ev (phiU sd u) β := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h; have := hgood x; rw [h, sub_self, abs_zero] at this; linarith
  have hφ0 : 0 < ev (phiU sd u) β := hβ.2
  have hJ1 : 1 ≤ (1 + δ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  rw [posSys_phiU' hskew hup hconn hwild sd hu hgen] at hβ
  rcases hβ with ⟨x, hx, rfl⟩ | ⟨hpr, hT1, hT2⟩ | ⟨x, hx, rfl⟩
  · -- `β = [X]`, `tu(X) < u`
    simp only [Set.mem_setOf_eq] at hx
    have hp := pF_tclass_pos hskew hup sd x.1 x.2
    have hq := qF_tclass_pos hskew hup sd x.1 x.2
    set p0 := ev (pF sd) (tclass B x.1 x.2)
    set q0 := ev (qF sd) (tclass B x.1 x.2)
    have htu : tu sd x = p0 / q0 := rfl
    have hτ := tu_pos hskew hup sd x
    have hlog : δ ≤ Real.log u - Real.log (tu sd x) := by
      have := hgood x
      rwa [abs_of_nonneg (by linarith [Real.log_lt_log hτ hx])] at this
    have hτu : tu sd x * (1 + δ) ≤ u := by
      have h1 : Real.exp δ ≤ u / tu sd x := by
        rw [← Real.exp_log (div_pos hu hτ), Real.log_div hu.ne' hτ.ne']
        exact Real.exp_le_exp.2 hlog
      rw [le_div_iff₀ hτ] at h1; nlinarith
    have hp0 : p0 = tu sd x * q0 := by rw [htu]; field_simp
    have hφ : ev (phiU sd u) (tclass B x.1 x.2) = u * q0 - p0 := by rw [ev_phiU]
    have hkey : u * q0 * δ ≤ (1 + δ) * (u * q0 - p0) := by
      rw [hp0]; nlinarith
    rw [hφ, ← neg_neg (ev (ellP sd) _), ← ev_pF_eq hskew hup hconn hwild sd, abs_neg, abs_of_pos hp,
      ← neg_neg (ev (ellM sd) _), ← ev_qF_eq hskew hup hconn hwild sd, abs_neg, abs_of_pos hq]
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      have : p0 ≤ u * q0 := by rw [hp0]; nlinarith
      nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  · -- regular
    obtain ⟨hp, hq⟩ := perron_regular' hskew hup hconn hwild sd hpr hT1 hT2
    have hφ : ev (phiU sd u) β = u * ev (qF sd) β - ev (pF sd) β := ev_phiU sd u β
    rw [hφ, ← neg_neg (ev (ellP sd) _), ← ev_pF_eq hskew hup hconn hwild sd, abs_neg, abs_of_neg hp,
      ← neg_neg (ev (ellM sd) _), ← ev_qF_eq hskew hup hconn hwild sd, abs_neg, abs_of_pos hq]
    have hφ' : 0 < u * ev (qF sd) β - ev (pF sd) β := by nlinarith
    constructor
    · calc -ev (pF sd) β ≤ u * ev (qF sd) β - ev (pF sd) β := by nlinarith
        _ ≤ (1 + δ) / δ * (u * ev (qF sd) β - ev (pF sd) β) := le_mul_of_one_le_left hφ'.le hJ1
    · calc u * ev (qF sd) β ≤ u * ev (qF sd) β - ev (pF sd) β := by linarith
        _ ≤ (1 + δ) / δ * (u * ev (qF sd) β - ev (pF sd) β) := le_mul_of_one_le_left hφ'.le hJ1
  · -- `β = -[X]`, `tu(X) > u`
    simp only [Set.mem_setOf_eq, not_lt] at hx
    have hux : u < tu sd x := lt_of_le_of_ne hx (hgen x).symm
    have hp := pF_tclass_pos hskew hup sd x.1 x.2
    have hq := qF_tclass_pos hskew hup sd x.1 x.2
    set p0 := ev (pF sd) (tclass B x.1 x.2)
    set q0 := ev (qF sd) (tclass B x.1 x.2)
    have htu : tu sd x = p0 / q0 := rfl
    have hτ := tu_pos hskew hup sd x
    have hlog : δ ≤ Real.log (tu sd x) - Real.log u := by
      have := hgood x
      rwa [abs_of_nonpos (by linarith [Real.log_lt_log hu hux]), neg_sub] at this
    have hτu : u * (1 + δ) ≤ tu sd x := by
      have h1 : Real.exp δ ≤ tu sd x / u := by
        rw [← Real.exp_log (div_pos hτ hu), Real.log_div hτ.ne' hu.ne']
        exact Real.exp_le_exp.2 hlog
      rw [le_div_iff₀ hu] at h1; nlinarith
    have hp0 : p0 = tu sd x * q0 := by rw [htu]; field_simp
    have hφ : ev (phiU sd u) (-tclass B x.1 x.2) = p0 - u * q0 := by
      rw [ev_neg, ev_phiU]; ring
    rw [hφ, ev_neg, abs_neg, ev_neg, abs_neg, ← neg_neg (ev (ellP sd) (tclass B x.1 x.2)),
      ← ev_pF_eq hskew hup hconn hwild sd, abs_neg, abs_of_pos hp,
      ← neg_neg (ev (ellM sd) (tclass B x.1 x.2)), ← ev_qF_eq hskew hup hconn hwild sd, abs_neg,
      abs_of_pos hq]
    have hkey : p0 * δ ≤ (1 + δ) * (p0 - u * q0) := by rw [hp0]; nlinarith
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      have : u * q0 ≤ p0 := by rw [hp0]; nlinarith
      nlinarith

omit hconn hwild in
lemma ev_pF_coxeter_pow (k : ℕ) (v : Vec n) :
    ev (pF sd) ((coxeter B) ^ k *ᵥ v) = sd.ρ ^ k * ev (pF sd) v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ev_pF_coxeter hskew hup, ih]; ring

omit hconn hwild in
lemma ev_qF_coxeter_pow (k : ℕ) (v : Vec n) :
    ev (qF sd) ((coxeter B) ^ k *ᵥ v) = (sd.ρ⁻¹) ^ k * ev (qF sd) v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ev_qF_coxeter hskew hup, ih]; ring

/-- **Iterates**: `|φ_u(Φ^k β)| ≤ 2 ρ^{n−1} J φ_u(β)` for every positive root `β` and `k ≤ n − 1`. -/
theorem iter_bound {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) {β : Vec n} (hβ : β ∈ PosSys B (phiU sd u))
    {k : ℕ} (hk : k ≤ n - 1) :
    |ev (phiU sd u) ((coxeter B) ^ k *ᵥ β)| ≤ 2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ * ev (phiU sd u) β) := by
  obtain ⟨h1, h2⟩ := jbound hskew hup hconn hwild sd hu hδ hgood hβ
  have hρ1 := sd.one_lt
  have hρk : sd.ρ ^ k ≤ sd.ρ ^ (n - 1) := pow_le_pow_right₀ hρ1.le hk
  have hρk' : (sd.ρ⁻¹) ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hρ1.le)
  have hρk0 : 0 ≤ (sd.ρ⁻¹) ^ k := pow_nonneg (inv_nonneg.2 (by linarith)) _
  have hρn : 1 ≤ sd.ρ ^ (n - 1) := one_le_pow₀ hρ1.le
  rw [ev_phiU, ev_qF_coxeter_pow hskew hup sd, ev_pF_coxeter_pow hskew hup sd,
    ev_qF_eq hskew hup hconn hwild sd, ev_pF_eq hskew hup hconn hwild sd]
  set X := (1 + δ) / δ * ev (phiU sd u) β
  have hX : 0 ≤ X := le_trans (mul_nonneg hu.le (abs_nonneg _)) h2
  calc |u * ((sd.ρ⁻¹) ^ k * -ev (ellM sd) β) - sd.ρ ^ k * -ev (ellP sd) β|
      ≤ (sd.ρ⁻¹) ^ k * (u * |ev (ellM sd) β|) + sd.ρ ^ k * |ev (ellP sd) β| := by
        have e : u * ((sd.ρ⁻¹) ^ k * -ev (ellM sd) β) - sd.ρ ^ k * -ev (ellP sd) β =
            -((sd.ρ⁻¹) ^ k * (u * ev (ellM sd) β)) + sd.ρ ^ k * ev (ellP sd) β := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρk0, abs_of_pos hu,
          abs_of_pos (pow_pos (show (0 : ℝ) < sd.ρ by linarith) k)]
    _ ≤ 1 * X + sd.ρ ^ (n - 1) * X :=
        add_le_add (mul_le_mul hρk' h2 (by positivity) zero_le_one)
          (mul_le_mul hρk h1 (abs_nonneg _) (by positivity))
    _ ≤ 2 * sd.ρ ^ (n - 1) * X := by nlinarith

omit hconn hwild in
/-- **A nonzero chamber coordinate**: for a frame `w` of `φ_u` (`PosSys = WPos w`, `N w = 1`) and a real root `v`
with `(N v)_j ≠ 0`, `φ_u(w e_j) ≤ |φ_u(v)|`. -/
theorem coord_lower {u : ℝ} {w N : Mat n} (hw : IsW (cartan B) w) (hNw : N * w = 1) (hpos : ∀ a, 0 < ev (phiU sd u) (w *ᵥ simple a)) {v : Vec n}
    (hv : IsRealRoot (cartan B) v) {j : Fin n} (hj : (N *ᵥ v) j ≠ 0) :
    ev (phiU sd u) (w *ᵥ simple j) ≤ |ev (phiU sd u) v| := by
  have key : ∀ u' : Vec n, PosRoot B u' → u' j ≠ 0 →
      ev (phiU sd u) (w *ᵥ simple j) ≤ ev (phiU sd u) (w *ᵥ u') := by
    intro u' hu' hj'
    have h1 : (1 : ℤ) ≤ u' j := by have := hu'.2 j; omega
    rw [Caps.ev_mulVec_expand (phiU sd u) w u']
    have hnn : ∀ a ∈ Finset.univ, 0 ≤ ev (phiU sd u) (w *ᵥ simple a) * (u' a : ℝ) :=
      fun a _ => mul_nonneg (hpos a).le (by exact_mod_cast hu'.2 a)
    calc ev (phiU sd u) (w *ᵥ simple j) ≤ ev (phiU sd u) (w *ᵥ simple j) * (u' j : ℝ) :=
          le_mul_of_one_le_right (hpos j).le (by exact_mod_cast h1)
      _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ j)
  rcases wPos_or_neg hskew hw hv with ⟨u', hu', rfl⟩ | ⟨u', hu', huv⟩
  · rw [mulVec_mulVec, hNw, one_mulVec] at hj
    exact (key u' hu' hj).trans (le_abs_self _)
  · have hNv : N *ᵥ v = -u' := by
      rw [← neg_neg v, mulVec_neg, huv, mulVec_mulVec, hNw, one_mulVec]
    rw [hNv, Pi.neg_apply, neg_ne_zero] at hj
    have := key u' hu' hj
    rw [← huv, ev_neg] at this
    exact this.trans (neg_le_abs _)

end Heights

end QuiverMutation.E2E.A
