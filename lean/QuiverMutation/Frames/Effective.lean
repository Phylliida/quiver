import QuiverMutation.Frames.Finite
import QuiverMutation.ArrowIneq

/-!
# Effective versions of (F) and (W)

`normalized_frames_finite` uses a reference frame and `window` only gives some `M`; neither is an algorithm. Here
are the effective versions used by the paper.

## (E1) An explicit bound for normalized frames

* `frame_pairing`: for a frame `L` of `(U, Q)`, `L U⁻¹ Lᵀ = V⁻¹` (`V = companion Q`), so the inverse pairing
  `jU U α β = α U⁻¹ βᵀ` satisfies `jU U (ℓ⁺∘L) (ℓ⁻∘L) = jU V ℓ⁺ ℓ⁻` (`jU_frame`).
* `jU_ell`: `jU V ℓ⁺ ℓ⁻ = χ_Q(y⁺, y⁻) = −ρ ℓ⁺(y⁺)` (`ellM_ym`: `ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺)`), nonzero since `ℓ⁺(y⁺) > 0`.
* `normalized_bound`: for any left eigenvectors `λ₊ ≠ 0`, `λ₋ ≠ 0` of `c_U` for `ρ`, `ρ⁻¹`, every frame has
  `jU U λ₊ λ₋ ≠ 0`, and every normalized frame satisfies
  `|φ_u(L e_k)| ≤ 1 + u ρ (Σ_j |λ₊ j|) (ρ ℓ⁺(y⁺)) |λ₋ k| / |jU U λ₊ λ₋|`.
* `thm_finite`: the same bound written with `κ_Q = χ_V(y⁺, y⁻)/(λ₊ U⁻¹ λ₋ᵀ)`, and the normalized frames lie in the
  explicit set of matrices whose `k`-th column is a real root with `|φ_u| ≤ H_k`, finite for generic `u`.

## (E2) Sign stability and an effective window

With `p = −ℓ⁺`, `q = −ℓ⁻` and a real root `x` of `Q`:
* `phi_nonneg_of_p_neg`, `phi_nonpos_of_p_pos`: `x ≥ 0`, `p(x) < 0` ⇒ `Φx ≥ 0`; `x ≤ 0`, `p(x) > 0` ⇒ `Φx ≤ 0`
  (the inversion set of `Φ` is `{P_m}`, and `p(P_m) = ρ⁻¹ y⁻_m > 0`);
* `phiInv_nonneg_of_q_pos`, `phiInv_nonpos_of_q_neg`: `x ≥ 0`, `q(x) > 0` ⇒ `Φ⁻¹x ≥ 0`; `x ≤ 0`, `q(x) < 0` ⇒
  `Φ⁻¹x ≤ 0` (the inversion set of `Φ⁻¹` is `{I_m}`, and `q(I_m) = −y⁺_m < 0`).

For a frame `L`, a time `M₊ ≥ 0` is *good* (`GoodPlus`) if every row at `M₊` has the sign of `ℓ⁺(L e_k)`, and
`M₋ ≥ 0` is good (`GoodMinus`) if every row at `−M₋` has the sign of `q(L e_k) = −ℓ⁻(L e_k)`. Good times exist
(`exists_goodPlus`, `exists_goodMinus`, by the Perron limits; for `m → −∞` the limit direction is `y⁻` with
`ℓ⁻(y⁻) < 0`), the signs are constant beyond them (`goodPlus_stable`, `goodMinus_stable`), and for ANY good pair the
orbit certifies iff it certifies at some `m ∈ [−M₋, M₊]` (`orbitCertifies_iff_good`). The least good pair is found
by iterating until the pattern matches.

## Map to `writeup/frames-decidability.tex`

| paper | Lean |
|---|---|
| `lem:psigns`(a) `χ_V(y⁺,y⁻) = −ρ ℓ⁺(y⁺) < 0` | `chiV_yp_ym` (and `ellM_ym`, `jU_ell`) |
| `lem:ab` the two Perron coefficients | `lemma_ab` (`kappaQ`, `frame_pairing`, `lamP_line`, `lamM_line`) |
| `thm:finite` finitely many normalized frames, explicit `H_k` | `thm_finite` (`normalized_bound`) |
| `cor:height` roots of bounded height | `cor_height` (`roots_bounded_finite` in `Finite.lean`) |
| `lem:inv` inversion sets | `lemma_inv` (`coxeter_nonpos_iff`, `coxeter_inv_nonpos_iff` in `Comb/Weyl.lean`) |
| `lem:stable` sign stability | `lemma_stable` (`phi_nonneg_of_p_neg`, …, `phiInv_nonpos_of_q_neg`) |
| `prop:window` the window | `prop_window` (`exists_goodPlus`, `exists_goodMinus`, `goodPlus_stable`, `goodMinus_stable`, `orbitCertifies_iff_good`) |
-/

namespace QuiverMutation.Frames

open Matrix Filter Topology

variable {n : ℕ}

section Effective

variable {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (hconn : IsConnected Q) (hwild : IsWild Q)
  (sd : SpectralData Q)

/-! ### The Perron vectors -/

include hskew hup in
/-- **`ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺)`** (from `V Φ = −Vᵀ` and `Φ y⁻ = ρ⁻¹ y⁻`). -/
lemma ellM_ym : ellM sd ⬝ᵥ sd.ym = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hR : toReal (companion Q) * toReal (coxeter Q) = -(toReal (companion Q))ᵀ := by
    rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hy : sd.ym = sd.ρ • (toReal (coxeter Q) *ᵥ sd.ym) := by
    rw [sd.ym_eig, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [ellM_dot, ellP_dot]
  simp only [chiR]
  conv_lhs => rw [hy]
  rw [mulVec_smul, mulVec_mulVec, hR, neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  ring

/-! ### (E1) The pairing and the explicit bound -/

/-- The inverse Euler pairing `α U⁻¹ βᵀ` of covectors. -/
noncomputable def jU (U : Mat n) (α β : Fin n → ℝ) : ℝ := α ⬝ᵥ (toReal U⁻¹ *ᵥ β)

lemma jU_smul (U : Mat n) (a b : ℝ) (α β : Fin n → ℝ) : jU U (a • α) (b • β) = a * b * jU U α β := by
  simp only [jU, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- **The pairing identity** `L U⁻¹ Lᵀ = V⁻¹`. -/
lemma frame_pairing {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    L * (companionAt B σ)⁻¹ * Lᵀ = (companion Q)⁻¹ := by
  have hU : IsUnit (companionAt B σ).det := by
    have h1 : (companionAt B σ).det = 1 := det_eq_one_of_unitri (companion_isUnitri _)
    rw [h1]; exact isUnit_one
  have h : L * (companionAt B σ)⁻¹ * Lᵀ * companion Q = 1 := by
    calc L * (companionAt B σ)⁻¹ * Lᵀ * companion Q
        = L * (companionAt B σ)⁻¹ * (Lᵀ * companion Q * L) * L⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv L hL.det, Matrix.mul_one]
      _ = 1 := by
          rw [hL.1, Matrix.mul_assoc L, nonsing_inv_mul _ hU, Matrix.mul_one, mul_nonsing_inv L hL.det]
  exact (Matrix.inv_eq_left_inv h).symm

/-- The pairing is transported by frames. -/
lemma jU_frame {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    (α β : Fin n → ℝ) : jU (companionAt B σ) (α ᵥ* toReal L) (β ᵥ* toReal L) = jU (companion Q) α β := by
  have hP : toReal L * toReal (companionAt B σ)⁻¹ * (toReal L)ᵀ = toReal (companion Q)⁻¹ := by
    rw [← toReal_transpose, ← toReal_mul, ← toReal_mul, frame_pairing hL]
  simp only [jU]
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, hP]

include hskew hup in
/-- **`jU V ℓ⁺ ℓ⁻ = χ_Q(y⁺, y⁻) = −ρ ℓ⁺(y⁺)`.** -/
lemma jU_ell : jU (companion Q) (ellP sd) (ellM sd) = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) := by
  have hdet : IsUnit (companion Q).det := by rw [det_eq_one_of_unitri (companion_isUnitri Q)]; exact isUnit_one
  have hVV : toReal (companion Q) * toReal (companion Q)⁻¹ = 1 := by
    rw [← toReal_mul, mul_nonsing_inv _ hdet, toReal_one]
  rw [← ellM_ym hskew hup sd, jU, ellP_dot, ellM_dot]
  simp only [chiR]
  rw [ellM, ← mulVec_transpose, mulVec_mulVec, hVV, one_mulVec, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

include hskew hup in
/-- Left `ρ`-eigenvectors of `c_U` are multiples of `ℓ⁺ ∘ L`. -/
lemma lamP_line {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {lam : Fin n → ℝ} (hlam0 : lam ≠ 0)
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lam ⬝ᵥ x)) : ∃ a : ℝ, a ≠ 0 ∧ lamP sd L = a • lam := by
  have h1 : toReal L * toReal L⁻¹ = 1 := by rw [← toReal_mul, mul_nonsing_inv L hL.det, toReal_one]
  have h2 : toReal L⁻¹ * toReal L = 1 := by rw [← toReal_mul, nonsing_inv_mul L hL.det, toReal_one]
  have hc := toReal_conj hskew hup hL
  have hc' : toReal L⁻¹ * toReal (coxeter Q) =
      toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) * toReal L⁻¹ := by
    calc toReal L⁻¹ * toReal (coxeter Q) = toReal L⁻¹ * toReal (coxeter Q) * (toReal L * toReal L⁻¹) := by
          rw [h1, Matrix.mul_one]
      _ = toReal L⁻¹ * (toReal L * toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple)) *
          toReal L⁻¹ := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  obtain ⟨κ, hκ⟩ := left_eig_eq_smul_ellP hskew hup sd (μ := lam ᵥ* toReal L⁻¹) (fun y => by
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hc', ← mulVec_mulVec, hlam])
  have hlamκ : lam = κ • lamP sd L := by
    rw [lamP, ← smul_vecMul, ← hκ, vecMul_vecMul, h2, vecMul_one]
  have hκ0 : κ ≠ 0 := fun h => hlam0 (by rw [hlamκ, h, zero_smul])
  exact ⟨κ⁻¹, inv_ne_zero hκ0, by rw [hlamκ, smul_smul, inv_mul_cancel₀ hκ0, one_smul]⟩

include hskew hup in
/-- Left `ρ⁻¹`-eigenvectors of `c_U` are multiples of `ℓ⁻ ∘ L`. -/
lemma lamM_line {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {lam : Fin n → ℝ} (hlam0 : lam ≠ 0)
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lam ⬝ᵥ x)) : ∃ b : ℝ, b ≠ 0 ∧ lamM sd L = b • lam := by
  have h1 : toReal L * toReal L⁻¹ = 1 := by rw [← toReal_mul, mul_nonsing_inv L hL.det, toReal_one]
  have h2 : toReal L⁻¹ * toReal L = 1 := by rw [← toReal_mul, nonsing_inv_mul L hL.det, toReal_one]
  have hc := toReal_conj hskew hup hL
  have hc' : toReal L⁻¹ * toReal (coxeter Q) =
      toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) * toReal L⁻¹ := by
    calc toReal L⁻¹ * toReal (coxeter Q) = toReal L⁻¹ * toReal (coxeter Q) * (toReal L * toReal L⁻¹) := by
          rw [h1, Matrix.mul_one]
      _ = toReal L⁻¹ * (toReal L * toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple)) *
          toReal L⁻¹ := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  obtain ⟨κ, hκ⟩ := left_eig_eq_smul_ellM hskew hup sd (μ := lam ᵥ* toReal L⁻¹) (fun y => by
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hc', ← mulVec_mulVec, hlam])
  have hlamκ : lam = κ • lamM sd L := by
    rw [lamM, ← smul_vecMul, ← hκ, vecMul_vecMul, h2, vecMul_one]
  have hκ0 : κ ≠ 0 := fun h => hlam0 (by rw [hlamκ, h, zero_smul])
  exact ⟨κ⁻¹, inv_ne_zero hκ0, by rw [hlamκ, smul_smul, inv_mul_cancel₀ hκ0, one_smul]⟩

include hskew hup hconn hwild in
/-- **(E1) The explicit bound.** For left eigenvectors `λ₊ ≠ 0`, `λ₋ ≠ 0` of `c_U` for `ρ`, `ρ⁻¹`: every frame has
`jU U λ₊ λ₋ ≠ 0`, and every normalized frame has
`|φ_u(L e_k)| ≤ 1 + u ρ (Σ_j |λ₊ j|) (ρ ℓ⁺(y⁺)) |λ₋ k| / |jU U λ₊ λ₋|` (here `ρ ℓ⁺(y⁺) = |χ_Q(y⁺, y⁻)|`). -/
theorem normalized_bound {B L : Mat n} {σ : Equiv.Perm (Fin n)} {lp lm : Fin n → ℝ} (hlp0 : lp ≠ 0)
    (hlm0 : lm ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lm ⬝ᵥ x))
    (hL : IsFrame (companionAt B σ) Q L) :
    jU (companionAt B σ) lp lm ≠ 0 ∧ (NormalizedBy sd L → ∀ (u : ℝ), 0 < u → ∀ k,
      |ev (phiU sd u) (L *ᵥ simple k)| ≤
        1 + u * (sd.ρ * (∑ j, |lp j|) * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * |lm k| /
          |jU (companionAt B σ) lp lm|)) := by
  obtain ⟨a, ha0, ha⟩ := lamP_line hskew hup sd hL hlp0 hlp
  obtain ⟨b, hb0, hb⟩ := lamM_line hskew hup sd hL hlm0 hlm
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hY : 0 < ellP sd ⬝ᵥ sd.yp := ellP_yp_pos_comb hskew hup hconn hwild sd
  -- `a b jU(λ₊, λ₋) = jU V ℓ⁺ ℓ⁻ = −ρ ℓ⁺(y⁺)`
  have hab : a * b * jU (companionAt B σ) lp lm = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) := by
    rw [← jU_smul, ← ha, ← hb, lamP, lamM, jU_frame hL, jU_ell hskew hup sd]
  have hJ0 : jU (companionAt B σ) lp lm ≠ 0 := by
    intro h; rw [h, mul_zero] at hab
    have : 0 < sd.ρ * (ellP sd ⬝ᵥ sd.yp) := mul_pos hρ0 hY
    linarith
  refine ⟨hJ0, fun hN u hu k => ?_⟩
  have hPk : ∀ j, ev (ellP sd) (L *ᵥ simple j) = a * lp j := fun j => by
    rw [← vecMul_toReal_apply, ← lamP, ha, Pi.smul_apply, smul_eq_mul]
  have hMk : ev (ellM sd) (L *ᵥ simple k) = b * lm k := by
    rw [← vecMul_toReal_apply, ← lamM, hb, Pi.smul_apply, smul_eq_mul]
  set S := ∑ j, |lp j|
  have hsP : sP sd L = |a| * S := by simp only [sP, hPk, abs_mul, Finset.mul_sum, S]
  have hS : 0 < S := by
    obtain ⟨j, hj⟩ : ∃ j, lp j ≠ 0 := by by_contra h; push Not at h; exact hlp0 (funext h)
    exact lt_of_lt_of_le (abs_pos.2 hj) (Finset.single_le_sum (f := fun j => |lp j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  -- `1/|a| < ρ S`
  have hainv : |a|⁻¹ ≤ sd.ρ * S := by
    have h1 : sd.ρ⁻¹ < |a| * S := hsP ▸ hN.1
    have hapos : 0 < |a| := abs_pos.2 ha0
    rw [inv_le_iff_one_le_mul₀ hapos]
    have : 1 < sd.ρ * (|a| * S) := by
      have := mul_lt_mul_of_pos_left h1 hρ0
      rwa [mul_inv_cancel₀ hρ0.ne'] at this
    nlinarith
  have hP : |ev (ellP sd) (L *ᵥ simple k)| ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun j => |ev (ellP sd) (L *ᵥ simple j)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ k)) hN.2
  -- `b = −ρ ℓ⁺(y⁺) / (a jU)`
  have hbval : |b| = sd.ρ * (ellP sd ⬝ᵥ sd.yp) / (|a| * |jU (companionAt B σ) lp lm|) := by
    have hb' : b = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) / (a * jU (companionAt B σ) lp lm) := by
      rw [← hab]; field_simp
    rw [hb', abs_div, abs_neg, abs_of_pos (mul_pos hρ0 hY), abs_mul]
  have hM : |ev (ellM sd) (L *ᵥ simple k)| ≤
      sd.ρ * S * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * |lm k| / |jU (companionAt B σ) lp lm| := by
    rw [hMk, abs_mul, hbval]
    have hJpos : 0 < |jU (companionAt B σ) lp lm| := abs_pos.2 hJ0
    have hapos : 0 < |a| := abs_pos.2 ha0
    have e : sd.ρ * (ellP sd ⬝ᵥ sd.yp) / (|a| * |jU (companionAt B σ) lp lm|) * |lm k| =
        |a|⁻¹ * (sd.ρ * (ellP sd ⬝ᵥ sd.yp) * |lm k| / |jU (companionAt B σ) lp lm|) := by
      field_simp
    rw [e]
    have e2 : sd.ρ * S * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * |lm k| / |jU (companionAt B σ) lp lm| =
        (sd.ρ * S) * (sd.ρ * (ellP sd ⬝ᵥ sd.yp) * |lm k| / |jU (companionAt B σ) lp lm|) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hainv (by positivity)
  have hev : ev (phiU sd u) (L *ᵥ simple k) =
      ev (ellP sd) (L *ᵥ simple k) - u * ev (ellM sd) (L *ᵥ simple k) := by
    rw [ev_phiU, pF, qF, ev_neg_fun, ev_neg_fun]; ring
  rw [hev]
  calc |ev (ellP sd) (L *ᵥ simple k) - u * ev (ellM sd) (L *ᵥ simple k)|
      ≤ |ev (ellP sd) (L *ᵥ simple k)| + |u * ev (ellM sd) (L *ᵥ simple k)| := abs_sub _ _
    _ ≤ 1 + u * (sd.ρ * S * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * |lm k| / |jU (companionAt B σ) lp lm|) := by
      rw [abs_mul, abs_of_pos hu]
      exact add_le_add hP (mul_le_mul_of_nonneg_left hM hu.le)

/-! ### (E2) Sign stability -/

/-- `q(I_m) = −y⁺_m`. -/
lemma qF_injClass (i : Fin n) : ev (qF sd) (injClass Q i) = -sd.yp i := by
  rw [ev_eq_dotProduct, qF, neg_dotProduct, ellM_dot]
  congr 1
  simp only [chiR]
  rw [toReal_mulVec, companion_mulVec_injClass]
  simp [vR, simple, dotProduct, Pi.single_apply]

include hskew hup in
/-- **(E2a)** `x ≥ 0`, `p(x) < 0` ⇒ `Φx ≥ 0` (the inversion set of `Φ` is `{P_m}`, `p(P_m) = ρ⁻¹ y⁻_m > 0`). -/
theorem phi_nonneg_of_p_neg {x : Vec n} (hx : IsRealRoot (cartan Q) x) (hnn : Nonneg x)
    (hp : ev (pF sd) x < 0) : Nonneg (coxeter Q *ᵥ x) := by
  rcases coxeter_nonneg_or_eq_projClass hskew hup hx hnn with h | ⟨i, rfl⟩
  · exact h
  · rw [pF_projClass hskew hup sd i] at hp
    have := sd.ym_pos i
    have : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith [sd.one_lt])
    nlinarith

include hskew hup in
/-- **(E2a)** `x ≤ 0`, `p(x) > 0` ⇒ `Φx ≤ 0`. -/
theorem phi_nonpos_of_p_pos {x : Vec n} (hx : IsRealRoot (cartan Q) x) (hnp : Nonpos x)
    (hp : 0 < ev (pF sd) x) : Nonpos (coxeter Q *ᵥ x) := by
  have h := phi_nonneg_of_p_neg hskew hup sd (hx.neg (isCartanLike_cartan hskew))
    (fun i => by have := hnp i; simp only [Pi.neg_apply]; omega) (by rw [ev_neg]; linarith)
  intro i; have := h i; rw [mulVec_neg, Pi.neg_apply] at this; omega

include hskew hup in
/-- **(E2b)** `x ≥ 0`, `q(x) > 0` ⇒ `Φ⁻¹x ≥ 0` (the inversion set of `Φ⁻¹` is `{I_m}`, `q(I_m) = −y⁺_m < 0`). -/
theorem phiInv_nonneg_of_q_pos {x : Vec n} (hx : IsRealRoot (cartan Q) x) (hnn : Nonneg x)
    (hq : 0 < ev (qF sd) x) : Nonneg (phiPow Q (-1) *ᵥ x) := by
  rcases coxeter_inv_nonneg_or_eq_injClass hskew hup hx hnn with h | ⟨i, rfl⟩
  · exact h
  · rw [qF_injClass sd i] at hq; have := sd.yp_pos i; linarith

include hskew hup in
/-- **(E2b)** `x ≤ 0`, `q(x) < 0` ⇒ `Φ⁻¹x ≤ 0`. -/
theorem phiInv_nonpos_of_q_neg {x : Vec n} (hx : IsRealRoot (cartan Q) x) (hnp : Nonpos x)
    (hq : ev (qF sd) x < 0) : Nonpos (phiPow Q (-1) *ᵥ x) := by
  have h := phiInv_nonneg_of_q_pos hskew hup sd (hx.neg (isCartanLike_cartan hskew))
    (fun i => by have := hnp i; simp only [Pi.neg_apply]; omega) (by rw [ev_neg]; linarith)
  intro i; have := h i; rw [mulVec_neg, Pi.neg_apply] at this; omega

/-! ### Rows along the orbit -/

include hskew hup in
lemma ev_phiPow_of_eig {μ : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h1 : ∀ x : Vec n, ev μ (coxeter Q *ᵥ x) = c * ev μ x) (j : ℤ) (x : Vec n) :
    ev μ (phiPow Q j *ᵥ x) = c ^ j * ev μ x := by
  have h1' : ∀ x : Vec n, ev μ (phiPow Q 1 *ᵥ x) = c * ev μ x := fun x => by
    rw [phiPow, coxPow_one_eq hskew hup]; exact h1 x
  have hm1 : ∀ x : Vec n, ev μ (phiPow Q (-1) *ᵥ x) = c⁻¹ * ev μ x := fun x => by
    have := h1' (phiPow Q (-1) *ᵥ x)
    rw [mulVec_mulVec, phiPow, phiPow, ← coxPow_add, show (1 : ℤ) + -1 = 0 by norm_num] at this
    rw [show coxPow (companion_isUnitri Q) 0 = 1 by simp [coxPow], one_mulVec] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]; rfl
  induction j using Int.induction_on generalizing x with
  | zero => simp [phiPow, coxPow]
  | succ k ih =>
    rw [phiPow, coxPow_add, ← mulVec_mulVec, ← phiPow, ih, ← phiPow, h1', zpow_add_one₀ hc]; ring
  | pred k ih =>
    rw [phiPow, sub_eq_add_neg, coxPow_add, ← mulVec_mulVec, ← phiPow, ih, ← phiPow, hm1, zpow_add₀ hc,
      _root_.zpow_neg_one]; ring

include hskew hup in
lemma ev_pF_coxeter (x : Vec n) : ev (pF sd) (coxeter Q *ᵥ x) = sd.ρ * ev (pF sd) x := by
  rw [pF, ev_neg_fun, ev_neg_fun, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, ellP_coxeter hskew hup]; ring

include hskew hup in
lemma ev_qF_coxeter (x : Vec n) : ev (qF sd) (coxeter Q *ᵥ x) = sd.ρ⁻¹ * ev (qF sd) x := by
  rw [qF, ev_neg_fun, ev_neg_fun, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, ellM_coxeter hskew hup]; ring

include hskew hup in
lemma frameRow_succ {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) (m : ℤ)
    (k : Fin n) : frameRow B σ L (m + 1) k = coxeter Q *ᵥ frameRow B σ L m k := by
  rw [frameRow_eq hL, frameRow_eq hL, add_comm, phiPow, coxPow_add, ← mulVec_mulVec, coxPow_one_eq hskew hup]
  rfl

lemma frameRow_pred {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) (m : ℤ)
    (k : Fin n) : frameRow B σ L (m - 1) k = phiPow Q (-1) *ᵥ frameRow B σ L m k := by
  rw [frameRow_eq hL, frameRow_eq hL, sub_eq_add_neg, add_comm, phiPow, coxPow_add, ← mulVec_mulVec]
  rfl

include hskew hup in
lemma phiPow_natCast (m : ℕ) : phiPow Q m = coxeter Q ^ m := by
  rw [phiPow, coxPow, zpow_natCast, Units.val_pow_eq_pow_val, ← coxPow_one_val, coxPow_one_eq hskew hup]

lemma phiPow_neg_natCast (m : ℕ) : phiPow Q (-(m : ℤ)) = phiPow Q (-1) ^ m := by
  induction m with
  | zero => simp [phiPow, coxPow]
  | succ m ih =>
    rw [show -((m + 1 : ℕ) : ℤ) = -1 + -(m : ℤ) by push_cast; ring, phiPow, coxPow_add, ← phiPow, ← phiPow,
      ih, pow_succ']

/-! ### Good times -/

/-- `v` has the sign of `s`: `v ≥ 0` if `s > 0`, `v ≤ 0` otherwise. -/
def SignedAs (s : ℝ) (v : Vec n) : Prop := if 0 < s then Nonneg v else Nonpos v

/-- **A good forward time** `M₊`: every row at `M₊` has the sign of `ℓ⁺(L e_k)`. -/
def GoodPlus (sd : SpectralData Q) (B : Mat n) (σ : Equiv.Perm (Fin n)) (L : Mat n) (M : ℕ) : Prop :=
  ∀ k, SignedAs (ev (ellP sd) (L *ᵥ simple k)) (frameRow B σ L M k)

/-- **A good backward time** `M₋`: every row at `−M₋` has the sign of `q(L e_k) = −ℓ⁻(L e_k)`. -/
def GoodMinus (sd : SpectralData Q) (B : Mat n) (σ : Equiv.Perm (Fin n)) (L : Mat n) (M : ℕ) : Prop :=
  ∀ k, SignedAs (ev (qF sd) (L *ᵥ simple k)) (frameRow B σ L (-(M : ℤ)) k)

include hskew hup hconn hwild in
lemma signedP_succ {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) {m : ℤ}
    {k : Fin n} (h : SignedAs (ev (ellP sd) (L *ᵥ simple k)) (frameRow B σ L m k)) :
    SignedAs (ev (ellP sd) (L *ᵥ simple k)) (frameRow B σ L (m + 1) k) := by
  have hroot : IsRealRoot (cartan Q) (frameRow B σ L m k) := by
    simpa using frameRow_isRealRoot hskew hup hL m 1 (Or.inl rfl) k
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hρm : 0 < sd.ρ ^ m := zpow_pos (by linarith [sd.one_lt]) m
  have hp : ev (pF sd) (frameRow B σ L m k) = -(sd.ρ ^ m * ev (ellP sd) (L *ᵥ simple k)) := by
    rw [frameRow_eq hL, ev_phiPow_of_eig hskew hup hρ0 (ev_pF_coxeter hskew hup sd), pF, ev_neg_fun]; ring
  have hne : ev (ellP sd) (L *ᵥ simple k) ≠ 0 := by
    have := lamP_ne_zero hskew hup hconn hwild sd hL k; rwa [lamP, vecMul_toReal_apply] at this
  unfold SignedAs at h ⊢
  rw [frameRow_succ hskew hup hL]
  split_ifs at h ⊢ with hs
  · exact phi_nonneg_of_p_neg hskew hup sd hroot h (by rw [hp]; nlinarith)
  · have hs' : ev (ellP sd) (L *ᵥ simple k) < 0 := lt_of_le_of_ne (not_lt.1 hs) hne
    exact phi_nonpos_of_p_pos hskew hup sd hroot h (by rw [hp]; nlinarith)

include hskew hup hconn hwild in
lemma signedM_pred {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) {m : ℤ}
    {k : Fin n} (h : SignedAs (ev (qF sd) (L *ᵥ simple k)) (frameRow B σ L m k)) :
    SignedAs (ev (qF sd) (L *ᵥ simple k)) (frameRow B σ L (m - 1) k) := by
  have hroot : IsRealRoot (cartan Q) (frameRow B σ L m k) := by
    simpa using frameRow_isRealRoot hskew hup hL m 1 (Or.inl rfl) k
  have hρ0 : sd.ρ⁻¹ ≠ 0 := inv_ne_zero (by linarith [sd.one_lt])
  have hρm : 0 < sd.ρ⁻¹ ^ m := zpow_pos (inv_pos.2 (by linarith [sd.one_lt])) m
  have hq : ev (qF sd) (frameRow B σ L m k) = sd.ρ⁻¹ ^ m * ev (qF sd) (L *ᵥ simple k) := by
    rw [frameRow_eq hL, ev_phiPow_of_eig hskew hup hρ0 (ev_qF_coxeter hskew hup sd)]
  have hne : ev (qF sd) (L *ᵥ simple k) ≠ 0 := by
    have := lamM_ne_zero hskew hup hconn hwild sd hL k
    rw [lamM, vecMul_toReal_apply] at this
    rw [qF, ev_neg_fun]; exact neg_ne_zero.2 this
  unfold SignedAs at h ⊢
  rw [frameRow_pred hL]
  split_ifs at h ⊢ with hs
  · exact phiInv_nonneg_of_q_pos hskew hup sd hroot h (by rw [hq]; positivity)
  · have hs' : ev (qF sd) (L *ᵥ simple k) < 0 := lt_of_le_of_ne (not_lt.1 hs) hne
    exact phiInv_nonpos_of_q_neg hskew hup sd hroot h (by rw [hq]; nlinarith)

include hskew hup hconn hwild in
/-- **Beyond a good forward time the signs are constant.** -/
theorem goodPlus_stable {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) {M : ℕ}
    (hM : GoodPlus sd B σ L M) :
    ∀ m : ℤ, (M : ℤ) ≤ m → ∀ k, SignedAs (ev (ellP sd) (L *ᵥ simple k)) (frameRow B σ L m k) := by
  intro m hm k
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = M + j := ⟨(m - M).toNat, by omega⟩
  clear hm
  induction j with
  | zero => simpa using hM k
  | succ j ih =>
    have := signedP_succ hskew hup hconn hwild sd hL ih
    rwa [show (M : ℤ) + (j : ℤ) + 1 = M + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

include hskew hup hconn hwild in
/-- **Beyond a good backward time the signs are constant.** -/
theorem goodMinus_stable {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) {M : ℕ}
    (hM : GoodMinus sd B σ L M) :
    ∀ m : ℤ, m ≤ -(M : ℤ) → ∀ k, SignedAs (ev (qF sd) (L *ᵥ simple k)) (frameRow B σ L m k) := by
  intro m hm k
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(M : ℤ) - j := ⟨(-(M : ℤ) - m).toNat, by omega⟩
  clear hm
  induction j with
  | zero => simpa using hM k
  | succ j ih =>
    have := signedM_pred hskew hup hconn hwild sd hL ih
    rwa [show -(M : ℤ) - (j : ℤ) - 1 = -(M : ℤ) - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

include hskew hup hconn hwild in
/-- **Good forward times exist** (Perron limit: `ρ^{-m} Φ^m x → (ℓ⁺(x)/ℓ⁺(y⁺)) y⁺`, `y⁺ > 0`, `ℓ⁺(y⁺) > 0`). -/
theorem exists_goodPlus {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    ∃ M, GoodPlus sd B σ L M := by
  have hY := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hne : ∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0 := fun k => by
    have := lamP_ne_zero hskew hup hconn hwild sd hL k; rwa [lamP, vecMul_toReal_apply] at this
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k i, 0 < ev (ellP sd) (L *ᵥ simple k) *
      ((sd.ρ ^ m)⁻¹ • ((toReal (coxeter Q)) ^ m *ᵥ vR (L *ᵥ simple k))) i := by
    rw [eventually_all]; intro k; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp
      (perron_limit_plus hskew hup hconn hwild sd (vR (L *ᵥ simple k)))
    have hpos : 0 < ev (ellP sd) (L *ᵥ simple k) *
        ((ellP sd ⬝ᵥ vR (L *ᵥ simple k) / ellP sd ⬝ᵥ sd.yp) • sd.yp) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← ev_eq_dotProduct]
      have := sd.yp_pos i
      have h2 : 0 < ev (ellP sd) (L *ᵥ simple k) * ev (ellP sd) (L *ᵥ simple k) := mul_self_pos.2 (hne k)
      have e : ev (ellP sd) (L *ᵥ simple k) * (ev (ellP sd) (L *ᵥ simple k) / ellP sd ⬝ᵥ sd.yp * sd.yp i) =
          (ev (ellP sd) (L *ᵥ simple k) * ev (ellP sd) (L *ᵥ simple k)) / ellP sd ⬝ᵥ sd.yp * sd.yp i := by ring
      rw [e]; positivity
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually (lt_mem_nhds hpos)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨M, fun k => ?_⟩
  have hcoord : ∀ i, 0 < ev (ellP sd) (L *ᵥ simple k) * ((frameRow B σ L M k) i : ℝ) := by
    intro i
    have h := hM M le_rfl k i
    have e : ((sd.ρ ^ M)⁻¹ • ((toReal (coxeter Q)) ^ M *ᵥ vR (L *ᵥ simple k))) i =
        (sd.ρ ^ M)⁻¹ * ((frameRow B σ L M k) i : ℝ) := by
      rw [frameRow_eq hL, phiPow_natCast hskew hup, ← toReal_pow', toReal_mulVec]; simp [vR]
    rw [e] at h
    have hρk : 0 < (sd.ρ ^ M)⁻¹ := by have := sd.one_lt; positivity
    nlinarith
  unfold SignedAs
  split_ifs with hs
  · intro i; have := hcoord i
    have : (0 : ℝ) < (frameRow B σ L M k) i := pos_of_mul_pos_right this hs.le
    exact_mod_cast this.le
  · intro i; have := hcoord i
    have hs' : ev (ellP sd) (L *ᵥ simple k) < 0 := lt_of_le_of_ne (not_lt.1 hs) (hne k)
    have : ((frameRow B σ L M k) i : ℝ) < 0 := by nlinarith
    exact_mod_cast this.le

include hskew hup hconn hwild in
/-- **Good backward times exist** (Perron limit for `Φ⁻¹`: the direction is `y⁻`, and `ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺) < 0`, so
the rows at `−m` eventually have the sign of `q(L e_k) = −ℓ⁻(L e_k)`). -/
theorem exists_goodMinus {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    ∃ M, GoodMinus sd B σ L M := by
  have hY := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have hD : ellM sd ⬝ᵥ sd.ym = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) := ellM_ym hskew hup sd
  have hne : ∀ k, ev (ellM sd) (L *ᵥ simple k) ≠ 0 := fun k => by
    have := lamM_ne_zero hskew hup hconn hwild sd hL k; rwa [lamM, vecMul_toReal_apply] at this
  have hqk : ∀ k, ev (qF sd) (L *ᵥ simple k) = -ev (ellM sd) (L *ᵥ simple k) := fun k => by
    rw [qF, ev_neg_fun]
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k i, 0 < ev (qF sd) (L *ᵥ simple k) *
      ((sd.ρ ^ m)⁻¹ • ((coxInvR Q) ^ m *ᵥ vR (L *ᵥ simple k))) i := by
    rw [eventually_all]; intro k; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp
      (perron_limit_minus hskew hup hconn hwild sd (vR (L *ᵥ simple k)))
    have hpos : 0 < ev (qF sd) (L *ᵥ simple k) *
        ((ellM sd ⬝ᵥ vR (L *ᵥ simple k) / ellM sd ⬝ᵥ sd.ym) • sd.ym) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← ev_eq_dotProduct, hqk, hD]
      have := sd.ym_pos i
      have h2 : 0 < ev (ellM sd) (L *ᵥ simple k) * ev (ellM sd) (L *ᵥ simple k) := mul_self_pos.2 (hne k)
      have hρY : sd.ρ * (ellP sd ⬝ᵥ sd.yp) ≠ 0 := (mul_pos hρ0 hY).ne'
      have e : -ev (ellM sd) (L *ᵥ simple k) *
          (ev (ellM sd) (L *ᵥ simple k) / -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * sd.ym i) =
          (ev (ellM sd) (L *ᵥ simple k) * ev (ellM sd) (L *ᵥ simple k)) / (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) *
            sd.ym i := by
        field_simp
      rw [e]; have := mul_pos hρ0 hY; positivity
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually (lt_mem_nhds hpos)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨M, fun k => ?_⟩
  have hcoord : ∀ i, 0 < ev (qF sd) (L *ᵥ simple k) * ((frameRow B σ L (-(M : ℤ)) k) i : ℝ) := by
    intro i
    have h := hM M le_rfl k i
    have e : ((sd.ρ ^ M)⁻¹ • ((coxInvR Q) ^ M *ᵥ vR (L *ᵥ simple k))) i =
        (sd.ρ ^ M)⁻¹ * ((frameRow B σ L (-(M : ℤ)) k) i : ℝ) := by
      rw [frameRow_eq hL, phiPow_neg_natCast, coxInvR, ← toReal_pow', toReal_mulVec]; simp [vR, phiPow]
    rw [e] at h
    have hρk : 0 < (sd.ρ ^ M)⁻¹ := by have := sd.one_lt; positivity
    nlinarith
  have hqne : ev (qF sd) (L *ᵥ simple k) ≠ 0 := by rw [hqk]; exact neg_ne_zero.2 (hne k)
  unfold SignedAs
  split_ifs with hs
  · intro i; have := hcoord i
    have : (0 : ℝ) < (frameRow B σ L (-(M : ℤ)) k) i := pos_of_mul_pos_right this hs.le
    exact_mod_cast this.le
  · intro i; have := hcoord i
    have hs' : ev (qF sd) (L *ᵥ simple k) < 0 := lt_of_le_of_ne (not_lt.1 hs) hqne
    have : ((frameRow B σ L (-(M : ℤ)) k) i : ℝ) < 0 := by nlinarith
    exact_mod_cast this.le

/-! ### The effective window -/

lemma nonneg_neg_iff {v : Vec n} (hv0 : v ≠ 0) (hsc : Nonneg v ∨ Nonpos v) : Nonneg (-v) ↔ ¬ Nonneg v := by
  constructor
  · intro h hn; apply hv0; funext i; have h1 := h i; have h2 := hn i; simp only [Pi.neg_apply] at h1
    simp only [Pi.zero_apply]; omega
  · intro h i; rcases hsc with hn | hp
    · exact absurd hn h
    · have := hp i; simp only [Pi.neg_apply]; omega

lemma nonneg_iff_of_signed {s : ℝ} (hs : s ≠ 0) {v w : Vec n} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : SignedAs s v) (hw : SignedAs s w) : Nonneg v ↔ Nonneg w := by
  unfold SignedAs at hv hw
  split_ifs at hv hw with h
  · exact iff_of_true hv hw
  · refine iff_of_false (fun hn => hv0 ?_) (fun hn => hw0 ?_)
    · funext i; have := hv i; have := hn i; simp only [Pi.zero_apply]; omega
    · funext i; have := hw i; have := hn i; simp only [Pi.zero_apply]; omega

include hskew hup in
/-- The test of Theorem A depends only on which rows are nonnegative. -/
lemma rowsOK_iff_of_signs {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {m m' g : ℤ} (h : ∀ k, Nonneg (frameRow B σ L m k) ↔ Nonneg (frameRow B σ L m' k)) :
    RowsOK B σ Q L m g ↔ RowsOK B σ Q L m' g := by
  have hroot : ∀ m'' k, IsRealRoot (cartan Q) (frameRow B σ L m'' k) := fun m'' k => by
    simpa using frameRow_isRealRoot hskew hup hL m'' 1 (Or.inl rfl) k
  have hpat : (g = 1 ∨ g = -1) → (fun k => if Nonneg (g • frameRow B σ L m k) then (1 : ℤ) else -1) =
      fun k => if Nonneg (g • frameRow B σ L m' k) then 1 else -1 := by
    rintro (rfl | rfl) <;> funext k
    · simp only [one_smul, h k]
    · simp only [neg_one_smul]
      have e : Nonneg (-frameRow B σ L m k) ↔ Nonneg (-frameRow B σ L m' k) := by
        rw [nonneg_neg_iff (realRoot_ne_zero hskew (hroot m k)) (ST.realRoot_nonneg_or_nonpos hskew (hroot m k)),
          nonneg_neg_iff (realRoot_ne_zero hskew (hroot m' k)) (ST.realRoot_nonneg_or_nonpos hskew (hroot m' k)),
          h k]
      exact if_congr e rfl rfl
  have hfull : ∀ m'', (g = 1 ∨ g = -1) → (∀ k, IsRealRoot (cartan Q) (g • frameRow B σ L m'' k)) ∧
      (∀ k, g • frameRow B σ L m'' k ≠ 0) ∧
      (∀ k, Nonneg (g • frameRow B σ L m'' k) ∨ Nonpos (g • frameRow B σ L m'' k)) := fun m'' hg =>
    ⟨frameRow_isRealRoot hskew hup hL m'' g hg,
      fun k => realRoot_ne_zero hskew (frameRow_isRealRoot hskew hup hL m'' g hg k),
      fun k => ST.realRoot_nonneg_or_nonpos hskew (frameRow_isRealRoot hskew hup hL m'' g hg k)⟩
  constructor
  · rintro ⟨hg, -, -, -, hst⟩
    obtain ⟨h1, h2, h3⟩ := hfull m' hg
    exact ⟨hg, h1, h2, h3, by rw [← hpat hg]; exact hst⟩
  · rintro ⟨hg, -, -, -, hst⟩
    obtain ⟨h1, h2, h3⟩ := hfull m hg
    exact ⟨hg, h1, h2, h3, by rw [hpat hg]; exact hst⟩

include hskew hup hconn hwild in
/-- **(E2) The effective window.** For ANY good pair `(M₊, M₋)` (e.g. the least one, found by iterating until the
sign pattern matches), the orbit certifies iff the rows pass Theorem A's test at some `m ∈ [−M₋, M₊]`. -/
theorem orbitCertifies_iff_good {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {Mp Mm : ℕ} (hp : GoodPlus sd B σ L Mp) (hm : GoodMinus sd B σ L Mm) :
    OrbitCertifies B σ Q L ↔ ∃ m : ℤ, -(Mm : ℤ) ≤ m ∧ m ≤ Mp ∧ ∃ g : ℤ, RowsOK B σ Q L m g := by
  have hroot : ∀ m'' k, IsRealRoot (cartan Q) (frameRow B σ L m'' k) := fun m'' k => by
    simpa using frameRow_isRealRoot hskew hup hL m'' 1 (Or.inl rfl) k
  have hne0 : ∀ m'' k, frameRow B σ L m'' k ≠ 0 := fun m'' k => realRoot_ne_zero hskew (hroot m'' k)
  have hPne : ∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0 := fun k => by
    have := lamP_ne_zero hskew hup hconn hwild sd hL k; rwa [lamP, vecMul_toReal_apply] at this
  have hQne : ∀ k, ev (qF sd) (L *ᵥ simple k) ≠ 0 := fun k => by
    have := lamM_ne_zero hskew hup hconn hwild sd hL k
    rw [lamM, vecMul_toReal_apply] at this
    rw [qF, ev_neg_fun]; exact neg_ne_zero.2 this
  refine ⟨fun ⟨m, g, h⟩ => ?_, fun ⟨m, _, _, g, h⟩ => ⟨m, g, h⟩⟩
  rcases lt_or_ge (Mp : ℤ) m with hgt | hle
  · refine ⟨Mp, by omega, le_rfl, g, (rowsOK_iff_of_signs hskew hup hL fun k => ?_).1 h⟩
    exact nonneg_iff_of_signed (hPne k) (hne0 m k) (hne0 Mp k)
      (goodPlus_stable hskew hup hconn hwild sd hL hp m hgt.le k)
      (goodPlus_stable hskew hup hconn hwild sd hL hp Mp le_rfl k)
  rcases lt_or_ge m (-(Mm : ℤ)) with hlt | hge
  · refine ⟨-(Mm : ℤ), le_rfl, by omega, g, (rowsOK_iff_of_signs hskew hup hL fun k => ?_).1 h⟩
    exact nonneg_iff_of_signed (hQne k) (hne0 m k) (hne0 _ k)
      (goodMinus_stable hskew hup hconn hwild sd hL hm m hlt.le k)
      (goodMinus_stable hskew hup hconn hwild sd hL hm _ le_rfl k)
  · exact ⟨m, hge, hle, g, h⟩

/-! ### The paper's statements (`writeup/frames-decidability.tex`) -/

include hskew hup hconn hwild in
/-- **`lem:psigns`(a)**: `χ_V(y⁺, y⁻) = −ρ ℓ⁺(y⁺) < 0`. -/
theorem chiV_yp_ym : chiR (companion Q) sd.yp sd.ym = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) ∧
    chiR (companion Q) sd.yp sd.ym < 0 := by
  have h : chiR (companion Q) sd.yp sd.ym = -(sd.ρ * (ellP sd ⬝ᵥ sd.yp)) := by
    rw [← ellM_dot, ellM_ym hskew hup sd]
  refine ⟨h, ?_⟩
  rw [h]
  have := mul_pos (show 0 < sd.ρ by linarith [sd.one_lt]) (ellP_yp_pos_comb hskew hup hconn hwild sd)
  linarith

/-- `κ_Q = χ_V(y⁺, y⁻) / (λ₊ U⁻¹ λ₋ᵀ)`. -/
noncomputable def kappaQ (sd : SpectralData Q) (U : Mat n) (lp lm : Fin n → ℝ) : ℝ :=
  chiR (companion Q) sd.yp sd.ym / jU U lp lm

include hskew hup in
lemma ev_ellM_coxeter (x : Vec n) : ev (ellM sd) (coxeter Q *ᵥ x) = sd.ρ⁻¹ * ev (ellM sd) x := by
  rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, ellM_coxeter hskew hup]

include hskew hup in
lemma ev_ellP_coxeter' (x : Vec n) : ev (ellP sd) (coxeter Q *ᵥ x) = sd.ρ * ev (ellP sd) x := by
  rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, ellP_coxeter hskew hup]

include hskew hup hconn hwild in
/-- **`lem:ab` (the two Perron coefficients).** For a frame `L` and nonzero left eigenvectors `λ₊`, `λ₋` of `c_U` for
`ρ`, `ρ⁻¹`: `ℓ⁺ ∘ L = a λ₊`, `ℓ⁻ ∘ L = b λ₋` with `a, b ≠ 0`; `a b (λ₊ U⁻¹ λ₋ᵀ) = χ_V(y⁺, y⁻) ≠ 0`; hence
`λ₊ U⁻¹ λ₋ᵀ ≠ 0` and `a b = κ_Q` for every frame; and `Φ^j L` has coefficients `ρ^j a`, `ρ^{-j} b`. -/
theorem lemma_ab {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {lp lm : Fin n → ℝ} (hlp0 : lp ≠ 0) (hlm0 : lm ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lm ⬝ᵥ x)) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ lamP sd L = a • lp ∧ lamM sd L = b • lm ∧
      a * b * jU (companionAt B σ) lp lm = chiR (companion Q) sd.yp sd.ym ∧
      chiR (companion Q) sd.yp sd.ym ≠ 0 ∧ jU (companionAt B σ) lp lm ≠ 0 ∧
      a * b = kappaQ sd (companionAt B σ) lp lm ∧
      ∀ j : ℤ, lamP sd (phiPow Q j * L) = (sd.ρ ^ j * a) • lp ∧
        lamM sd (phiPow Q j * L) = (sd.ρ ^ (-j) * b) • lm := by
  obtain ⟨a, ha0, ha⟩ := lamP_line hskew hup sd hL hlp0 hlp
  obtain ⟨b, hb0, hb⟩ := lamM_line hskew hup sd hL hlm0 hlm
  obtain ⟨hχ, hχneg⟩ := chiV_yp_ym hskew hup hconn hwild sd
  have hab : a * b * jU (companionAt B σ) lp lm = chiR (companion Q) sd.yp sd.ym := by
    rw [← jU_smul, ← ha, ← hb, lamP, lamM, jU_frame hL, jU_ell hskew hup sd, hχ]
  have hχ0 : chiR (companion Q) sd.yp sd.ym ≠ 0 := hχneg.ne
  have hJ0 : jU (companionAt B σ) lp lm ≠ 0 := by
    intro h; rw [h, mul_zero] at hab; exact hχ0 hab.symm
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  refine ⟨a, b, ha0, hb0, ha, hb, hab, hχ0, hJ0, by rw [kappaQ, ← hab]; field_simp, fun j => ⟨?_, ?_⟩⟩
  · funext k
    rw [lamP, vecMul_toReal_apply, ← mulVec_mulVec,
      ev_phiPow_of_eig hskew hup hρ0 (ev_ellP_coxeter' hskew hup sd), ← vecMul_toReal_apply, ← lamP, ha]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · funext k
    rw [lamM, vecMul_toReal_apply, ← mulVec_mulVec,
      ev_phiPow_of_eig hskew hup (inv_ne_zero hρ0) (ev_ellM_coxeter hskew hup sd), ← vecMul_toReal_apply,
      ← lamM, hb, _root_.inv_zpow', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

include hskew hup hconn hwild in
/-- **`thm:finite` (finitely many normalized frames).** For `u > 0`, every normalized frame `L` satisfies
`|φ_u(L e_k)| ≤ H_k = 1 + u ρ |κ_Q| ‖λ₊‖₁ |λ₋(e_k)|`; so the normalized frames lie in the explicit set of matrices
whose `k`-th column is a real root with `|φ_u| ≤ H_k` (in particular `≤ max_k H_k`), which is finite for generic
`u` (`cor_height`). No reference frame is used. -/
theorem thm_finite {B : Mat n} {σ : Equiv.Perm (Fin n)} {lp lm : Fin n → ℝ} (hlp0 : lp ≠ 0) (hlm0 : lm ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lm ⬝ᵥ x)) {u : ℝ} (hu : 0 < u) :
    (∀ L, IsFrame (companionAt B σ) Q L → NormalizedBy sd L → ∀ k,
      |ev (phiU sd u) (L *ᵥ simple k)| ≤
        1 + u * sd.ρ * |kappaQ sd (companionAt B σ) lp lm| * (∑ j, |lp j|) * |lm k|) ∧
    {L : Mat n | IsFrame (companionAt B σ) Q L ∧ NormalizedBy sd L} ⊆
      colMat '' Set.pi Set.univ (fun k => {x : Vec n | IsRealRoot (cartan Q) x ∧ |ev (phiU sd u) x| ≤
        1 + u * sd.ρ * |kappaQ sd (companionAt B σ) lp lm| * (∑ j, |lp j|) * |lm k|}) ∧
    ((∀ x, tu sd x ≠ u) → (colMat '' Set.pi Set.univ (fun k => {x : Vec n | IsRealRoot (cartan Q) x ∧
      |ev (phiU sd u) x| ≤ 1 + u * sd.ρ * |kappaQ sd (companionAt B σ) lp lm| * (∑ j, |lp j|) * |lm k|})).Finite) := by
  have hbound : ∀ L, IsFrame (companionAt B σ) Q L → NormalizedBy sd L → ∀ k,
      |ev (phiU sd u) (L *ᵥ simple k)| ≤
        1 + u * sd.ρ * |kappaQ sd (companionAt B σ) lp lm| * (∑ j, |lp j|) * |lm k| := by
    intro L hL hN k
    obtain ⟨hJ0, hb⟩ := normalized_bound hskew hup hconn hwild sd hlp0 hlm0 hlp hlm hL
    have hκ : |kappaQ sd (companionAt B σ) lp lm| =
        sd.ρ * (ellP sd ⬝ᵥ sd.yp) / |jU (companionAt B σ) lp lm| := by
      have hY := ellP_yp_pos_comb hskew hup hconn hwild sd
      have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
      rw [kappaQ, abs_div, (chiV_yp_ym hskew hup hconn hwild sd).1, abs_neg, abs_of_pos (mul_pos hρ0 hY)]
    refine (hb hN u hu k).trans (le_of_eq ?_)
    rw [hκ]; ring
  refine ⟨hbound, ?_, fun hugen => (Set.Finite.pi fun _ =>
    roots_bounded_finite hskew hup hconn hwild sd hu hugen _).image _⟩
  rintro L ⟨hL, hN⟩
  exact ⟨fun k => L *ᵥ simple k, fun k _ => ⟨hL.2 k, hbound L hL hN k⟩, colMat_cols L⟩

include hskew hup hconn hwild in
/-- **`cor:height` (roots of bounded height).** For generic `u > 0` there are a basis `w ∈ W` (`axis_chamber`) and
`h = min_a φ_u(w e_a) > 0` such that every real root is `± w z` with `z ∈ ℕⁿ ∖ {0}`,
`|φ_u(x)| = Σ_a φ_u(w e_a) z_a ≥ h Σ_a z_a`, and in particular `|φ_u(x)| ≥ h`. -/
theorem cor_height {u : ℝ} (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u) :
    ∃ (w : Mat n) (h : ℝ), IsW (cartan Q) w ∧ 0 < h ∧ (∀ a, h ≤ ev (phiU sd u) (w *ᵥ simple a)) ∧
      ∀ x : Vec n, IsRealRoot (cartan Q) x → ∃ z : Vec n, Nonneg z ∧ z ≠ 0 ∧
        (x = w *ᵥ z ∨ x = -(w *ᵥ z)) ∧
        |ev (phiU sd u) x| = ∑ a, ev (phiU sd u) (w *ᵥ simple a) * (z a : ℝ) ∧
        h * ∑ a, (z a : ℝ) ≤ |ev (phiU sd u) x| ∧ h ≤ |ev (phiU sd u) x| := by
  obtain ⟨_, w, _, _, hwf, hφpos, hP, hGen⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  have hn : 0 < n := pos_of_spectralData sd
  set φ : Fin n → ℝ := fun a => ev (phiU sd u) (w *ᵥ simple a) with hφdef
  obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ φ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hδ : 0 < φ a0 := hφpos a0
  have hφδ : ∀ a, φ a0 ≤ φ a := fun a => ha0 a (Finset.mem_univ _)
  have hevw : ∀ z : Vec n, ev (phiU sd u) (w *ᵥ z) = ∑ a, φ a * (z a : ℝ) := by
    intro z
    have e : φ = phiU sd u ᵥ* toReal w := funext fun a => (vecMul_toReal_apply _ w a).symm
    rw [ev_eq_dotProduct, ← toReal_mulVec, dotProduct_mulVec, ← e]
    simp [dotProduct, vR]
  refine ⟨w, φ a0, hwf.1, hδ, hφδ, fun x hx => ?_⟩
  -- `x = ± w z` with `z ≥ 0` a real root
  obtain ⟨z, hz, hz0, hxz, habs⟩ : ∃ z : Vec n, Nonneg z ∧ z ≠ 0 ∧ (x = w *ᵥ z ∨ x = -(w *ᵥ z)) ∧
      |ev (phiU sd u) x| = ev (phiU sd u) (w *ᵥ z) := by
    rcases lt_or_gt_of_ne (hGen x hx) with hneg | hpos
    · have hmem : -x ∈ PosSys Q (phiU sd u) :=
        ⟨hx.neg (isCartanLike_cartan hskew), by rw [ev_neg]; linarith⟩
      rw [hP] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      refine ⟨y, hy.2, realRoot_ne_zero hskew hy.1, Or.inr (by rw [← hyx, neg_neg]), ?_⟩
      rw [abs_of_neg hneg, ← hyx, ev_neg]
    · have hmem : x ∈ PosSys Q (phiU sd u) := ⟨hx, hpos⟩
      rw [hP] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      exact ⟨y, hy.2, realRoot_ne_zero hskew hy.1, Or.inl hyx, by rw [abs_of_pos hpos, hyx]⟩
  have hsum : φ a0 * ∑ a, (z a : ℝ) ≤ ∑ a, φ a * (z a : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hφδ a) (by exact_mod_cast hz a)
  have hge1 : (1 : ℝ) ≤ ∑ a, (z a : ℝ) := by
    obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by by_contra h; push Not at h; exact hz0 (funext h)
    have h1 : (1 : ℝ) ≤ z a := by have := hz a; exact_mod_cast (show 1 ≤ z a by omega)
    exact h1.trans (Finset.single_le_sum (f := fun a => (z a : ℝ))
      (fun a _ => by show (0 : ℝ) ≤ (z a : ℝ); exact_mod_cast hz a) (Finset.mem_univ a))
  refine ⟨z, hz, hz0, hxz, by rw [habs, hevw], by rw [habs, hevw]; exact hsum, ?_⟩
  rw [habs, hevw]
  calc φ a0 = φ a0 * 1 := (mul_one _).symm
    _ ≤ φ a0 * ∑ a, (z a : ℝ) := mul_le_mul_of_nonneg_left hge1 hδ.le
    _ ≤ _ := hsum

include hskew hup in
/-- **`lem:inv` (inversion sets).** For `β ∈ Δ⁺`: `Φ⁻¹β ≤ 0` iff `β = I_m`, and `Φβ ≤ 0` iff `β = P_m`; moreover
`I_m, P_m ∈ Δ⁺`, with `q(I_m) = −y⁺_m` and `p(P_m) = ρ⁻¹ y⁻_m`. -/
theorem lemma_inv {β : Vec n} (hβ : IsRealRoot (cartan Q) β) (h0 : Nonneg β) :
    (Nonpos (phiPow Q (-1) *ᵥ β) ↔ ∃ m, β = injClass Q m) ∧
      (Nonpos (coxeter Q *ᵥ β) ↔ ∃ m, β = projClass Q m) ∧
      (∀ m, IsRealRoot (cartan Q) (injClass Q m) ∧ Nonneg (injClass Q m) ∧
        IsRealRoot (cartan Q) (projClass Q m) ∧ Nonneg (projClass Q m)) ∧
      (∀ m, ev (qF sd) (injClass Q m) = -sd.yp m ∧ ev (pF sd) (projClass Q m) = sd.ρ⁻¹ * sd.ym m) :=
  ⟨coxeter_inv_nonpos_iff hskew hup hβ h0, coxeter_nonpos_iff hskew hup hβ h0,
    fun m => ⟨injClass_isRealRoot hskew hup m, injClass_nonneg hup m, projClass_isRealRoot hskew hup m,
      projClass_nonneg hup m⟩,
    fun m => ⟨qF_injClass sd m, pF_projClass hskew hup sd m⟩⟩

include hskew hup in
/-- **`lem:stable` (sign stability)**, for both signs `ε = ±1` of a real root `x`: (a) `ε p(x) < 0` ⇒ `Φx` has sign
`ε` and `ε p(Φx) < 0`; (b) `ε q(x) > 0` ⇒ `Φ⁻¹x` has sign `ε` and `ε q(Φ⁻¹x) > 0`. -/
theorem lemma_stable {x : Vec n} (hx : IsRealRoot (cartan Q) x) :
    (Nonneg x → ev (pF sd) x < 0 → Nonneg (coxeter Q *ᵥ x) ∧ ev (pF sd) (coxeter Q *ᵥ x) < 0) ∧
    (Nonpos x → 0 < ev (pF sd) x → Nonpos (coxeter Q *ᵥ x) ∧ 0 < ev (pF sd) (coxeter Q *ᵥ x)) ∧
    (Nonneg x → 0 < ev (qF sd) x → Nonneg (phiPow Q (-1) *ᵥ x) ∧ 0 < ev (qF sd) (phiPow Q (-1) *ᵥ x)) ∧
    (Nonpos x → ev (qF sd) x < 0 → Nonpos (phiPow Q (-1) *ᵥ x) ∧ ev (qF sd) (phiPow Q (-1) *ᵥ x) < 0) := by
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  have hq1 : ev (qF sd) (phiPow Q (-1) *ᵥ x) = sd.ρ * ev (qF sd) x := by
    rw [ev_phiPow_of_eig hskew hup (inv_ne_zero hρ.ne') (ev_qF_coxeter hskew hup sd), _root_.zpow_neg_one, inv_inv]
  refine ⟨fun h1 h2 => ⟨phi_nonneg_of_p_neg hskew hup sd hx h1 h2, ?_⟩,
    fun h1 h2 => ⟨phi_nonpos_of_p_pos hskew hup sd hx h1 h2, ?_⟩,
    fun h1 h2 => ⟨phiInv_nonneg_of_q_pos hskew hup sd hx h1 h2, ?_⟩,
    fun h1 h2 => ⟨phiInv_nonpos_of_q_neg hskew hup sd hx h1 h2, ?_⟩⟩
  · rw [ev_pF_coxeter hskew hup sd]; nlinarith
  · rw [ev_pF_coxeter hskew hup sd]; positivity
  · rw [hq1]; positivity
  · rw [hq1]; nlinarith

include hskew hup hconn hwild in
/-- **`prop:window` (the window).** For a frame `L`: (a) good times `M₊`, `M₋ ≥ 0` exist; (b) for any good times the
row signs are `sgn ℓ⁺(L e_k)` for all `m ≥ M₊` and `sgn q(L e_k)` for all `m ≤ −M₋`; (c) hence the orbit certifies
iff `L` passes at some `(m, g)` with `−M₋ ≤ m ≤ M₊`, for any good pair. -/
theorem prop_window {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    ((∃ M, GoodPlus sd B σ L M) ∧ ∃ M, GoodMinus sd B σ L M) ∧
    (∀ M, GoodPlus sd B σ L M → ∀ m : ℤ, (M : ℤ) ≤ m → ∀ k,
      SignedAs (ev (ellP sd) (L *ᵥ simple k)) (frameRow B σ L m k)) ∧
    (∀ M, GoodMinus sd B σ L M → ∀ m : ℤ, m ≤ -(M : ℤ) → ∀ k,
      SignedAs (ev (qF sd) (L *ᵥ simple k)) (frameRow B σ L m k)) ∧
    ∀ Mp Mm, GoodPlus sd B σ L Mp → GoodMinus sd B σ L Mm →
      (OrbitCertifies B σ Q L ↔ ∃ m : ℤ, -(Mm : ℤ) ≤ m ∧ m ≤ Mp ∧ ∃ g : ℤ, RowsOK B σ Q L m g) :=
  ⟨⟨exists_goodPlus hskew hup hconn hwild sd hL, exists_goodMinus hskew hup hconn hwild sd hL⟩,
    fun _ hM => goodPlus_stable hskew hup hconn hwild sd hL hM,
    fun _ hM => goodMinus_stable hskew hup hconn hwild sd hL hM,
    fun _ _ hp hm => orbitCertifies_iff_good hskew hup hconn hwild sd hL hp hm⟩

end Effective

end QuiverMutation.Frames
