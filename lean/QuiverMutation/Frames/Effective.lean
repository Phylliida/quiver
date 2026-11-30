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
* `normalized_frames_explicit`: the normalized frames lie in the explicit set of matrices whose columns are real
  roots with `|φ_u| ≤ H` (`H` uniform in `k`), which is finite for generic `u`.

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

include hskew hup hconn hwild in
/-- **(E1) The normalized frames lie in an explicit finite set**: matrices whose columns are real roots with
`|φ_u| ≤ H`, `H = 1 + u ρ (Σ_j |λ₊ j|) (ρ ℓ⁺(y⁺)) (Σ_j |λ₋ j|) / |jU U λ₊ λ₋|`; this set is finite for generic
`u`. -/
theorem normalized_frames_explicit {B : Mat n} {σ : Equiv.Perm (Fin n)} {lp lm : Fin n → ℝ} (hlp0 : lp ≠ 0)
    (hlm0 : lm ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lm ⬝ᵥ x)) {u : ℝ} (hu : 0 < u) :
    {L : Mat n | IsFrame (companionAt B σ) Q L ∧ NormalizedBy sd L} ⊆
      colMat '' Set.pi Set.univ (fun _ => {x : Vec n | IsRealRoot (cartan Q) x ∧ |ev (phiU sd u) x| ≤
        1 + u * (sd.ρ * (∑ j, |lp j|) * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * (∑ j, |lm j|) /
          |jU (companionAt B σ) lp lm|)}) ∧
    ((∀ x, tu sd x ≠ u) → (colMat '' Set.pi Set.univ (fun _ => {x : Vec n | IsRealRoot (cartan Q) x ∧
        |ev (phiU sd u) x| ≤ 1 + u * (sd.ρ * (∑ j, |lp j|) * (sd.ρ * (ellP sd ⬝ᵥ sd.yp)) * (∑ j, |lm j|) /
          |jU (companionAt B σ) lp lm|)})).Finite) := by
  refine ⟨?_, fun hugen => (Set.Finite.pi fun _ => roots_bounded_finite hskew hup hconn hwild sd hu hugen _).image _⟩
  rintro L ⟨hL, hN⟩
  refine ⟨fun k => L *ᵥ simple k, fun k _ => ⟨hL.2 k, ?_⟩, colMat_cols L⟩
  have hb := (normalized_bound hskew hup hconn hwild sd hlp0 hlm0 hlp hlm hL).2 hN u hu k
  refine hb.trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left ?_ hu.le))
  have hY : 0 < ellP sd ⬝ᵥ sd.yp := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |lm j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ k))
  have : 0 ≤ ∑ j, |lp j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  positivity

end Effective

end QuiverMutation.Frames
