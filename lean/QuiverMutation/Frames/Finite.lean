import QuiverMutation.Frames.Window
import QuiverMutation.GenSection

/-!
# Frames are finite modulo the Coxeter shift (**(F)**)

Let `Q` be connected, wild and upper labelled, with spectral data `sd` (Perron functionals `ℓ^±`).

* **(F1) A height covector** (`roots_bounded_finite`): for a generic `u > 0`, `axis_chamber` gives a frame `w` with
  `φ_u > 0` on `w e_a` and `P_{φ_u} = w Δ⁺`. Every real root is `± w y` with `y ∈ Δ⁺`, so the real roots with
  `|φ_u| ≤ H` have coordinates bounded by `H / min_a φ_u(w e_a)` (`abs_coord_le`): they are finitely many.
* **(F2)** `ℓ^± ≠ 0` on real roots (`pq_ne_zero`, used through `lamP_ne_zero`).
* **(F3) Comparison of frames** (`frame_compare`): for frames `L`, `L₀` of the same `U`, `N = L L₀⁻¹` preserves the
  Euler form of `Q` and commutes with `Φ`, so `ℓ⁺ ∘ L = a (ℓ⁺ ∘ L₀)` and `ℓ⁻ ∘ L = b (ℓ⁻ ∘ L₀)`; and `a b = 1`,
  because `N y^∓ = a^{-1} y^∓, b^{-1} y^±` and `χ(y⁻, y⁺) = ℓ⁺(y⁺) ≠ 0` is preserved.
* **Normalization**: `S⁺(L) = Σ_k |ℓ⁺(L e_k)|` scales by `ρ^j` under `Φ^j` (`sP_shift`); a frame is *normalized* if
  `ρ⁻¹ < S⁺(L) ≤ 1`. Every frame has a normalized shift (`exists_normalized_shift`).
* **(F)** (`normalized_frames_finite`): the normalized frames are finitely many. With a reference `L₀`, a normalized
  `L` has `|a⁻¹| < ρ`, so `|φ_u(L e_k)| ≤ |ℓ⁺(L e_k)| + u |ℓ⁻(L e_k)| ≤ 1 + u ρ Σ_j |ℓ⁻(L₀ e_j)|`, and each column
  lies in the finite set of (F1).
-/

namespace QuiverMutation.Frames

open Matrix

variable {n : ℕ}

/-! ### (F1) A height covector -/

lemma intbox_finite (C : ℝ) : {z : Vec n | ∀ a, (|z a| : ℝ) ≤ C}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-⌈C⌉) ⌈C⌉) fun _ => Set.finite_Icc _ _).subset ?_
  intro z hz a _
  have h1 : (z a : ℝ) ≤ C := le_trans (le_abs_self _) (hz a)
  have h2 : -C ≤ (z a : ℝ) := by have := neg_abs_le (z a : ℝ); linarith [hz a]
  have hc := Int.le_ceil C
  constructor
  · have : ((-⌈C⌉ : ℤ) : ℝ) ≤ z a := by push_cast; linarith
    exact_mod_cast this
  · have : (z a : ℝ) ≤ ((⌈C⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

section Height

variable {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (hconn : IsConnected Q) (hwild : IsWild Q)
  (sd : SpectralData Q)

include hskew hup hconn hwild in
/-- **(F1)** For a generic `u > 0`, the real roots of bounded `|φ_u|` are finitely many. -/
theorem roots_bounded_finite {u : ℝ} (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u) (H : ℝ) :
    {x : Vec n | IsRealRoot (cartan Q) x ∧ |ev (phiU sd u) x| ≤ H}.Finite := by
  obtain ⟨-, w, -, -, -, hφpos, hP, hGen⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  have hn : 0 < n := pos_of_spectralData sd
  set φ : Fin n → ℝ := fun a => ev (phiU sd u) (w *ᵥ simple a) with hφdef
  obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ φ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hδ : 0 < φ a0 := hφpos a0
  have hφδ : ∀ a, φ a0 ≤ φ a := fun a => ha0 a (Finset.mem_univ _)
  have hevw : ∀ z : Vec n, ev φ z = ev (phiU sd u) (w *ᵥ z) := by
    intro z
    have e : φ = phiU sd u ᵥ* toReal w := funext fun a => (vecMul_toReal_apply _ w a).symm
    rw [e, ev_eq_dotProduct, ev_eq_dotProduct, ← dotProduct_mulVec, toReal_mulVec]
  refine ((intbox_finite (H / φ a0)).image fun z => w *ᵥ z).subset ?_
  rintro x ⟨hx, hH⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z : Vec n, (Nonneg z ∨ Nonpos z) ∧ w *ᵥ z = x := by
    rcases lt_or_gt_of_ne (hGen x hx) with hneg | hpos
    · have hmem : -x ∈ PosSys Q (phiU sd u) :=
        ⟨hx.neg (isCartanLike_cartan hskew), by rw [ev_neg]; linarith⟩
      rw [hP] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      refine ⟨-y, Or.inr fun i => ?_, ?_⟩
      · have := hy.2 i; simp only [Pi.neg_apply]; omega
      · rw [mulVec_neg, ← hyx, neg_neg]
    · have hmem : x ∈ PosSys Q (phiU sd u) := ⟨hx, hpos⟩
      rw [hP] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      exact ⟨y, Or.inl hy.2, hyx.symm⟩
  refine ⟨z, fun a => ?_, rfl⟩
  have := abs_coord_le hδ hφδ hz a
  rw [hevw] at this
  exact this.trans (div_le_div_of_nonneg_right hH hδ.le)

/-! ### (F3) Comparison of frames -/

/-- The Euler form `χ_V` is nondegenerate. -/
lemma chiR_nondeg {V : Mat n} (hV : IsUnitri V) {p q : Fin n → ℝ} (h : ∀ y, chiR V p y = chiR V q y) :
    p = q := by
  have hdet : IsUnit V.det := by rw [det_eq_one_of_unitri hV]; exact isUnit_one
  have hVV : toReal V * toReal V⁻¹ = 1 := by rw [← toReal_mul, mul_nonsing_inv V hdet, toReal_one]
  have hpq : p ᵥ* toReal V = q ᵥ* toReal V := by
    ext i
    have := h (Pi.single i 1)
    simpa only [chiR, dotProduct_mulVec, dotProduct_single, mul_one] using this
  calc p = p ᵥ* toReal V ᵥ* toReal V⁻¹ := by rw [vecMul_vecMul, hVV, vecMul_one]
    _ = q := by rw [hpq, vecMul_vecMul, hVV, vecMul_one]

/-- An isometry of the Euler form preserves `χ_V` on real vectors. -/
lemma chiR_aut {V N : Mat n} (hN : Nᵀ * V * N = V) (x y : Fin n → ℝ) :
    chiR V (toReal N *ᵥ x) (toReal N *ᵥ y) = chiR V x y := by
  have hR : (toReal N)ᵀ * toReal V * toReal N = toReal V := by
    rw [← toReal_transpose, ← toReal_mul, ← toReal_mul, hN]
  simp only [chiR]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hR]

include hskew hup hconn hwild in
/-- **(F3) Two frames of the same `U` differ, on `ℓ⁺` and `ℓ⁻`, by inverse factors `a`, `a⁻¹`.** -/
theorem frame_compare {B L L0 : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    (hL0 : IsFrame (companionAt B σ) Q L0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x : Vec n, ev (ellP sd) (L *ᵥ x) = a * ev (ellP sd) (L0 *ᵥ x) ∧
      ev (ellM sd) (L *ᵥ x) = a⁻¹ * ev (ellM sd) (L0 *ᵥ x) := by
  have hV : IsUnitri (companion Q) := companion_isUnitri Q
  set N := L * L0⁻¹
  set Ni := L0 * L⁻¹
  have h0 : L0⁻¹ * L0 = 1 := nonsing_inv_mul L0 hL0.det
  have h1 : L * L⁻¹ = 1 := mul_nonsing_inv L hL.det
  have hNNi : N * Ni = 1 := by
    simp only [N, Ni]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc L0⁻¹, h0, Matrix.one_mul, h1]
  have hNL0 : N * L0 = L := by simp only [N]; rw [Matrix.mul_assoc, h0, Matrix.mul_one]
  have hNaut : Nᵀ * companion Q * N = companion Q := by
    simp only [N]; rw [transpose_mul]
    calc (L0⁻¹)ᵀ * Lᵀ * companion Q * (L * L0⁻¹) = (L0⁻¹)ᵀ * (Lᵀ * companion Q * L) * L0⁻¹ := by simp only [Matrix.mul_assoc]
      _ = companion Q := by rw [hL.1]; exact hL0.gram_inv
  -- `Φ N = N Φ`
  have hcomm : coxeter Q * N = N * coxeter Q := by
    have : reflProd (cartan Q) simple * N = N * reflProd (cartan Q) simple := by
      rw [cartan_eq_companion_add hskew hup]; exact coxeter_conj_of_gram hV hV hNaut
    exact this
  have hcommR : toReal (coxeter Q) * toReal N = toReal N * toReal (coxeter Q) := by
    rw [← toReal_mul, ← toReal_mul, hcomm]
  -- `ℓ⁺ ∘ N = a ℓ⁺`, `ℓ⁻ ∘ N = b ℓ⁻`
  obtain ⟨a, ha⟩ := left_eig_eq_smul_ellP hskew hup sd (μ := ellP sd ᵥ* toReal N) (fun y => by
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hcommR, ← mulVec_mulVec,
      ellP_coxeter hskew hup])
  obtain ⟨b, hb⟩ := left_eig_eq_smul_ellM hskew hup sd (μ := ellM sd ᵥ* toReal N) (fun y => by
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hcommR, ← mulVec_mulVec,
      ellM_coxeter hskew hup])
  have hPN : ∀ z, ellP sd ⬝ᵥ (toReal N *ᵥ z) = a * (ellP sd ⬝ᵥ z) := fun z => by
    rw [dotProduct_mulVec, ha, smul_dotProduct, smul_eq_mul]
  have hMN : ∀ z, ellM sd ⬝ᵥ (toReal N *ᵥ z) = b * (ellM sd ⬝ᵥ z) := fun z => by
    rw [dotProduct_mulVec, hb, smul_dotProduct, smul_eq_mul]
  have hNNiR : ∀ z, toReal N *ᵥ (toReal Ni *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, ← toReal_mul, hNNi, toReal_one, one_mulVec]
  -- `y⁻ = a N y⁻`, `y⁺ = b N y⁺`
  have hym : sd.ym = a • (toReal N *ᵥ sd.ym) := by
    refine chiR_nondeg hV fun y => ?_
    have := hPN (toReal Ni *ᵥ y)
    rw [hNNiR, ellP_dot, ellP_dot, ← chiR_aut hNaut sd.ym (toReal Ni *ᵥ y), hNNiR] at this
    rw [this]; simp only [chiR, smul_dotProduct, smul_eq_mul]
  have hyp : sd.yp = b • (toReal N *ᵥ sd.yp) := by
    refine chiR_nondeg hV fun y => ?_
    have := hMN (toReal Ni *ᵥ y)
    rw [hNNiR, ellM_dot, ellM_dot, ← chiR_aut hNaut sd.yp (toReal Ni *ᵥ y), hNNiR] at this
    rw [this]; simp only [chiR, smul_dotProduct, smul_eq_mul]
  have hn : 0 < n := pos_of_spectralData sd
  have ha0 : a ≠ 0 := fun h => by
    have := congrFun hym ⟨0, hn⟩; rw [h, zero_smul] at this
    exact (sd.ym_pos ⟨0, hn⟩).ne' this
  have hb0 : b ≠ 0 := fun h => by
    have := congrFun hyp ⟨0, hn⟩; rw [h, zero_smul] at this
    exact (sd.yp_pos ⟨0, hn⟩).ne' this
  -- `a b = 1`
  have hab : b = a⁻¹ := by
    have hJ : chiR (companion Q) sd.ym sd.yp ≠ 0 := by
      rw [← ellP_dot]; exact ellP_yp_ne_zero hskew hup hconn hwild sd
    have hNym : toReal N *ᵥ sd.ym = a⁻¹ • sd.ym := by
      conv_rhs => rw [hym]
      rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hNyp : toReal N *ᵥ sd.yp = b⁻¹ • sd.yp := by
      conv_rhs => rw [hyp]
      rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    have key := chiR_aut hNaut sd.ym sd.yp
    rw [hNym, hNyp] at key
    simp only [chiR, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at key hJ
    have hJ' : a⁻¹ * b⁻¹ = 1 := by
      have h2 : (a⁻¹ * b⁻¹) * (sd.ym ⬝ᵥ (toReal (companion Q) *ᵥ sd.yp)) =
          1 * (sd.ym ⬝ᵥ (toReal (companion Q) *ᵥ sd.yp)) := by linear_combination key
      exact mul_right_cancel₀ hJ h2
    have hab1 : a * b = 1 := by rw [← inv_eq_one, mul_inv]; exact hJ'
    exact eq_inv_of_mul_eq_one_right hab1
  refine ⟨a, ha0, fun x => ⟨?_, ?_⟩⟩
  · rw [← hNL0, ← mulVec_mulVec, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, hPN]
  · rw [← hNL0, ← mulVec_mulVec, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, hMN, hab]

/-! ### Normalization -/

/-- `S⁺(L) = Σ_k |ℓ⁺(L e_k)|`. -/
noncomputable def sP (sd : SpectralData Q) (L : Mat n) : ℝ := ∑ k, |ev (ellP sd) (L *ᵥ simple k)|

/-- `L` is normalized for the Perron data `sd`: `ρ⁻¹ < S⁺(L) ≤ 1`. -/
def NormalizedBy (sd : SpectralData Q) (L : Mat n) : Prop := sd.ρ⁻¹ < sP sd L ∧ sP sd L ≤ 1

include hskew hup in
lemma ev_ellP_phiPow (j : ℤ) (x : Vec n) :
    ev (ellP sd) (phiPow Q j *ᵥ x) = sd.ρ ^ j * ev (ellP sd) x := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have h1 : ∀ x : Vec n, ev (ellP sd) (phiPow Q 1 *ᵥ x) = sd.ρ * ev (ellP sd) x := fun x => by
    rw [phiPow, coxPow_one_eq hskew hup, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, ellP_coxeter hskew hup]
  have hm1 : ∀ x : Vec n, ev (ellP sd) (phiPow Q (-1) *ᵥ x) = sd.ρ⁻¹ * ev (ellP sd) x := fun x => by
    have := h1 (phiPow Q (-1) *ᵥ x)
    rw [mulVec_mulVec, phiPow, phiPow, ← coxPow_add, show (1 : ℤ) + -1 = 0 by norm_num] at this
    rw [show coxPow (companion_isUnitri Q) 0 = 1 by simp [coxPow], one_mulVec] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]; rfl
  induction j using Int.induction_on generalizing x with
  | zero => simp [phiPow, coxPow]
  | succ k ih =>
    rw [phiPow, coxPow_add, ← mulVec_mulVec, ← phiPow, ih, ← phiPow, h1, zpow_add_one₀ hρ]; ring
  | pred k ih =>
    rw [phiPow, sub_eq_add_neg, coxPow_add, ← mulVec_mulVec, ← phiPow, ih, ← phiPow, hm1, zpow_add₀ hρ,
      _root_.zpow_neg_one]; ring

include hskew hup in
/-- `S⁺(Φ^j L) = ρ^j S⁺(L)`. -/
lemma sP_shift (L : Mat n) (j : ℤ) : sP sd (phiPow Q j * L) = sd.ρ ^ j * sP sd L := by
  have hρj : 0 < sd.ρ ^ j := zpow_pos (by linarith [sd.one_lt]) j
  simp only [sP, ← mulVec_mulVec, ev_ellP_phiPow hskew hup sd, abs_mul, abs_of_pos hρj, Finset.mul_sum]

include hskew hup hconn hwild in
/-- **Every frame has a normalized shift.** -/
theorem exists_normalized_shift {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    ∃ j : ℤ, NormalizedBy sd (phiPow Q j * L) := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : sd.ρ ≠ 0 := by linarith
  have hS : 0 < sP sd L := by
    refine Finset.sum_pos (fun k _ => abs_pos.2 ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have := lamP_ne_zero hskew hup hconn hwild sd hL k
    rwa [lamP, vecMul_toReal_apply] at this
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hS hρ1
  refine ⟨-(m + 1), ?_, ?_⟩
  · rw [sP_shift hskew hup sd]
    have hpos : 0 < sd.ρ ^ (-(m + 1)) := zpow_pos (by linarith) _
    have e : sd.ρ ^ (-(m + 1)) * sd.ρ ^ m = sd.ρ⁻¹ := by
      rw [← zpow_add₀ hρ0, show -(m + 1) + m = -1 by ring, _root_.zpow_neg_one]
    rw [← e]; exact mul_lt_mul_of_pos_left hm1 hpos
  · rw [sP_shift hskew hup sd]
    have hpos : 0 < sd.ρ ^ (-(m + 1)) := zpow_pos (by linarith) _
    have e : sd.ρ ^ (-(m + 1)) * sd.ρ ^ (m + 1) = 1 := by
      rw [← zpow_add₀ hρ0, show -(m + 1) + (m + 1) = 0 by ring, zpow_zero]
    rw [← e]; exact mul_le_mul_of_nonneg_left hm2 hpos.le

include hskew hup hconn hwild in
/-- **(F) The normalized frames are finitely many.** -/
theorem normalized_frames_finite (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    {L : Mat n | IsFrame (companionAt B σ) Q L ∧ NormalizedBy sd L}.Finite := by
  obtain ⟨u, hu1, -, hugen⟩ := exists_generic_between hskew hup sd one_pos one_lt_two
  have hu : 0 < u := by linarith
  rcases Set.eq_empty_or_nonempty {L : Mat n | IsFrame (companionAt B σ) Q L ∧ NormalizedBy sd L} with he | hne
  · rw [he]; exact Set.finite_empty
  obtain ⟨L0, hL0, hN0⟩ := hne
  set C := ∑ k, |ev (ellM sd) (L0 *ᵥ simple k)|
  set H := 1 + u * (sd.ρ * C)
  have hR := roots_bounded_finite hskew hup hconn hwild sd hu hugen H
  refine ((Set.Finite.pi (t := fun _ : Fin n => {x : Vec n | IsRealRoot (cartan Q) x ∧
    |ev (phiU sd u) x| ≤ H}) fun _ => hR).image fun c => colMat c).subset ?_
  rintro L ⟨hL, hN⟩
  refine ⟨fun k => L *ᵥ simple k, fun k _ => ⟨hL.2 k, ?_⟩, colMat_cols L⟩
  obtain ⟨a, -, ha⟩ := frame_compare hskew hup hconn hwild sd hL hL0
  have hsP : sP sd L = |a| * sP sd L0 := by simp only [sP, (ha _).1, abs_mul, Finset.mul_sum]
  have hρpos : 0 < sd.ρ := by linarith [sd.one_lt]
  have h1 : sd.ρ⁻¹ < |a| :=
    calc sd.ρ⁻¹ < sP sd L := hN.1
      _ = |a| * sP sd L0 := hsP
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hN0.2 (abs_nonneg a)
      _ = |a| := mul_one _
  have hainv : |a⁻¹| ≤ sd.ρ := by rw [abs_inv]; exact (inv_lt_of_inv_lt₀ hρpos h1).le
  have hP : |ev (ellP sd) (L *ᵥ simple k)| ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun j => |ev (ellP sd) (L *ᵥ simple j)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ k)) hN.2
  have hM : |ev (ellM sd) (L *ᵥ simple k)| ≤ sd.ρ * C := by
    rw [(ha _).2, abs_mul]
    exact mul_le_mul hainv (Finset.single_le_sum (f := fun j => |ev (ellM sd) (L0 *ᵥ simple j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)) (abs_nonneg _) hρpos.le
  have hev : ev (phiU sd u) (L *ᵥ simple k) =
      ev (ellP sd) (L *ᵥ simple k) - u * ev (ellM sd) (L *ᵥ simple k) := by
    rw [ev_phiU, pF, qF, ev_neg_fun, ev_neg_fun]; ring
  show |ev (phiU sd u) (L *ᵥ simple k)| ≤ H
  rw [hev]
  calc |ev (ellP sd) (L *ᵥ simple k) - u * ev (ellM sd) (L *ᵥ simple k)|
      ≤ |ev (ellP sd) (L *ᵥ simple k)| + |u * ev (ellM sd) (L *ᵥ simple k)| := abs_sub _ _
    _ ≤ 1 + u * (sd.ρ * C) := by
      rw [abs_mul, abs_of_pos hu]
      exact add_le_add hP (mul_le_mul_of_nonneg_left hM hu.le)

end Height

end QuiverMutation.Frames
