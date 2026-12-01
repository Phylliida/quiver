import QuiverMutation.Lin28.Local

/-!
# Log 28, local layer: elementary height bounds and the costs of exceptional operations

`docs/lean-ug/LIN28-BLUEPRINT.md` §1, items 4–7. The geometric inputs enter as hypotheses:
* the dominance lemma (V12 §6.18) through `μ_p h(x) ≤ h(y)`, with `μ_p = (p + √(p²−4))/2` (`muP`);
* the imaginary-direction comparison (log 28 §5.2) through `P_K(v) ≤ μ_q P_K(u)` (sign reversal, `q = p² − 2`,
  `μ_q = μ_p²`) or `P_K(δ) ≤ 0` (compression, `q = 2`); its analytic step is `limit_pairing_nonpos`.

Results:
* §1: `sign_reversal_height` (`p ≥ 3`: `h(px − y) < h(y)/4`), `compression_height` (the product of the two heights
  drops by more than `4`, and `(k+1) h(b) ≤ h(y)`), `within_bin_halving` (`p = 1` in one bin halves the taller
  height), `same_bin_pairing` (pairing `≥ 3` forces `h(y) > 2h(x)`, so pairings in one bin are `1` or `2`).
* §5.2: `limit_pairing_nonpos`: a rescaled limit of pairings of positive roots under the PE bound is `≤ 0`.
* §5.3: `FK_sign_reversal`: `P ≤ μ P'` with `μ ≥ 1` gives `F_K(y') − F_K(y) ≤ 12` (in fact `≤ 1`).
* §5.4: `FK_compression_short` (`P_K(δ) ≤ 0`: the short position's potential does not increase) and
  `FK_compression_tall` (`P_K(x) ≤ 0`, `k + 1 ≤ h(y)/h(b)`: `F_K(b) − F_K(y) ≤ log₂(h(y)/h(b))`).
-/

namespace QuiverMutation.Lin28

open Filter Topology

/-! ### §1 Elementary height bounds -/

/-- `μ_p = (p + √(p² − 4))/2`. -/
noncomputable def muP (p : ℝ) : ℝ := (p + Real.sqrt (p ^ 2 - 4)) / 2

lemma muP_ge {p : ℝ} (hp : 3 ≤ p) : 5 / 2 ≤ muP p := by
  have h : 2 ≤ Real.sqrt (p ^ 2 - 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold muP; linarith

/-- `μ_p (p − μ_p) = 1`. -/
lemma muP_mul {p : ℝ} (hp : 2 ≤ p) : muP p * (p - muP p) = 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p ^ 2 - 4 by nlinarith)
  unfold muP; nlinarith

/-- **§1 Sign reversal**: for `p ≥ 3`, dominance `μ_p h(x) ≤ h(y)` gives `h(px − y) < h(y)/4`. -/
theorem sign_reversal_height {p : ℝ} (hp : 3 ≤ p) {hx hy : ℝ} (hx0 : 0 < hx) (hdom : muP p * hx ≤ hy) :
    p * hx - hy < hy / 4 := by
  have hμ := muP_ge hp
  have hm := muP_mul (show (2 : ℝ) ≤ p by linarith)
  set μ := muP p
  have hpm : p - μ ≤ 2 / 5 := by
    have : 0 < p - μ := by nlinarith
    nlinarith
  have hxy : hx ≤ 2 / 5 * hy := by nlinarith
  have hy0 : 0 < hy := by nlinarith
  have h1 : p * hx - hy ≤ (p - μ) * hx := by nlinarith
  have h2 : (p - μ) * hx ≤ 2 / 5 * (2 / 5 * hy) := by
    have : 0 ≤ p - μ := by nlinarith
    exact mul_le_mul hpm hxy hx0.le (by norm_num)
  linarith

/-- **§1 Pairings inside one bin are `1` or `2`**: pairing `p ≥ 3` and dominance give `h(y) > 2h(x)`. -/
theorem same_bin_pairing {p : ℝ} (hp : 3 ≤ p) {hx hy : ℝ} (hx0 : 0 < hx) (hdom : muP p * hx ≤ hy) :
    2 * hx < hy := by
  have := muP_ge hp; nlinarith

/-- **§1 A `p = 1` move inside one bin halves the taller height**. -/
theorem within_bin_halving {hx hy : ℝ} (hxy : hy < 2 * hx) : hy - hx < hy / 2 := by linarith

/-- **§1 Affine dihedral compression** (`p = 2`, `h(x) < h(y) < 2h(x)`): with `δ = h(y) − h(x)`,
`k = ⌊h(x)/δ⌋`, the new heights `h(a) = h(x) − kδ`, `h(b) = (k+1)δ − h(x)` satisfy `h(a) ≥ 0`, `h(b) > 0`,
`4 h(a) h(b) < h(x) h(y)`, `k ≥ 1` and `(k+1) h(b) ≤ h(y)`. -/
theorem compression_height {hx hy : ℝ} (h0 : 0 < hx) (h1 : hx < hy) (h2 : hy < 2 * hx) :
    let δ := hy - hx
    let k := ⌊hx / δ⌋
    0 ≤ hx - k * δ ∧ 0 < (k + 1) * δ - hx ∧ 4 * (hx - k * δ) * ((k + 1) * δ - hx) < hx * hy ∧ 1 ≤ k ∧
      ((k : ℝ) + 1) * ((k + 1) * δ - hx) ≤ hy := by
  intro δ k
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hk1 : (k : ℝ) ≤ hx / δ := Int.floor_le _
  have hk2 : hx / δ < k + 1 := Int.lt_floor_add_one _
  have hk1' : (k : ℝ) * δ ≤ hx := by rwa [le_div_iff₀ hδ] at hk1
  have hk2' : hx < (k + 1) * δ := by rwa [div_lt_iff₀ hδ] at hk2
  have hkge : 1 ≤ k := by
    rw [Int.le_floor]; push_cast
    rw [le_div_iff₀ hδ]; simp only [δ]; linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hkge
  refine ⟨by linarith, by linarith, ?_, hkge, ?_⟩
  · have hsum : (hx - k * δ) + ((k + 1) * δ - hx) = δ := by ring
    have hamgm : 4 * (hx - k * δ) * ((k + 1) * δ - hx) ≤ δ ^ 2 := by
      nlinarith [sq_nonneg ((hx - k * δ) - ((k + 1) * δ - hx))]
    have hxd : δ ≤ hx := by nlinarith
    have hyd : 2 * δ ≤ hy := by simp only [δ] at hxd ⊢; linarith
    nlinarith
  · have hb : (k + 1) * δ - hx ≤ δ := by linarith
    have hk0 : (0 : ℝ) ≤ k + 1 := by linarith
    have : ((k : ℝ) + 1) * ((k + 1) * δ - hx) ≤ (k + 1) * δ := mul_le_mul_of_nonneg_left hb hk0
    simp only [δ] at this hk1' ⊢; nlinarith

/-! ### §5.2 The analytic step of the imaginary-direction comparison -/

/-- **§5.2 (analytic step)**. Let `f m = ⟨ρ_m, z_K⟩` and `g m = h(ρ_m) ≥ g_min > 0` for positive roots `ρ_m`, with the
PE bound `f m · g m < H`, and let `f m / B m → L` with `B m → ∞` (the rescaled roots tend to `v − μ_q u`). Then
`L ≤ 0`, i.e. `⟨v − μ_q u, z_K⟩ ≤ 0`. -/
theorem limit_pairing_nonpos {f g B : ℕ → ℝ} {H gmin L : ℝ} (hg : 0 < gmin) (hgm : ∀ m, gmin ≤ g m)
    (hPE : ∀ m, f m * g m < H) (hB : Tendsto B atTop atTop)
    (hlim : Tendsto (fun m => f m / B m) atTop (𝓝 L)) : L ≤ 0 := by
  set M' := max H 0 / gmin
  have hf : ∀ m, f m ≤ M' := by
    intro m
    have hgm0 : 0 < g m := lt_of_lt_of_le hg (hgm m)
    have h1 : f m < H / g m := by rw [lt_div_iff₀ hgm0]; exact hPE m
    have h2 : H / g m ≤ M' := by
      calc H / g m ≤ max H 0 / g m := div_le_div_of_nonneg_right (le_max_left _ _) hgm0.le
        _ ≤ max H 0 / gmin := div_le_div_of_nonneg_left (le_max_right _ _) hg (hgm m)
    linarith
  have hlim0 : Tendsto (fun m => M' / B m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hev : ∀ᶠ m in atTop, f m / B m ≤ M' / B m := by
    filter_upwards [hB.eventually_gt_atTop 0] with m hm
    exact div_le_div_of_nonneg_right (hf m) hm.le
  exact le_of_tendsto_of_tendsto hlim hlim0 hev

/-! ### The potential under exceptional operations -/

lemma defK_anti {P P' : ℤ} (h : P ≤ P') : defK P' ≤ defK P := max_le_max le_rfl (by omega)

lemma defK_pos (P : ℤ) : (0 : ℝ) < (defK P : ℝ) + 4620 := by
  have : (1 : ℝ) ≤ defK P := by exact_mod_cast le_max_left 1 (2310 - P)
  linarith

/-- `F_K` is antitone in `P_K`. -/
lemma FK_anti {P P' : ℤ} (h : P ≤ P') : FK P' ≤ FK P := by
  unfold FK
  refine Real.logb_le_logb_of_le one_lt_two (defK_pos P') ?_
  have : (defK P' : ℝ) ≤ defK P := by exact_mod_cast defK_anti h
  linarith

/-- **§5.3 Sign reversal**: `P_K(y) ≤ μ P_K(y')` with `μ ≥ 1` (from the imaginary-direction comparison with
`μ = μ_p²`) gives `F_K(y') − F_K(y) ≤ 12`. -/
theorem FK_sign_reversal {P P' : ℤ} {μ : ℝ} (hμ : 1 ≤ μ) (h : (P : ℝ) ≤ μ * P') : FK P' - FK P ≤ 12 := by
  rcases le_or_gt P 0 with hP | hP
  · -- the deficit does not grow
    have hPP : P ≤ P' := by
      rcases le_or_gt 0 P' with h0 | h0
      · omega
      · have : (P' : ℝ) < 0 := by exact_mod_cast h0
        have : (P : ℝ) ≤ P' := by nlinarith
        exact_mod_cast this
    have := FK_anti hPP; linarith
  · -- the deficit is at most `2309` afterwards
    have hP'pos : 0 < P' := by
      have : (0 : ℝ) < μ * P' := lt_of_lt_of_le (by exact_mod_cast hP) h
      have : (0 : ℝ) < P' := by nlinarith
      exact_mod_cast this
    have hD' : defK P' ≤ 2309 := max_le (by norm_num) (by omega)
    have h1 : FK P' ≤ 13 := by
      unfold FK
      have : (defK P' : ℝ) + 4620 ≤ 2 ^ (13 : ℕ) := by
        have : (defK P' : ℝ) ≤ 2309 := by exact_mod_cast hD'
        norm_num; linarith
      calc Real.logb 2 ((defK P' : ℝ) + 4620) ≤ Real.logb 2 (2 ^ (13 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (defK_pos P') this
        _ = 13 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have h2 : 12 ≤ FK P := by
      unfold FK
      have : (2 : ℝ) ^ (12 : ℕ) ≤ (defK P : ℝ) + 4620 := by
        have : (1 : ℝ) ≤ defK P := by exact_mod_cast le_max_left 1 (2310 - P)
        norm_num; linarith
      calc (12 : ℝ) = Real.logb 2 (2 ^ (12 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
        _ ≤ _ := Real.logb_le_logb_of_le one_lt_two (by positivity) this
    linarith

/-- **§5.4 Compression, the short position**: `a = x − kδ` with `P_K(δ) ≤ 0` (imaginary direction, `q = 2`): the
potential does not increase. -/
theorem FK_compression_short {Px Pd k : ℤ} (hk : 0 ≤ k) (hd : Pd ≤ 0) : FK (Px - k * Pd) ≤ FK Px :=
  FK_anti (by nlinarith)

lemma defK_mul_le {m P : ℤ} (hm : 1 ≤ m) : defK (m * P) ≤ m * defK P := by
  unfold defK
  rcases le_or_gt 0 P with hP | hP
  · have h1 : max 1 (2310 - m * P) ≤ max 1 (2310 - P) := max_le_max le_rfl (by nlinarith)
    have h2 : (1 : ℤ) ≤ max 1 (2310 - P) := le_max_left _ _
    nlinarith
  · have he : max 1 (2310 - P) = 2310 - P := max_eq_right (by omega)
    rw [he]
    exact max_le (by nlinarith) (by nlinarith)

/-- **§5.4 Compression, the tall position**: `b = (k+1) y − (k+2) x` with `P_K(x) ≤ 0` (the shorter pivot is obtuse
to `K`) and `k + 1 ≤ h(y)/h(b)`: `F_K(b) − F_K(y) ≤ log₂(h(y)/h(b))`. -/
theorem FK_compression_tall {Px Py k : ℤ} (hk : 0 ≤ k) (hx : Px ≤ 0) {ratio : ℝ}
    (hr : (k : ℝ) + 1 ≤ ratio) : FK ((k + 1) * Py - (k + 2) * Px) - FK Py ≤ Real.logb 2 ratio := by
  have hD : defK ((k + 1) * Py - (k + 2) * Px) ≤ (k + 1) * defK Py :=
    (defK_anti (show (k + 1) * Py ≤ (k + 1) * Py - (k + 2) * Px by nlinarith)).trans
      (defK_mul_le (by omega))
  have hDy : (1 : ℝ) ≤ defK Py := by exact_mod_cast le_max_left 1 (2310 - Py)
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hb : (defK ((k + 1) * Py - (k + 2) * Px) : ℝ) + 4620 ≤ ((k : ℝ) + 1) * ((defK Py : ℝ) + 4620) := by
    have : (defK ((k + 1) * Py - (k + 2) * Px) : ℝ) ≤ ((k : ℝ) + 1) * defK Py := by exact_mod_cast hD
    nlinarith
  have hpos := defK_pos Py
  unfold FK
  calc Real.logb 2 ((defK ((k + 1) * Py - (k + 2) * Px) : ℝ) + 4620) - Real.logb 2 ((defK Py : ℝ) + 4620)
      ≤ Real.logb 2 (((k : ℝ) + 1) * ((defK Py : ℝ) + 4620)) - Real.logb 2 ((defK Py : ℝ) + 4620) := by
        have := Real.logb_le_logb_of_le one_lt_two (defK_pos _) hb; linarith
    _ = Real.logb 2 ((k : ℝ) + 1) := by
        rw [Real.logb_mul (by linarith) hpos.ne']; ring
    _ ≤ Real.logb 2 ratio := Real.logb_le_logb_of_le one_lt_two (by linarith) hr

end QuiverMutation.Lin28
