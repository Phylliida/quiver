import QuiverMutation.DyadicDecide.Heights
import QuiverMutation.UserImpl.CapGeneric

/-!
# Arithmetic of `_heights`: enclosures and rounding (DYAD2)

* `boundsAux_spec`: `Rho.bounds` encloses `p(r)` for every `r ∈ [lo, hi]`, `lo ≥ 0`;
* `ivMul_spec`: `iv_mul` encloses products;
* `irootCeil_spec`: `iroot_ceil(x, p)` is the least `r` with `r^p ≥ x` (`x ≥ 2`, `p ≥ 1`);
* `tIv_spec`: `t = 2^{1/(n+1)}` lies in `tIv n W`;
* `roundHE_spec`: Python's `round` is within `1/2`.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### `Rho.bounds` -/

lemma boundsAux_spec (lo hi : ℚ) {r : ℝ} (h0 : 0 ≤ (lo : ℝ)) (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ hi) :
    ∀ (p : List ℤ) (i : ℕ), ((boundsAux lo hi i p).1 : ℝ) ≤ r ^ i * LP.eval r p ∧
      r ^ i * LP.eval r p ≤ (boundsAux lo hi i p).2 := by
  intro p
  induction p with
  | nil => intro i; simp [boundsAux, LP.eval]
  | cons c l ih =>
    intro i
    obtain ⟨h1, h2⟩ := ih (i + 1)
    have hr0 : 0 ≤ r := h0.trans hlo
    have hp1 : (lo : ℝ) ^ i ≤ r ^ i := pow_le_pow_left₀ h0 hlo i
    have hp2 : r ^ i ≤ (hi : ℝ) ^ i := pow_le_pow_left₀ hr0 hhi i
    have hev : r ^ i * LP.eval r (c :: l) = (c : ℝ) * r ^ i + r ^ (i + 1) * LP.eval r l := by
      simp only [LP.eval, algebraMap_int_eq, eq_intCast]; ring
    rw [hev]
    simp only [boundsAux]
    split_ifs with hc
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      push_cast
      constructor <;> nlinarith
    · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      push_cast
      constructor <;> nlinarith

lemma boundsP_spec (lo hi : ℚ) {r : ℝ} (h0 : 0 ≤ (lo : ℝ)) (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ hi) (p : List ℤ) :
    ((boundsP lo hi p).1 : ℝ) ≤ LP.eval r p ∧ LP.eval r p ≤ (boundsP lo hi p).2 := by
  have := boundsAux_spec lo hi h0 hlo hhi p 0
  simpa [boundsP] using this

/-! ### `iv_mul` -/

lemma rdP_le (z : ℚ) (P : ℕ) : rdP z P ≤ z := by
  unfold rdP
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

lemma le_ruP (z : ℚ) (P : ℕ) : z ≤ ruP z P := by
  unfold ruP
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

lemma mul_between {u v w : ℝ} (h1 : u ≤ w) (h2 : w ≤ v) (c : ℝ) :
    min (u * c) (v * c) ≤ w * c ∧ w * c ≤ max (u * c) (v * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hc),
      (mul_le_mul_of_nonneg_right h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hc),
      (mul_le_mul_of_nonpos_right h1 hc).trans (le_max_left _ _)⟩

lemma ivMul_spec (a b : ℚ × ℚ) (P : ℕ) {x y : ℝ} (hx1 : (a.1 : ℝ) ≤ x) (hx2 : x ≤ a.2)
    (hy1 : (b.1 : ℝ) ≤ y) (hy2 : y ≤ b.2) :
    ((ivMul a b P).1 : ℝ) ≤ x * y ∧ x * y ≤ (ivMul a b P).2 := by
  obtain ⟨h1, h2⟩ := mul_between hx1 hx2 y
  obtain ⟨h3, h4⟩ := mul_between hy1 hy2 (a.1 : ℝ)
  obtain ⟨h5, h6⟩ := mul_between hy1 hy2 (a.2 : ℝ)
  have e1 : ∀ u v : ℝ, u * v = v * u := fun u v => mul_comm u v
  simp only [ivMul]
  constructor
  · refine le_trans (Rat.cast_le.mpr (rdP_le _ P)) ?_
    push_cast
    have hm1 : min (min ((a.1 : ℝ) * b.1) (a.1 * b.2)) (min ((a.2 : ℝ) * b.1) (a.2 * b.2)) ≤ a.1 * y := by
      rw [e1 (a.1 : ℝ) y]; rw [e1 (a.1 : ℝ) b.1, e1 (a.1 : ℝ) b.2]
      exact (min_le_left _ _).trans h3
    have hm2 : min (min ((a.1 : ℝ) * b.1) (a.1 * b.2)) (min ((a.2 : ℝ) * b.1) (a.2 * b.2)) ≤ a.2 * y := by
      rw [e1 (a.2 : ℝ) y]; rw [e1 (a.2 : ℝ) b.1, e1 (a.2 : ℝ) b.2]
      exact (min_le_right _ _).trans h5
    exact le_trans (le_min hm1 hm2) h1
  · refine le_trans ?_ (Rat.cast_le.mpr (le_ruP _ P))
    push_cast
    have hm1 : (a.1 : ℝ) * y ≤ max (max ((a.1 : ℝ) * b.1) (a.1 * b.2)) (max ((a.2 : ℝ) * b.1) (a.2 * b.2)) := by
      rw [e1 (a.1 : ℝ) y]; rw [e1 (a.1 : ℝ) b.1, e1 (a.1 : ℝ) b.2]
      exact h4.trans (le_max_left _ _)
    have hm2 : (a.2 : ℝ) * y ≤ max (max ((a.1 : ℝ) * b.1) (a.1 * b.2)) (max ((a.2 : ℝ) * b.1) (a.2 * b.2)) := by
      rw [e1 (a.2 : ℝ) y]; rw [e1 (a.2 : ℝ) b.1, e1 (a.2 : ℝ) b.2]
      exact h6.trans (le_max_right _ _)
    exact le_trans h2 (max_le hm1 hm2)

/-! ### `iroot_ceil` and the enclosure of `t` -/

lemma irootLoop_spec (x p : ℕ) :
    ∀ (f lo hi : ℕ), lo ^ p < x → x ≤ hi ^ p → lo < hi → hi - lo ≤ 2 ^ f →
      x ≤ (irootLoop x p f lo hi) ^ p ∧ (irootLoop x p f lo hi - 1) ^ p < x := by
  intro f
  induction f with
  | zero =>
    intro lo hi h1 h2 h3 h4
    simp only [irootLoop]
    have : hi - 1 ≤ lo := by simp at h4; omega
    exact ⟨h2, lt_of_le_of_lt (Nat.pow_le_pow_left this p) h1⟩
  | succ f ih =>
    intro lo hi h1 h2 h3 h4
    simp only [irootLoop]
    split_ifs with h5 h6
    · have : hi - 1 ≤ lo := by omega
      exact ⟨h2, lt_of_le_of_lt (Nat.pow_le_pow_left this p) h1⟩
    · apply ih lo ((lo + hi) / 2) h1 h6 (by omega)
      rw [pow_succ] at h4; omega
    · apply ih ((lo + hi) / 2) hi (not_le.1 h6) h2 (by omega)
      rw [pow_succ] at h4; omega

lemma irootCeil_spec {x p : ℕ} (hp : 1 ≤ p) (hx : 2 ≤ x) :
    x ≤ (irootCeil x p) ^ p ∧ (irootCeil x p - 1) ^ p < x := by
  unfold irootCeil
  rw [if_neg (by omega)]
  apply irootLoop_spec x p (Nat.size x + 1) 0 x
  · rw [zero_pow (by omega)]; omega
  · calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ p := Nat.pow_le_pow_right (by omega) hp
  · omega
  · have := Nat.lt_size_self x
    rw [pow_succ]; omega

/-- `t = 2^{1/(n+1)}`. -/
noncomputable def tR (n : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (n + 1))

lemma tR_pow (n : ℕ) : tR n ^ (n + 1) = 2 := by
  have := UserImpl.two_rpow_pow n
  simpa [tR] using this

lemma tR_pos (n : ℕ) : 0 < tR n := Real.rpow_pos_of_pos (by norm_num) _

/-- **The enclosure of `t`**. -/
lemma tIv_spec (n W : ℕ) : ((tIv n W).1 : ℝ) ≤ tR n ∧ tR n ≤ (tIv n W).2 := by
  set u := irootCeil (2 ^ (W * (n + 1) + 1)) (n + 1) with hu
  have hx : 2 ≤ 2 ^ (W * (n + 1) + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (W * (n + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨h1, h2⟩ := irootCeil_spec (p := n + 1) (by omega) hx
  rw [← hu] at h1 h2
  have h2W : (0 : ℝ) < 2 ^ W := by positivity
  have hu1 : 1 ≤ u := by
    by_contra h; push Not at h
    have : u = 0 := by omega
    rw [this, zero_pow (by omega)] at h1; omega
  have htpow := tR_pow n
  have ht0 := tR_pos n
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ (n + 1) ≤ 2 ↔ y ≤ tR n) := by
    intro y hy
    rw [← htpow]
    exact pow_le_pow_iff_left₀ hy ht0.le (by omega)
  have key' : ∀ y : ℝ, 0 ≤ y → (y ^ (n + 1) < 2 ↔ y < tR n) := by
    intro y hy
    rw [← htpow]
    exact pow_lt_pow_iff_left₀ hy ht0.le (by omega)
  simp only [tIv]
  push_cast
  constructor
  · have hy : (0 : ℝ) ≤ ((u : ℝ) - 1) / 2 ^ W := div_nonneg (by have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
                                                                linarith) h2W.le
    refine ((key' _ hy).1 ?_).le
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have : (((u - 1 : ℕ) : ℝ)) ^ (n + 1) < ((2 ^ (W * (n + 1) + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub hu1] at this
    calc ((u : ℝ) - 1) ^ (n + 1) < 2 ^ (W * (n + 1) + 1) := this
      _ = 2 * (2 ^ W) ^ (n + 1) := by rw [← pow_mul, pow_succ]; ring
  · by_contra hc; push Not at hc
    have hy : (0 : ℝ) ≤ (u : ℝ) / 2 ^ W := by positivity
    have := (key' _ hy).2 hc
    rw [div_pow, div_lt_iff₀ (by positivity)] at this
    have h1' : ((2 ^ (W * (n + 1) + 1) : ℕ) : ℝ) ≤ ((u ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    have e : (2 : ℝ) ^ (W * (n + 1) + 1) = 2 * (2 ^ W) ^ (n + 1) := by rw [← pow_mul, pow_succ]; ring
    linarith

lemma tIv_width (n W : ℕ) : (tIv n W).2 - (tIv n W).1 = 1 / 2 ^ W := by
  simp only [tIv]; ring

/-! ### Python's `round` -/

lemma roundHE_spec (q : ℚ) : |(roundHE q : ℚ) - q| ≤ 1 / 2 := by
  unfold roundHE
  dsimp only
  have h1 := Int.floor_le q
  have h2 := Int.lt_floor_add_one q
  split_ifs with ha hb hc
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; push_cast; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; push_cast; constructor <;> linarith

end QuiverMutation.Dyadic
