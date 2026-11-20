import QuiverMutation.WildSmall

/-!
# Small certificates at an axis quiver (`writeup/simple-decidability.tex`, Proposition 5.8)

An *axis quiver* is a connected wild upper labelled acyclic quiver `Q` with spectral data `sd` and
a point `u > 0` such that `φ_u = u q - p` is positive on every simple root. For every quiver `B'`
in the mutation class of `Q`, `small_cert_axis` produces a certificate with acyclic quiver `Q`
whose rows are bounded by `XQU sd u (companionAt B' σ)`. The bound is computed from `Q`, `u` and
the companion `U = U(B', σ)` alone: from `γ = ℓ⁺(y⁺)`, `h = min_k φ_u(e_k)`, and the adjugate of
`ρ - c_U` (a rank-one matrix built from the eigenvectors of `c_U`, `KBound.lean`).

The proof shifts the `c`-vectors `x_a` of a seed by a power `Φ^j`. The sign of `Φ^j x_a` is the
sign of `h_a(j) = u q(x_a) - ρ^{2j} p(x_a)`; a shift `j` with the sign pattern of `j = 0` gives a
certificate (`shift_cert`), and the window lemmas (`window_choice`) find such a `j` at which
`u ρ^{-j} M_q + ρ^j M_p` is at most `2 ρ √(u M_p M_q) √m`.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### The window -/

section Window

/-- `h_a(j) = u q_a - ρ^{2j} p_a`. -/
noncomputable def hsg (ρ u : ℝ) (p q : Fin n → ℝ) (j : ℤ) (a : Fin n) : ℝ :=
  u * q a - ρ ^ (2 * j) * p a

lemma zpow_two_mul' {ρ : ℝ} (j : ℤ) : ρ ^ (2 * j) = (ρ ^ j) ^ 2 := by
  rw [mul_comm, _root_.zpow_mul]; norm_cast

lemma zpow_two_mul_add_two {ρ : ℝ} (hρ : ρ ≠ 0) (j : ℤ) :
    ρ ^ (2 * j + 2) = (ρ ^ j) ^ 2 * ρ ^ 2 := by
  rw [zpow_add₀ hρ, zpow_two_mul']; norm_cast

/-- A sign change of `h_a` between `j` and `j + 1` brackets `u |q_a|`. -/
lemma flip_bracket {ρ u : ℝ} {p q : Fin n → ℝ} (hρ : 1 < ρ) (hu : 0 < u) {j : ℤ} {a : Fin n}
    (h : hsg ρ u p q j a * hsg ρ u p q (j + 1) a < 0) :
    ρ ^ (2 * j) * |p a| < u * |q a| ∧ u * |q a| < ρ ^ (2 * j + 2) * |p a| := by
  have hρ0 : ρ ≠ 0 := by linarith
  have e : ρ ^ (2 * (j + 1)) = ρ ^ (2 * j) * ρ ^ 2 := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, zpow_add₀ hρ0]; norm_cast
  unfold hsg at h
  rw [e] at h
  set A := ρ ^ (2 * j)
  have hA : 0 < A := zpow_pos (by linarith) _
  have hρ2 : 1 < ρ ^ 2 := by nlinarith
  rw [show ρ ^ (2 * j + 2) = A * ρ ^ 2 by rw [zpow_add₀ hρ0]; norm_cast]
  rcases lt_trichotomy (p a) 0 with hp | hp | hp
  · -- `p < 0`: then `ρ² A p < u q < A p < 0`
    have h1 : u * q a < A * p a := by
      by_contra hc; push Not at hc
      have : 0 ≤ (u * q a - A * p a) * (u * q a - A * ρ ^ 2 * p a) := by
        apply mul_nonneg (by linarith)
        nlinarith [mul_pos hA (show 0 < -p a by linarith)]
      nlinarith
    have h2 : A * ρ ^ 2 * p a < u * q a := by
      by_contra hc; push Not at hc
      have : 0 ≤ (u * q a - A * p a) * (u * q a - A * ρ ^ 2 * p a) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith
    have hq : q a < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_pos hA (show 0 < -p a by linarith)]
    rw [abs_of_neg hp, abs_of_neg hq]
    constructor <;> nlinarith
  · rw [hp] at h; simp at h; nlinarith [sq_nonneg (u * q a)]
  · have h1 : A * p a < u * q a := by
      by_contra hc; push Not at hc
      have : 0 ≤ (u * q a - A * p a) * (u * q a - A * ρ ^ 2 * p a) := by
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        nlinarith [mul_pos hA hp]
      nlinarith
    have h2 : u * q a < A * ρ ^ 2 * p a := by
      by_contra hc; push Not at hc
      have : 0 ≤ (u * q a - A * p a) * (u * q a - A * ρ ^ 2 * p a) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hq : 0 < q a := by
      by_contra hc; push Not at hc; nlinarith [mul_pos hA hp]
    rw [abs_of_pos hp, abs_of_pos hq]
    constructor <;> nlinarith

lemma le_sqrt_of_sq_le' {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt h

variable {ρ u Mp Mq m : ℝ} {p q : Fin n → ℝ}

/-- The scale bound after a flip. -/
lemma scale_flip (hρ : 1 < ρ) (hu : 0 < u) (hMp : 0 < Mp) (hMq : 0 < Mq)
    (hp : ∀ a, |p a| ≤ Mp) (hq : ∀ a, |q a| ≤ Mq) (hp0 : ∀ a, p a ≠ 0)
    (hmp : ∀ a, Mp / |p a| ≤ m) (hmq : ∀ a, Mq / |q a| ≤ m) {j : ℤ} {a : Fin n}
    (h1 : ρ ^ (2 * j) * |p a| < u * |q a|) (h2 : u * |q a| < ρ ^ (2 * j + 2) * |p a|) :
    u * ρ ^ (-j) * Mq + ρ ^ j * Mp ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by
  have hρ0 : 0 < ρ := by linarith
  set t := ρ ^ j with ht
  have ht0 : 0 < t := zpow_pos hρ0 j
  rw [zpow_two_mul'] at h1
  rw [zpow_two_mul_add_two hρ0.ne'] at h2
  rw [_root_.zpow_neg]; rw [← ht] at h1 h2 ⊢
  have hpa : 0 < |p a| := abs_pos.2 (hp0 a)
  have hqa : 0 < |q a| := by
    by_contra hc; push Not at hc
    have : |q a| = 0 := le_antisymm hc (abs_nonneg _)
    rw [this, mul_zero] at h1; nlinarith [sq_nonneg t]
  have hm0 : 0 ≤ m := (div_nonneg hMp.le hpa.le).trans (hmp a)
  have hmp' : Mp ≤ m * |p a| := by have := hmp a; rwa [div_le_iff₀ hpa] at this
  have hmq' : Mq ≤ m * |q a| := by have := hmq a; rwa [div_le_iff₀ hqa] at this
  have hG : Real.sqrt (u * Mp * Mq) * Real.sqrt m = Real.sqrt (u * Mp * Mq * m) :=
    (Real.sqrt_mul (by positivity) m).symm
  -- `t M_p ≤ √(u M_p M_q m)`
  have hA : t * Mp ≤ Real.sqrt (u * Mp * Mq * m) := by
    apply le_sqrt_of_sq_le' (by positivity)
    have e1 : (t * Mp) ^ 2 * |p a| = t ^ 2 * |p a| * Mp ^ 2 := by ring
    have e2 : t ^ 2 * |p a| * Mp ^ 2 ≤ u * |q a| * Mp ^ 2 :=
      mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
    have e3 : u * |q a| * Mp ^ 2 ≤ u * Mq * Mp * (m * |p a|) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hq a) hu.le) hmp' hMp.le (by positivity)
      nlinarith
    have e4 : (t * Mp) ^ 2 * |p a| ≤ u * Mp * Mq * m * |p a| := by nlinarith
    exact le_of_mul_le_mul_right e4 hpa
  -- `u t⁻¹ M_q ≤ ρ √(u M_p M_q m)`
  have hB : u * t⁻¹ * Mq ≤ ρ * Real.sqrt (u * Mp * Mq * m) := by
    rw [show ρ * Real.sqrt (u * Mp * Mq * m) = Real.sqrt (ρ ^ 2 * (u * Mp * Mq * m)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le]]
    apply le_sqrt_of_sq_le' (by positivity)
    have e0 : (u * t⁻¹ * Mq) ^ 2 * t ^ 2 = u ^ 2 * Mq ^ 2 := by field_simp
    have e2 : u ^ 2 * Mq ^ 2 * |q a| ≤ u * Mq ^ 2 * (t ^ 2 * ρ ^ 2 * |p a|) := by
      have := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ u * Mq ^ 2 by positivity)
      nlinarith
    have e3 : u * Mq ^ 2 * (t ^ 2 * ρ ^ 2 * |p a|) ≤
        ρ ^ 2 * (u * Mp * Mq * m) * |q a| * t ^ 2 := by
      have h4 := mul_le_mul (hp a) hmq' hMq.le hMp.le
      have h5 : 0 ≤ u * Mq * t ^ 2 * ρ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    have e4 : (u * t⁻¹ * Mq) ^ 2 * t ^ 2 * |q a| ≤ ρ ^ 2 * (u * Mp * Mq * m) * |q a| * t ^ 2 := by
      rw [e0]; linarith
    have e5 : (u * t⁻¹ * Mq) ^ 2 * (t ^ 2 * |q a|) ≤ ρ ^ 2 * (u * Mp * Mq * m) * (t ^ 2 * |q a|) := by
      nlinarith
    exact le_of_mul_le_mul_right e5 (by positivity)
  rw [mul_assoc (2 * ρ), hG]
  have hS := Real.sqrt_nonneg (u * Mp * Mq * m)
  nlinarith

/-- The scale bound at a balance index. -/
lemma scale_bal (hρ : 1 < ρ) (hu : 0 < u) (hMp : 0 < Mp) (hMq : 0 < Mq) (hm1 : 1 ≤ m) {j : ℤ}
    (hb1 : ρ ^ (2 * j) * Mp ≤ u * Mq) (hb2 : u * Mq < ρ ^ (2 * j + 2) * Mp) :
    u * ρ ^ (-j) * Mq + ρ ^ j * Mp ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by
  have hρ0 : 0 < ρ := by linarith
  set t := ρ ^ j with ht
  have ht0 : 0 < t := zpow_pos hρ0 j
  rw [zpow_two_mul'] at hb1
  rw [zpow_two_mul_add_two hρ0.ne'] at hb2
  rw [_root_.zpow_neg]; rw [← ht] at hb1 hb2 ⊢
  have hA : t * Mp ≤ Real.sqrt (u * Mp * Mq) := by
    apply le_sqrt_of_sq_le' (by positivity)
    nlinarith
  have hB : u * t⁻¹ * Mq ≤ ρ * Real.sqrt (u * Mp * Mq) := by
    rw [show ρ * Real.sqrt (u * Mp * Mq) = Real.sqrt (ρ ^ 2 * (u * Mp * Mq)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le]]
    apply le_sqrt_of_sq_le' (by positivity)
    have e0 : (u * t⁻¹ * Mq) ^ 2 * t ^ 2 = u ^ 2 * Mq ^ 2 := by field_simp
    have e1 : u ^ 2 * Mq ^ 2 ≤ ρ ^ 2 * (u * Mp * Mq) * t ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_left hb2 (show 0 < u * Mq by positivity)]
    exact le_of_mul_le_mul_right (by rw [e0]; exact e1) (by positivity)
  have hsm : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
  have hS := Real.sqrt_nonneg (u * Mp * Mq)
  calc u * t⁻¹ * Mq + t * Mp ≤ ρ * Real.sqrt (u * Mp * Mq) + Real.sqrt (u * Mp * Mq) := by linarith
    _ ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) := by nlinarith
    _ ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by
      have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) by positivity)
      linarith

/-- **The window, nonnegative direction.** -/
lemma window_pos (hρ : 1 < ρ) (hu : 0 < u) (hMp : 0 < Mp) (hMq : 0 < Mq)
    (hp : ∀ a, |p a| ≤ Mp) (hq : ∀ a, |q a| ≤ Mq) (hp0 : ∀ a, p a ≠ 0) (hm1 : 1 ≤ m)
    (hmp : ∀ a, Mp / |p a| ≤ m) (hmq : ∀ a, Mq / |q a| ≤ m)
    (hnz : ∀ j a, hsg ρ u p q j a ≠ 0) (jb : ℕ)
    (hb1 : ρ ^ (2 * (jb : ℤ)) * Mp ≤ u * Mq) (hb2 : u * Mq < ρ ^ (2 * (jb : ℤ) + 2) * Mp) :
    ∃ j : ℤ, (∀ a, 0 < hsg ρ u p q j a ↔ 0 < hsg ρ u p q 0 a) ∧
      u * ρ ^ (-j) * Mq + ρ ^ j * Mp ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by
  by_cases hall : ∀ a, 0 < hsg ρ u p q jb a ↔ 0 < hsg ρ u p q 0 a
  · exact ⟨jb, hall, scale_bal hρ hu hMp hMq hm1 hb1 hb2⟩
  -- the first index at which the pattern changes
  have hex : ∃ i : ℕ, ¬ ∀ a, (0 < hsg ρ u p q i a ↔ 0 < hsg ρ u p q 0 a) := ⟨jb, hall⟩
  classical
  set i0 := Nat.find hex
  have hi0 : ¬ ∀ a, (0 < hsg ρ u p q i0 a ↔ 0 < hsg ρ u p q 0 a) := Nat.find_spec hex
  have hi0pos : i0 ≠ 0 := by
    intro h; apply hi0; rw [h]; intro a; exact Iff.rfl
  obtain ⟨j1, hj1⟩ : ∃ j1, i0 = j1 + 1 := ⟨i0 - 1, by omega⟩
  have hprev : ∀ a, (0 < hsg ρ u p q j1 a ↔ 0 < hsg ρ u p q 0 a) :=
    not_not.1 (Nat.find_min hex (show j1 < i0 by omega))
  obtain ⟨a, ha⟩ := not_forall.1 hi0
  have hflip : hsg ρ u p q j1 a * hsg ρ u p q ((j1 : ℤ) + 1) a < 0 := by
    have e : ((i0 : ℕ) : ℤ) = (j1 : ℤ) + 1 := by rw [hj1]; push_cast; ring
    have ha' : ¬ (0 < hsg ρ u p q ((j1 : ℤ) + 1) a ↔ 0 < hsg ρ u p q j1 a) := by
      rw [← e]; intro hiff; exact ha (hiff.trans (hprev a))
    have h1 := hnz j1 a
    have h2 := hnz ((j1 : ℤ) + 1) a
    rcases lt_or_gt_of_ne h1 with c1 | c1 <;> rcases lt_or_gt_of_ne h2 with c2 | c2
    · exact absurd (iff_of_false (by linarith) (by linarith)) ha'
    · exact mul_neg_of_neg_of_pos c1 c2
    · exact mul_neg_of_pos_of_neg c1 c2
    · exact absurd (iff_of_true c2 c1) ha'
  obtain ⟨hb1', hb2'⟩ := flip_bracket hρ hu hflip
  exact ⟨j1, hprev, scale_flip hρ hu hMp hMq hp hq hp0 hmp hmq hb1' hb2'⟩

/-- `h_a(-j)` in terms of the data `(q, p, u⁻¹)`. -/
lemma hsg_neg {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (p q : Fin n → ℝ) (j : ℤ) (a : Fin n) :
    hsg ρ u p q (-j) a = -(u * ρ ^ (-(2 * j))) * hsg ρ u⁻¹ q p j a := by
  unfold hsg
  have h1 : ρ ^ (-(2 * j)) * ρ ^ (2 * j) = 1 := by
    rw [← zpow_add₀ hρ.ne']; simp
  rw [show 2 * -j = -(2 * j) by ring]
  have hu' : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
  linear_combination (-(u * q a)) * h1 + (ρ ^ (-(2 * j)) * p a) * hu'

/-- **The window.** There is a shift `j` with the sign pattern of `j = 0` and a balanced scale. -/
lemma window_choice (hρ : 1 < ρ) (hu : 0 < u) (hMp : 0 < Mp) (hMq : 0 < Mq)
    (hp : ∀ a, |p a| ≤ Mp) (hq : ∀ a, |q a| ≤ Mq) (hp0 : ∀ a, p a ≠ 0) (hq0 : ∀ a, q a ≠ 0)
    (hm1 : 1 ≤ m) (hmp : ∀ a, Mp / |p a| ≤ m) (hmq : ∀ a, Mq / |q a| ≤ m)
    (hnz : ∀ j a, hsg ρ u p q j a ≠ 0) :
    ∃ j : ℤ, (∀ a, 0 < hsg ρ u p q j a ↔ 0 < hsg ρ u p q 0 a) ∧
      u * ρ ^ (-j) * Mq + ρ ^ j * Mp ≤ 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 1 < ρ ^ 2 := by nlinarith
  have e : ∀ k : ℤ, (ρ ^ 2) ^ k = ρ ^ (2 * k) := fun k => by rw [_root_.zpow_mul]; norm_cast
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (div_pos (mul_pos hu hMq) hMp) hρ2
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨jb, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine window_pos hρ hu hMp hMq hp hq hp0 hm1 hmp hmq hnz jb ?_ ?_
    · rw [← e]; exact (le_div_iff₀ hMp).1 hk1
    · rw [show 2 * (jb : ℤ) + 2 = 2 * ((jb : ℤ) + 1) by ring, ← e]; exact (div_lt_iff₀ hMp).1 hk2
  -- the other direction: the data `(q, p, u⁻¹)`
  have hu' : 0 < u⁻¹ := inv_pos.2 hu
  obtain ⟨k', hk1', hk2'⟩ := exists_mem_Ico_zpow (div_pos (mul_pos hu' hMp) hMq) hρ2
  have hk' : 0 ≤ k' := by
    by_contra hc; push Not at hc
    have h1 : (ρ ^ 2) ^ (k' + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hρ2.le (by omega)
    have h2 : (ρ ^ 2) ^ (k + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hρ2.le (by omega)
    have hxx : u * Mq / Mp * (u⁻¹ * Mp / Mq) = 1 := by field_simp
    have hx1 : u * Mq / Mp < 1 := lt_of_lt_of_le hk2 h2
    have hx2 : u⁻¹ * Mp / Mq < 1 := lt_of_lt_of_le hk2' h1
    have hx0 : 0 < u⁻¹ * Mp / Mq := by positivity
    nlinarith
  obtain ⟨jb, rfl⟩ := Int.eq_ofNat_of_zero_le hk'
  have hfac : ∀ j : ℤ, 0 < u * ρ ^ (-(2 * j)) := fun j => mul_pos hu (zpow_pos hρ0 _)
  have hnz' : ∀ j a, hsg ρ u⁻¹ q p j a ≠ 0 := by
    intro j a h0
    apply hnz (-j) a
    rw [hsg_neg hρ0 hu, h0, mul_zero]
  obtain ⟨j', hpat', hE'⟩ := window_pos hρ hu' hMq hMp hq hp hq0 hm1 hmq hmp hnz' jb
    (by rw [← e]; exact (le_div_iff₀ hMq).1 hk1')
    (by rw [show 2 * (jb : ℤ) + 2 = 2 * ((jb : ℤ) + 1) by ring, ← e]; exact (div_lt_iff₀ hMq).1 hk2')
  refine ⟨-j', fun a => ?_, ?_⟩
  · have h0 : hsg ρ u p q 0 a = -(u * ρ ^ (-(2 * (0 : ℤ)))) * hsg ρ u⁻¹ q p 0 a := by
      rw [← hsg_neg hρ0 hu]; simp
    rw [hsg_neg hρ0 hu, h0]
    have hneg : ∀ (c x : ℝ), 0 < c → (0 < -c * x ↔ x < 0) := fun c x hc => by
      constructor
      · intro h; by_contra h'; push Not at h'; nlinarith
      · intro h; nlinarith
    rw [hneg _ _ (hfac j'), hneg _ _ (hfac 0)]
    have h1 := hnz' j' a
    have h2 := hnz' 0 a
    constructor
    · intro h; by_contra h'; push Not at h'
      exact absurd ((hpat' a).2 (lt_of_le_of_ne h' (Ne.symm h2))) (not_lt.2 h.le)
    · intro h; by_contra h'; push Not at h'
      exact absurd ((hpat' a).1 (lt_of_le_of_ne h' (Ne.symm h1))) (not_lt.2 h.le)
  · have hs : u * Real.sqrt (u⁻¹ * Mq * Mp) = Real.sqrt (u * Mp * Mq) := by
      rw [show u * Real.sqrt (u⁻¹ * Mq * Mp) = Real.sqrt (u ^ 2) * Real.sqrt (u⁻¹ * Mq * Mp) by
        rw [Real.sqrt_sq hu.le], ← Real.sqrt_mul (sq_nonneg u)]
      congr 1; field_simp
    have hE2 := mul_le_mul_of_nonneg_left hE' hu.le
    rw [neg_neg]
    calc u * ρ ^ j' * Mq + ρ ^ (-j') * Mp
        = u * (u⁻¹ * ρ ^ (-j') * Mp + ρ ^ j' * Mq) := by field_simp; ring
      _ ≤ u * (2 * ρ * Real.sqrt (u⁻¹ * Mq * Mp) * Real.sqrt m) := hE2
      _ = 2 * ρ * (u * Real.sqrt (u⁻¹ * Mq * Mp)) * Real.sqrt m := by ring
      _ = 2 * ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m := by rw [hs]

end Window

/-! ### The fundamental chamber of an axis quiver -/

section Axis

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {u h : ℝ}

include hskew in
/-- Real roots near the axis: coordinates, sign and a lower bound for `|φ_u|`. -/
lemma axis_root (hh : 0 < h) (hpos : ∀ k, h ≤ ev (phiU sd u) (simple k)) {y : Vec n}
    (hy : IsRealRoot (cartan B) y) :
    (∀ i, (|y i| : ℝ) ≤ |ev (phiU sd u) y| / h) ∧ (Nonneg y ↔ 0 < ev (phiU sd u) y) ∧
      h ≤ |ev (phiU sd u) y| := by
  have hφ : ∀ v, h ≤ phiU sd u v := fun v => by have := hpos v; rwa [ev_simple] at this
  have hφ0 : ∀ v, 0 < phiU sd u v := fun v => hh.trans_le (hφ v)
  have hsc := realRoot_nonneg_or_nonpos B hskew hy
  have hne := realRoot_ne_zero hskew hy
  have hcoord : ∀ i, (|y i| : ℝ) ≤ |ev (phiU sd u) y| / h := abs_coord_le hh hφ hsc
  refine ⟨hcoord, ?_, ?_⟩
  · rcases hsc with hn | hn
    · exact ⟨fun _ => ev_pos_of_nonneg hφ0 hn hne, fun _ => hn⟩
    · have hneg : Nonneg (-y) := fun i => by simpa using hn i
      have h1 := ev_pos_of_nonneg hφ0 hneg (neg_ne_zero.2 hne)
      rw [ev_neg] at h1
      constructor
      · intro hn'
        exact absurd (funext fun i => le_antisymm (hn i) (hn' i)) hne
      · intro h2; linarith
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have h1 : (1 : ℝ) ≤ |(y i : ℝ)| := by
      have : (1 : ℤ) ≤ |y i| := Int.one_le_abs hi
      rw [← Int.cast_abs]; exact_mod_cast this
    have h2 := hcoord i
    rw [le_div_iff₀ hh] at h2
    nlinarith

include hskew hup in
/-- `p` and `q` do not vanish on real roots of an axis quiver. -/
lemma axis_nonvanishing (hu : 0 < u) (hh : 0 < h) (hpos : ∀ k, h ≤ ev (phiU sd u) (simple k))
    {y : Vec n} (hy : IsRealRoot (cartan B) y) :
    ev (pF sd) y ≠ 0 ∧ ev (qF sd) y ≠ 0 := by
  have hcart : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
  have hroot : ∀ m : ℤ, IsRealRoot (cartan B) (coxPow (companion_isUnitri B) m *ᵥ y) := by
    intro m
    have := isW_coxPow (companion_isUnitri B) m
    rw [← hcart] at this
    exact this.isRealRoot hy
  have hlow : ∀ m : ℤ, h ≤ |ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y)| :=
    fun m => (axis_root hskew sd hh hpos (hroot m)).2.2
  have hval : ∀ m : ℤ, ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y) =
      u * (sd.ρ ^ (-m) * ev (qF sd) y) - sd.ρ ^ m * ev (pF sd) y := by
    intro m; rw [ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup]
  have hy0 : ev (phiU sd u) y ≠ 0 := by
    have := (axis_root hskew sd hh hpos hy).2.2
    intro h0; rw [h0, abs_zero] at this; linarith
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hinv : sd.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hpowinv : ∀ N : ℕ, sd.ρ ^ (-(N : ℤ)) = sd.ρ⁻¹ ^ N := fun N => by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  constructor
  · intro hp
    have hq : ev (qF sd) y ≠ 0 := by
      intro hq; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hqa : 0 < |ev (qF sd) y| := abs_pos.2 hq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hh (mul_pos hu hqa)) hinv
    have h1 := hlow N
    rw [hval, hp, mul_zero, sub_zero] at h1
    have e : |u * (sd.ρ ^ (-(N : ℤ)) * ev (qF sd) y)| = sd.ρ⁻¹ ^ N * (u * |ev (qF sd) y|) := by
      rw [hpowinv, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos (inv_pos.2 hρ0) N)]; ring
    rw [e] at h1
    rw [lt_div_iff₀ (mul_pos hu hqa)] at hN
    linarith
  · intro hq
    have hp : ev (pF sd) y ≠ 0 := by
      intro hp; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hpa : 0 < |ev (pF sd) y| := abs_pos.2 hp
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hh hpa) hinv
    have h1 := hlow (-(N : ℤ))
    rw [hval, hq, mul_zero, mul_zero, zero_sub, abs_neg, abs_mul, hpowinv,
      abs_of_pos (pow_pos (inv_pos.2 hρ0) N)] at h1
    rw [lt_div_iff₀ hpa] at hN
    linarith

end Axis

/-! ### The bound -/

/-- `c_U = s_{e_1} ⋯ s_{e_n}` for the form `U + Uᵀ`, as a real matrix. -/
noncomputable def coxR (U : Mat n) : Matrix (Fin n) (Fin n) ℝ := toReal (reflProd (U + Uᵀ) simple)

/-- `|(Uᵀ adj(ρ - c_U))_{ba}|`, which equals `|χ'(ρ)| |ℓ⁺(x_a)| |ℓ⁻(x_b)| / |ℓ⁺(y⁺)|`. -/
noncomputable def adjW (U : Mat n) (ρ : ℝ) (a b : Fin n) : ℝ :=
  |∑ i, toReal U i b * adjugate (scalar (Fin n) ρ - coxR U) i a|

/-- **The bound `X(Q, U)`** of `writeup/simple-decidability.tex` (Definition 3.3), in a form that
needs no choice of eigenvectors: with `W_{ab} = adjW U ρ a b`, `W = max W_{ab}`, row and column
maxima `r_a`, `c_b`, `m = max_a max(W / c_a, W / r_a)`, `h = min_k φ_u(e_k)`,
`G = √(u |γ| W / |χ'(ρ)|)` and `Λ = ρ √m`, it is `2 G Λ / h`. -/
noncomputable def XQU {B : Mat n} (sd : SpectralData B) (u : ℝ) (U : Mat n) : ℝ :=
  let h := ⨅ k, ev (phiU sd u) (simple k)
  let W := ⨆ a, ⨆ b, adjW U sd.ρ a b
  let m := ⨆ a, max (W / ⨆ b, adjW U sd.ρ b a) (W / ⨆ b, adjW U sd.ρ a b)
  let d := |eval sd.ρ (derivative (coxR U).charpoly)|
  2 * Real.sqrt (u * |ellP sd ⬝ᵥ sd.yp| * W / d) * (sd.ρ * Real.sqrt m) / h

end QuiverMutation

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### Shifted certificates -/

/-- **Shifted certificates.** Let `x` be vectors whose Euler Gram matrix for `Q₁` is the companion
of `B'` in the order `σ`, with the Speyer--Thomas sign conditions. If `Φ^j x` has the sign pattern
of `x`, then `Φ^j x` (in some order) is a certificate for `B'` with acyclic quiver `Q₁`. -/
theorem shift_cert {Q1 B' : Mat n} (hQskew : IsSkew Q1) (hQup : UpperLabelled Q1)
    (hskew' : IsSkew B') (σ : Equiv.Perm (Fin n)) (x : Fin n → Vec n)
    (hgram : (colMat x)ᵀ * companion Q1 * colMat x = companionAt B' σ)
    (hst0 : StOk (companionAt B' σ) (fun a => if Nonneg (x a) then 1 else -1))
    (hx : ∀ a, IsRealRoot (cartan Q1) (x a)) (j : ℤ)
    (hpat : ∀ a, Nonneg (coxPow (companion_isUnitri Q1) j *ᵥ x a) ↔ Nonneg (x a)) :
    ∃ c : Certificate n, c.Valid B' ∧ c.B0 = Q1 ∧
      ∀ a, ∃ b, c.r a = coxPow (companion_isUnitri Q1) j *ᵥ x b := by
  set L := colMat x
  set U := companionAt B' σ
  have hUunit : IsUnitri U := companion_isUnitri _
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcox : coxeter Q1 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri Q1) hUunit hgram
    rwa [coxeter, cartan_eq_companion_add hQskew hQup]
  have hLx : ∀ a, L *ᵥ simple a = x a := fun a => colMat_mulVec_simple x a
  set B'' := relabel σ B'
  have hV := companion_isUnitri Q1
  have hLi_int : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLi_int' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  set P := L⁻¹ with hPdef
  set γ : Fin n → Vec n := fun a => P *ᵥ simple a
  have hcolP : colMat (γ ∘ (Equiv.refl (Fin n))) = P := colMat_cols P
  have hGram : Pᵀ * U * P = companion Q1 := by
    rw [← hgram]
    calc (L⁻¹)ᵀ * (Lᵀ * companion Q1 * L) * L⁻¹ = (L * L⁻¹)ᵀ * companion Q1 * (L * L⁻¹) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = companion Q1 := by rw [hLi_int]; simp
  have hGram' : (colMat (γ ∘ (Equiv.refl (Fin n))))ᵀ * companionAt B' σ *
      colMat (γ ∘ (Equiv.refl (Fin n))) = companion Q1 := by rw [hcolP]; exact hGram
  have hQ0 : quiverOfGram ((colMat (γ ∘ (Equiv.refl (Fin n))))ᵀ * companionAt B' σ *
      colMat (γ ∘ (Equiv.refl (Fin n)))) = Q1 := by rw [hGram', quiverOfGram_companion hQskew]
  set r : Fin n → Vec n := fun a => coxPow hV j *ᵥ x a
  have hcart : cartan Q1 = companion Q1 + (companion Q1)ᵀ := cartan_eq_companion_add hQskew hQup
  have hrr : ∀ a, IsRealRoot (cartan Q1) (r a) := by
    intro a
    have := isW_coxPow hV j
    rw [← hcart] at this
    exact this.isRealRoot (hx a)
  have hconj := coxPow_conj (companion_isUnitri B'') hV (L := L) (by
    rw [coxPow_one', coxPow_one_eq hQskew hQup]; exact hcox.symm) j
  have hPe : P * (coxPow hV j * L) = coxPow (companion_isUnitri (relabel σ B')) j := by
    rw [← hconj, ← Matrix.mul_assoc, hLi_int', Matrix.one_mul]
  have hr : ∀ a, colMat (γ ∘ (Equiv.refl (Fin n))) *ᵥ r a =
      (1 : ℤ) • (coxPow (companion_isUnitri (relabel σ B')) j *ᵥ simple a) := by
    intro a
    rw [hcolP, one_smul]
    show P *ᵥ (coxPow hV j *ᵥ x a) = _
    rw [← hLx, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hPe]
  have hst : StOk (companionAt B' σ) (fun a => if Nonneg (r a) then 1 else -1) := by
    have e : (fun a => if Nonneg (r a) then (1 : ℤ) else -1) =
        fun a => if Nonneg (x a) then 1 else -1 := by
      funext a; simp only [r]; rw [if_congr (hpat a) rfl rfl]
    rw [e]; exact hst0
  obtain ⟨τ, hvalid⟩ := theoremA_core hskew' σ (Equiv.refl (Fin n))
    (by rw [hGram']; exact hV)
    (by rw [hGram']; intro a b hab; simp only [companion, if_neg hab.ne, if_pos hab]
        linarith [hQup a b hab]) j 1 (Or.inl rfl) r hr
    (fun a => realRoot_ne_zero hQskew (hrr a))
    (fun a => realRoot_nonneg_or_nonpos _ hQskew (hrr a)) hst (by rw [hQ0]; exact hrr)
  exact ⟨_, hvalid, hQ0, fun a => ⟨τ a, rfl⟩⟩

end QuiverMutation

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-- `h_a(j) = ρ^j φ_u(Φ^j x)` in the notation of the window lemmas. -/
lemma hsg_eq_phi {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (u : ℝ) (x : Fin n → Vec n) (j : ℤ) (a : Fin n) :
    hsg sd.ρ u (fun a => ev (pF sd) (x a)) (fun a => ev (qF sd) (x a)) j a =
      sd.ρ ^ j * ev (phiU sd u) (coxPow (companion_isUnitri B) j *ᵥ x a) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup]
  unfold hsg
  have h1 : sd.ρ ^ j * sd.ρ ^ (-j) = 1 := by rw [← zpow_add₀ hρ]; simp
  have h2 : sd.ρ ^ (2 * j) = sd.ρ ^ j * sd.ρ ^ j := by rw [zpow_two_mul']; ring
  rw [h2]
  linear_combination (-(u * ev (qF sd) (x a))) * h1

/-- The eigen-data of `c_U` at a simple eigenvalue `ρ` that bound `XQU` (`SimpleComputable.lean`):
eigenvectors `y`, `ℓ` with `ℓ·y ≠ 0` and nonvanishing products `ℓ_a (yᵀU)_b`. -/
def EigOK (U : Mat n) (ρ : ℝ) : Prop :=
  (coxR U).charpoly.rootMultiplicity ρ = 1 ∧ ∃ y ℓ : Fin n → ℝ, coxR U *ᵥ y = ρ • y ∧
    (coxR U)ᵀ *ᵥ ℓ = ρ • ℓ ∧ ℓ ⬝ᵥ y ≠ 0 ∧ ∀ a b, ℓ a * (y ᵥ* toReal U) b ≠ 0

/-- **Proposition 5.8 of `writeup/simple-decidability.tex`: small certificates at an axis
quiver.** If `φ_u` is positive on the simple roots of the connected wild quiver `Q₁`, every quiver
`B'` in its mutation class has a certificate with acyclic quiver `Q₁` and rows bounded by
`XQU sd₁ u (companionAt B' σ)` for some order `σ`. -/
theorem small_cert_axis {B' Q1 : Mat n} (hQskew : IsSkew Q1) (hQup : UpperLabelled Q1)
    (hQconn : IsConnected Q1) (hQwild : IsWild Q1) (sd1 : SpectralData Q1) {u : ℝ} (hu : 0 < u)
    (hpos : ∀ k, 0 < ev (phiU sd1 u) (simple k)) (hmutQ : MutEquiv Q1 B') (hskew' : IsSkew B')
    {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) :
    ∃ σ : Equiv.Perm (Fin n), ∃ c : Certificate n, c.Valid B' ∧ c.B0 = Q1 ∧
      (∀ i j, |Q1 i j| ≤ (wT n β : ℤ)) ∧ EigOK (companionAt B' σ) sd1.ρ ∧
      ∀ a i, (|c.r a i| : ℝ) ≤ XQU sd1 u (companionAt B' σ) := by
  have hn : 0 < n := pos_of_spectralData sd1
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i0⟩ : Nonempty (Fin n) := inferInstance
  have hρ1 := sd1.one_lt
  have hρ0 : 0 < sd1.ρ := by linarith
  -- the frame of a seed with exchange matrix `B'`
  obtain ⟨ks1, π1, hks1⟩ := hmutQ
  have htB : (seedOf Q1 ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, -, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf Q1 ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set x : Fin n → Vec n := fun a => (seedOf Q1 ks1).cvec (σ0 a)
  set L := colMat x
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion Q1 * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter Q1 * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter Q1).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  set B'' := relabel σ B'
  have hβ'' : ∀ i j, |B'' i j| ≤ β := fun i j => hβ _ _
  set c := reflProd (U + Uᵀ) simple with hcdef
  -- the weights of `Q₁`
  have hT : ∀ i j, |Q1 i j| ≤ (wT n β : ℤ) := by
    have htr : trace c ≤ n * (1 + β) ^ n := by
      simp only [Matrix.trace, Matrix.diag]
      calc ∑ i, c i i ≤ ∑ i, |c i i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => cox_abs_le hβ'' i i
        _ = n * (1 + β) ^ n := by simp
    have hsum := sum_sq_le_trace hQskew hQup
    rw [← trace_eq_of_charpoly_eq hcharp] at hsum
    exact weights_le hQskew (by unfold wT; push_cast; linarith)
  -- the `c`-vectors, their signs and their Perron values
  have hx : ∀ a, IsRealRoot (cartan Q1) (x a) := hroot0
  have hst : StOk (companionAt B' σ) (fun a => if Nonneg (x a) then 1 else -1) := by
    have := hst0; rwa [hU] at this
  have hLx : ∀ a, L *ᵥ simple a = x a := fun a => colMat_mulVec_simple x a
  set pA : Fin n → ℝ := fun a => ev (ellP sd1) (x a)
  set mA : Fin n → ℝ := fun a => ev (ellM sd1) (x a)
  set pv : Fin n → ℝ := fun a => ev (pF sd1) (x a)
  set qv : Fin n → ℝ := fun a => ev (qF sd1) (x a)
  have hpv : ∀ a, pv a = -pA a := fun a => by simp only [pv, pA, pF, ev_neg_fun]
  have hqv : ∀ a, qv a = -mA a := fun a => by simp only [qv, mA, qF, ev_neg_fun]
  -- `h = min_k φ_u(e_k)`
  set hmin := ⨅ k, ev (phiU sd1 u) (simple k) with hhmin
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ
    (fun k => ev (phiU sd1 u) (simple k)) ⟨i0, Finset.mem_univ _⟩
  have hbddB : BddBelow (Set.range fun k => ev (phiU sd1 u) (simple k)) :=
    (Set.finite_range _).bddBelow
  have hhk : ∀ k, hmin ≤ ev (phiU sd1 u) (simple k) := fun k => ciInf_le hbddB k
  have hh : 0 < hmin := by
    have : hmin = ev (phiU sd1 u) (simple k0) :=
      le_antisymm (hhk k0) (le_ciInf fun k => hk0 k (Finset.mem_univ _))
    rw [this]; exact hpos k0
  have hnv : ∀ a, pv a ≠ 0 ∧ qv a ≠ 0 := fun a =>
    axis_nonvanishing hQskew hQup sd1 hu hh hhk (hx a)
  have hpA0 : ∀ a, pA a ≠ 0 := fun a h0 => (hnv a).1 (by rw [hpv, h0, neg_zero])
  have hmA0 : ∀ a, mA a ≠ 0 := fun a h0 => (hnv a).2 (by rw [hqv, h0, neg_zero])
  -- eigen-data in the order frame
  have hdetLR : IsUnit (toReal L).det := by
    rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetL.map _
  set Li := (toReal L)⁻¹
  have hLLi : toReal L * Li = 1 := mul_nonsing_inv _ hdetLR
  have hLiL : Li * toReal L = 1 := nonsing_inv_mul _ hdetLR
  have hLc : toReal L * toReal c = toReal (coxeter Q1) * toReal L := by
    rw [← toReal_mul, ← toReal_mul, hcox]
  set ℓ := ellP sd1 ᵥ* toReal L
  set y := Li *ᵥ sd1.yp
  have hℓv : ∀ v, ℓ ⬝ᵥ v = ellP sd1 ⬝ᵥ (toReal L *ᵥ v) := fun v => (dotProduct_mulVec _ _ _).symm
  have hLy : toReal L *ᵥ y = sd1.yp := by rw [mulVec_mulVec, hLLi, one_mulVec]
  have hy : toReal c *ᵥ y = sd1.ρ • y := by
    have e : toReal c = Li * toReal (coxeter Q1) * toReal L := by
      calc toReal c = Li * (toReal L * toReal c) := by
            rw [← Matrix.mul_assoc, hLiL, Matrix.one_mul]
        _ = _ := by rw [hLc, Matrix.mul_assoc]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, hLy, sd1.yp_eig, mulVec_smul]
  have hℓ : (toReal c)ᵀ *ᵥ ℓ = sd1.ρ • ℓ := by
    apply transpose_mulVec_eq_of_left
    intro v
    rw [hℓv, hℓv, mulVec_mulVec, hLc, ← mulVec_mulVec, ellP_coxeter hQskew hQup sd1]
  have hℓy : ℓ ⬝ᵥ y = ellP sd1 ⬝ᵥ sd1.yp := by rw [hℓv, hLy]
  have hℓy0 : ℓ ⬝ᵥ y ≠ 0 := by rw [hℓy]; exact ellP_yp_ne_zero hQskew hQup hQconn hQwild sd1
  have hy0 : y ≠ 0 := fun h => hℓy0 (by rw [h, dotProduct_zero])
  have hℓ0 : ℓ ≠ 0 := fun h => hℓy0 (by rw [h, zero_dotProduct])
  have hsimple : (toReal c).charpoly.rootMultiplicity sd1.ρ = 1 := by
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, hcharp,
      ← Matrix.charpoly_map]
    change (toReal (coxeter Q1)).charpoly.rootMultiplicity _ = 1
    rw [charpoly_toReal_coxeter]; exact sd1.simple
  have hvRs : ∀ a, vR (simple a : Vec n) = Pi.single a 1 := by
    intro a; ext i; simp [vR, simple, Pi.single_apply]
  have hℓa : ∀ a, ℓ a = pA a := by
    intro a
    have h1 : ℓ a = ℓ ⬝ᵥ Pi.single a 1 := by rw [dotProduct_single, mul_one]
    rw [h1, hℓv, ← hvRs, ← vR_mulVec, hLx]
    simp only [pA]; rw [ev_eq_dotProduct]
  have hyU : ∀ b, (y ᵥ* toReal U) b = mA b := by
    intro b
    have hUe : toReal U = (toReal L)ᵀ * toReal (companion Q1) * toReal L := by
      rw [← hgram, toReal_mul, toReal_mul, toReal_transpose]
    have h1 : (y ᵥ* toReal U) b = (y ᵥ* toReal U) ⬝ᵥ Pi.single b 1 := by
      rw [dotProduct_single, mul_one]
    rw [h1, ← dotProduct_mulVec, hUe, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hLy, ← hvRs, ← vR_mulVec, hLx, dotProduct_mulVec]
    simp only [mA]; rw [ev_eq_dotProduct]; rfl
  -- the adjugate weights are products of Perron values
  set d := |eval sd1.ρ (derivative (coxR U).charpoly)|
  set E := |ellP sd1 ⬝ᵥ sd1.yp|
  have hd : 0 < d := abs_pos.2 (eval_derivative_ne_zero_of_simple hsimple)
  have hE : 0 < E := abs_pos.2 (ellP_yp_ne_zero hQskew hQup hQconn hQwild sd1)
  have hW : ∀ a b, adjW U sd1.ρ a b = d / E * (|pA a| * |mA b|) := by
    intro a b
    have := weighted_adj_simple (toReal c) hsimple hy hy0 hℓ hℓ0 hℓy0 (toReal U) a b
    unfold adjW
    rw [show coxR U = toReal c from rfl, this, hyU, hℓa, hℓy, abs_mul, abs_mul, abs_div,
      show d = |eval sd1.ρ (derivative (toReal c).charpoly)| from rfl]
    ring
  -- the maxima
  obtain ⟨as, -, has⟩ := Finset.exists_max_image Finset.univ (fun a => |pA a|) ⟨i0, Finset.mem_univ _⟩
  obtain ⟨bs, -, hbs⟩ := Finset.exists_max_image Finset.univ (fun a => |mA a|) ⟨i0, Finset.mem_univ _⟩
  set Mp := |pA as|
  set Mq := |mA bs|
  have hMp : 0 < Mp := abs_pos.2 (hpA0 as)
  have hMq : 0 < Mq := abs_pos.2 (hmA0 bs)
  have hp : ∀ a, |pA a| ≤ Mp := fun a => has a (Finset.mem_univ _)
  have hm : ∀ a, |mA a| ≤ Mq := fun a => hbs a (Finset.mem_univ _)
  have hdE : 0 < d / E := div_pos hd hE
  have hrow : ∀ a, (⨆ b, adjW U sd1.ρ a b) = d / E * (|pA a| * Mq) := by
    intro a
    apply le_antisymm
    · exact ciSup_le fun b => by
        rw [hW]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm b) (abs_nonneg _)) hdE.le
    · rw [show d / E * (|pA a| * Mq) = adjW U sd1.ρ a bs by rw [hW]]
      exact le_ciSup (f := fun b => adjW U sd1.ρ a b) (Set.finite_range _).bddAbove bs
  have hcol : ∀ b, (⨆ a, adjW U sd1.ρ a b) = d / E * (Mp * |mA b|) := by
    intro b
    apply le_antisymm
    · exact ciSup_le fun a => by
        rw [hW]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hp a) (abs_nonneg _)) hdE.le
    · rw [show d / E * (Mp * |mA b|) = adjW U sd1.ρ as b by rw [hW]]
      exact le_ciSup (f := fun a => adjW U sd1.ρ a b) (Set.finite_range _).bddAbove as
  have hWmax : (⨆ a, ⨆ b, adjW U sd1.ρ a b) = d / E * (Mp * Mq) := by
    simp_rw [hrow]
    apply le_antisymm
    · exact ciSup_le fun a => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hp a) hMq.le) hdE.le
    · exact le_ciSup (f := fun a => d / E * (|pA a| * Mq)) (Set.finite_range _).bddAbove as
  set W := ⨆ a, ⨆ b, adjW U sd1.ρ a b
  have hratq : ∀ a, W / (⨆ b, adjW U sd1.ρ b a) = Mq / |mA a| := by
    intro a; rw [hWmax, hcol]; field_simp
  have hratp : ∀ a, W / (⨆ b, adjW U sd1.ρ a b) = Mp / |pA a| := by
    intro a; rw [hWmax, hrow]
    have := abs_pos.2 (hpA0 a)
    field_simp
  set m := ⨆ a, max (W / ⨆ b, adjW U sd1.ρ b a) (W / ⨆ b, adjW U sd1.ρ a b)
  have hmle : ∀ a, max (Mq / |mA a|) (Mp / |pA a|) ≤ m := by
    intro a
    rw [← hratq, ← hratp]
    exact le_ciSup (f := fun a => max (W / ⨆ b, adjW U sd1.ρ b a) (W / ⨆ b, adjW U sd1.ρ a b))
      (Set.finite_range _).bddAbove a
  have hmp : ∀ a, Mp / |pv a| ≤ m := fun a => by
    rw [hpv, abs_neg]; exact (le_max_right _ _).trans (hmle a)
  have hmq : ∀ a, Mq / |qv a| ≤ m := fun a => by
    rw [hqv, abs_neg]; exact (le_max_left _ _).trans (hmle a)
  have hm1 : 1 ≤ m := by
    have := hmp as
    rwa [hpv, abs_neg, div_self hMp.ne'] at this
  have hXQU : XQU sd1 u U = 2 * Real.sqrt (u * Mp * Mq) * (sd1.ρ * Real.sqrt m) / hmin := by
    have e : u * E * W / d = u * Mp * Mq := by rw [hWmax]; field_simp
    show 2 * Real.sqrt (u * E * W / d) * (sd1.ρ * Real.sqrt m) / hmin = _
    rw [e]
  -- the window
  have hnz : ∀ j a, hsg sd1.ρ u pv qv j a ≠ 0 := by
    intro j a
    rw [hsg_eq_phi hQskew hQup sd1 u x j a]
    have hroot : IsRealRoot (cartan Q1) (coxPow (companion_isUnitri Q1) j *ᵥ x a) := by
      have := isW_coxPow (companion_isUnitri Q1) j
      rw [← cartan_eq_companion_add hQskew hQup] at this
      exact this.isRealRoot (hx a)
    have h1 := (axis_root hQskew sd1 hh hhk hroot).2.2
    have h2 : ev (phiU sd1 u) (coxPow (companion_isUnitri Q1) j *ᵥ x a) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h1; linarith
    exact mul_ne_zero (zpow_pos hρ0 j).ne' h2
  obtain ⟨j, hpat0, hbound⟩ := window_choice hρ1 hu hMp hMq
    (fun a => by rw [hpv, abs_neg]; exact hp a) (fun a => by rw [hqv, abs_neg]; exact hm a)
    (fun a => (hnv a).1) (fun a => (hnv a).2) hm1 hmp hmq hnz
  have hrootj : ∀ a, IsRealRoot (cartan Q1) (coxPow (companion_isUnitri Q1) j *ᵥ x a) := by
    intro a
    have := isW_coxPow (companion_isUnitri Q1) j
    rw [← cartan_eq_companion_add hQskew hQup] at this
    exact this.isRealRoot (hx a)
  have hpat : ∀ a, Nonneg (coxPow (companion_isUnitri Q1) j *ᵥ x a) ↔ Nonneg (x a) := by
    intro a
    have h0 : coxPow (companion_isUnitri Q1) 0 *ᵥ x a = x a := by simp [coxPow]
    rw [(axis_root hQskew sd1 hh hhk (hrootj a)).2.1, (axis_root hQskew sd1 hh hhk (hx a)).2.1]
    have e1 := hsg_eq_phi hQskew hQup sd1 u x j a
    have e0 := hsg_eq_phi hQskew hQup sd1 u x 0 a
    rw [h0, zpow_zero, one_mul] at e0
    have hpj : 0 < sd1.ρ ^ j := zpow_pos hρ0 j
    constructor
    · intro h; rw [← e0]; apply (hpat0 a).1; rw [e1]; exact mul_pos hpj h
    · intro h; rw [← e0] at h
      have := (hpat0 a).2 h; rw [e1] at this; exact pos_of_mul_pos_right this hpj.le
  -- the certificate and its size
  obtain ⟨cert, hvalid, hB0, hrows⟩ := shift_cert hQskew hQup hskew' σ x hgram hst hx j hpat
  refine ⟨σ, cert, hvalid, hB0, hT, ⟨hsimple, y, ℓ, hy, hℓ, hℓy0, fun a b => by
    rw [hℓa, hyU]; exact mul_ne_zero (hpA0 a) (hmA0 b)⟩, fun a i => ?_⟩
  obtain ⟨b, hb⟩ := hrows a
  rw [hb, hXQU]
  have hcoord := (axis_root hQskew sd1 hh hhk (hrootj b)).1 i
  have hval : ev (phiU sd1 u) (coxPow (companion_isUnitri Q1) j *ᵥ x b) =
      u * (sd1.ρ ^ (-j) * qv b) - sd1.ρ ^ j * pv b := by
    rw [ev_phiU, ev_qF_coxPow hQskew hQup, ev_pF_coxPow hQskew hQup]
  have habs : |ev (phiU sd1 u) (coxPow (companion_isUnitri Q1) j *ᵥ x b)| ≤
      u * sd1.ρ ^ (-j) * Mq + sd1.ρ ^ j * Mp := by
    rw [hval]
    have h1 : 0 < sd1.ρ ^ (-j) := zpow_pos hρ0 _
    have h2 : 0 < sd1.ρ ^ j := zpow_pos hρ0 _
    have hq' : |qv b| ≤ Mq := by rw [hqv, abs_neg]; exact hm b
    have hp' : |pv b| ≤ Mp := by rw [hpv, abs_neg]; exact hp b
    calc |u * (sd1.ρ ^ (-j) * qv b) - sd1.ρ ^ j * pv b|
        ≤ |u * (sd1.ρ ^ (-j) * qv b)| + |sd1.ρ ^ j * pv b| := abs_sub _ _
      _ = u * sd1.ρ ^ (-j) * |qv b| + sd1.ρ ^ j * |pv b| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos h1, abs_of_pos h2]; ring
      _ ≤ u * sd1.ρ ^ (-j) * Mq + sd1.ρ ^ j * Mp := by
          gcongr
  calc (|(coxPow (companion_isUnitri Q1) j *ᵥ x b) i| : ℝ)
      ≤ |ev (phiU sd1 u) (coxPow (companion_isUnitri Q1) j *ᵥ x b)| / hmin := hcoord
    _ ≤ (u * sd1.ρ ^ (-j) * Mq + sd1.ρ ^ j * Mp) / hmin := div_le_div_of_nonneg_right habs hh.le
    _ ≤ (2 * sd1.ρ * Real.sqrt (u * Mp * Mq) * Real.sqrt m) / hmin :=
        div_le_div_of_nonneg_right hbound hh.le
    _ = 2 * Real.sqrt (u * Mp * Mq) * (sd1.ρ * Real.sqrt m) / hmin := by ring

end QuiverMutation
