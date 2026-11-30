import QuiverMutation.UserImpl.Cap.CapWindow

/-!
# The auxiliary δ-good parameter and the wall crossings (CAP-LEAN-BLUEPRINT M5, M7)

* `exists_good_aux` (M5, CAP Step 4.1): some `u' ∈ (u ρ⁻², u]` is `capDelta`-good (`goods` with step `2 log ρ`,
  and `log ρ ≥ (ρ−1)/ρ ≥ (Θ+1)^{1−n}/2` from `rho_sub_one_ge`).
* `sections_close` (M7): the sections of `u' ≤ u < ρ² u'` differ by at most one level at each vertex, so
  `secDist k' k ≤ n`.
* `coord_move_le` (CAP Step 4.5): a section move `w ↦ w s_i` multiplies the `ℓ¹`-norm of coordinates by at
  most `1 + β₀` (`x'_i = −x_i − Σ_{b≠i} a_ib x_b`).
* `coords_after_moves` (CAP Steps 4.4–4.6): along at most `d` moves, coordinates grow by `(1 + β₀)^d`
  (`exists_move_toward`, `SecFrame.move`, `SecFrame.unique`).
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### Section moves -/

/-- **One wall crossing** (CAP Step 4.5). -/
theorem coord_move_le {B : Mat n} (hskew : IsSkew B) {β0 : ℕ} (hβ0 : ∀ i j, |B i j| ≤ β0)
    {w : Mat n} (hw : IsW (cartan B) w) (i : Fin n) {x x' : Vec n}
    (h : w *ᵥ x = (w * reflMat (cartan B) (simple i)) *ᵥ x') :
    (∑ v, |(x' v : ℝ)|) ≤ (1 + β0) * ∑ v, |(x v : ℝ)| := by
  obtain ⟨winv, -, hwinv, -⟩ := hw.exists_inv (isCartanLike_cartan hskew)
  have hx : x = x' - bil (cartan B) (simple i) x' • simple i := by
    rw [← reflMat_mulVec]
    have := congrArg (winv *ᵥ ·) h
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hwinv, Matrix.one_mul, one_mulVec] at this
    exact this
  set t := bil (cartan B) (simple i) x'
  have hj : ∀ j, j ≠ i → x' j = x j := by
    intro j hj; rw [hx]; simp [simple, Pi.single_apply, hj]
  have hxi : x i = x' i - t := by rw [hx]; simp [simple]
  have hcii : cartan B i i = 2 := by simp [cartan]
  have hcib : ∀ b, b ≠ i → |(cartan B i b : ℝ)| ≤ β0 := by
    intro b hb
    simp only [cartan, if_neg (Ne.symm hb)]
    push_cast; rw [abs_neg, abs_abs]; exact_mod_cast hβ0 i b
  set D : ℝ := ∑ b, (if b = i then 0 else (cartan B i b : ℝ) * (x b : ℝ)) with hD
  have hkey : (x' i : ℝ) = -(x i : ℝ) - D := by
    have e1 : (t : ℝ) = ∑ b, (cartan B i b : ℝ) * (x' b : ℝ) := by
      rw [show t = ∑ b, cartan B i b * x' b from bil_simple_left' _ _ _]; push_cast; rfl
    have e2 : ∑ b, (cartan B i b : ℝ) * (x' b : ℝ) = ∑ b, ((if b = i then 2 * (x' i : ℝ) else 0) +
        (if b = i then 0 else (cartan B i b : ℝ) * (x b : ℝ))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = i
      · subst hb; simp [hcii]
      · simp [hb, hj b hb]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at e2
    simp only [Finset.mem_univ, if_true] at e2
    have e3 : (x i : ℝ) = (x' i : ℝ) - t := by exact_mod_cast hxi
    linarith
  have hDle : |D| ≤ β0 * ∑ v, |(x v : ℝ)| := by
    rw [hD, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    by_cases hb : b = i
    · simp only [hb, if_true, abs_zero]; positivity
    · rw [if_neg hb, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcib b hb) (abs_nonneg _)
  have hxi' : |(x' i : ℝ)| ≤ |(x i : ℝ)| + β0 * ∑ v, |(x v : ℝ)| := by
    rw [hkey]
    calc |-(x i : ℝ) - D| ≤ |(x i : ℝ)| + |D| := by
          rw [show -(x i : ℝ) - D = -((x i : ℝ) + D) by ring, abs_neg]; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hsum : ∑ v, |(x' v : ℝ)| = ∑ v, (|(x v : ℝ)| + if v = i then |(x' i : ℝ)| - |(x i : ℝ)| else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = i
    · subst hv; simp
    · simp [hv, hj v hv]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  linarith

lemma secDist_eq_zero {k k' : Fin n → ℤ} (h : secDist k k' = 0) : k = k' := by
  funext a
  have := (Finset.sum_eq_zero_iff.1 h) a (Finset.mem_univ a)
  omega

/-- **Coordinates along section moves** (CAP Steps 4.4–4.6). -/
theorem coords_after_moves {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) {β0 : ℕ}
    (hβ0 : ∀ i j, |B i j| ≤ β0) (L : Mat n) {k : Fin n → ℤ} {w : Mat n} (hk : IsSection B k)
    (hw : SecFrame B k w) :
    ∀ (d : ℕ) (H : ℝ), 0 ≤ H → ∀ (k1 : Fin n → ℤ) (w1 : Mat n), IsSection B k1 → SecFrame B k1 w1 →
      secDist k1 k ≤ d → (∀ a x, L *ᵥ simple a = w1 *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ H) →
      ∀ a x, L *ᵥ simple a = w *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ (1 + β0) ^ d * H := by
  intro d
  induction d with
  | zero =>
    intro H hH k1 w1 hk1 hw1 hd hR a x hx
    have hkk := secDist_eq_zero (Nat.le_zero.1 hd)
    subst hkk
    have := SecFrame.unique hskew hw1 hw
    subst this
    simpa using hR a x hx
  | succ d ih =>
    intro H hH k1 w1 hk1 hw1 hd hR
    by_cases hkk : k1 = k
    · subst hkk
      have := SecFrame.unique hskew hw1 hw
      subst this
      intro a x hx
      have h1 : (1 : ℝ) ≤ (1 + β0) ^ (d + 1) := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      calc (∑ v, |(x v : ℝ)|) ≤ H := hR a x hx
        _ = 1 * H := (one_mul H).symm
        _ ≤ (1 + β0) ^ (d + 1) * H := mul_le_mul_of_nonneg_right h1 hH
    · obtain ⟨i, k2, hmove, hlt⟩ := exists_move_toward hskew hup hk1 hk hkk
      have hw2 := hw1.move hskew hup hmove
      have hR2 : ∀ a x, L *ᵥ simple a = (w1 * reflMat (cartan B) (simple i)) *ᵥ x →
          (∑ v, |(x v : ℝ)|) ≤ (1 + β0) * H := by
        intro a x hx
        obtain ⟨winv, -, hwinv, hwwinv⟩ := hw1.1.exists_inv (isCartanLike_cartan hskew)
        set y := winv *ᵥ (L *ᵥ simple a)
        have hy : L *ᵥ simple a = w1 *ᵥ y := by rw [mulVec_mulVec, hwwinv, one_mulVec]
        have := coord_move_le hskew hβ0 hw1.1 i (x := y) (x' := x) (hy.symm.trans hx)
        exact this.trans (mul_le_mul_of_nonneg_left (hR a y hy) (by positivity))
      have := ih ((1 + β0) * H) (by positivity) k2 _ hmove.2.1 hw2 (by omega) hR2
      intro a x hx
      calc (∑ v, |(x v : ℝ)|) ≤ (1 + β0) ^ d * ((1 + β0) * H) := this a x hx
        _ = (1 + β0) ^ (d + 1) * H := by ring

/-- **Nearby sections** (M7): for `u' ≤ u < ρ² u'`, the sections differ by at most one level. -/
theorem sections_close {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {u u' : ℝ} (h1 : u' ≤ u)
    (h2 : u < sd.ρ ^ 2 * u') {k k' : Fin n → ℤ} (hk : ∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ k x.2)
    (hk' : ∀ x : ℤ × Fin n, tu sd x < u' ↔ x.1 ≤ k' x.2) : secDist k' k ≤ n := by
  have hρ2 : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
  have hclose : ∀ i, k' i ≤ k i ∧ k i ≤ k' i + 1 := by
    intro i
    constructor
    · have := (hk' (k' i, i)).2 le_rfl
      exact (hk (k' i, i)).1 (this.trans_le h1)
    · have h3 := (hk (k i, i)).2 le_rfl
      have h4 := tu_succ hskew hup (sd := sd) (k i - 1) i
      rw [sub_add_cancel] at h4
      have h5 : tu sd (k i - 1, i) < u' := by
        by_contra hc
        push_neg at hc
        have : sd.ρ ^ 2 * u' ≤ sd.ρ ^ 2 * tu sd (k i - 1, i) := mul_le_mul_of_nonneg_left hc hρ2.le
        linarith
      have := (hk' (k i - 1, i)).1 h5
      simp only at this
      omega
  unfold secDist
  calc ∑ a, (k' a - k a).natAbs ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ => by
        have := hclose a; omega
    _ = n := by simp

/-! ### The auxiliary δ-good parameter -/

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ)

/-- `capDelta ≤ log ρ / (2(2n+1))`. -/
lemma capDelta_le {β : ℕ} (hβ : maxAbs B ≤ β) :
    capDelta n β ≤ 2 * Real.log S.sd.ρ / (4 * (2 * n + 1)) := by
  have hρ1 := S.sd.one_lt
  set T := (capTheta n β + 1) ^ (n - 1) with hT
  have hT1 : 1 ≤ T := one_le_pow₀ (by linarith [capTheta_nonneg n β])
  have h1 : 1 ≤ (S.sd.ρ - 1) * T := S.rho_sub_one hβ
  have hlog : (S.sd.ρ - 1) / S.sd.ρ ≤ Real.log S.sd.ρ := by
    have := log_one_add_ge (η := S.sd.ρ - 1) (by linarith)
    rwa [add_sub_cancel] at this
  have h2 : 1 / T ≤ 2 * Real.log S.sd.ρ := by
    have h3 : 1 / T ≤ 2 * ((S.sd.ρ - 1) / S.sd.ρ) := by
      rw [div_le_iff₀ (by linarith)]
      have e : 2 * ((S.sd.ρ - 1) / S.sd.ρ) * T = (2 * (S.sd.ρ - 1) * T) / S.sd.ρ := by
        field_simp
      rw [e, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hρ1.le) (sub_nonneg.2 hT1)]
    linarith
  rw [show capDelta n β = (1 / T) / (4 * (2 * n + 1)) by unfold capDelta; rw [div_div]]
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-- **The auxiliary δ-good parameter** (M5, CAP Step 4.1). -/
theorem exists_good_aux {β : ℕ} (hβ : maxAbs B ≤ β) :
    ∃ u' : ℝ, 0 < u' ∧ u' ≤ S.u ∧ S.u < S.sd.ρ ^ 2 * u' ∧
      ∀ x, capDelta n β ≤ |Real.log u' - Real.log (tu S.sd x)| := by
  classical
  have hρ1 := S.sd.one_lt
  have hρ0 : 0 < S.sd.ρ := by linarith
  have hlogρ : 0 < Real.log S.sd.ρ := Real.log_pos hρ1
  set ℓ := 2 * Real.log S.sd.ρ with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hg := goods (n := n) hℓ (fun i => Real.log (tu S.sd (0, i))) (Real.log S.u)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos n) hg)
  rw [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjlt, hjgood⟩ := hj
  set a := Real.log S.u - j * ℓ / (2 * n + 1) with hadef
  have hn1 : (0 : ℝ) < 2 * n + 1 := by positivity
  refine ⟨Real.exp a, Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [← Real.exp_log S.hu]
    apply Real.exp_le_exp.2
    have : 0 ≤ (j : ℝ) * ℓ / (2 * n + 1) := by positivity
    linarith
  · have e1 : S.sd.ρ ^ 2 * Real.exp a = Real.exp (ℓ + a) := by
      rw [Real.exp_add, hℓdef, show 2 * Real.log S.sd.ρ = Real.log S.sd.ρ + Real.log S.sd.ρ by ring,
        Real.exp_add, Real.exp_log hρ0]; ring
    rw [e1, ← Real.exp_log S.hu]
    apply Real.exp_lt_exp.2
    have hj' : (j : ℝ) < 2 * n + 1 := by exact_mod_cast hjlt
    have : (j : ℝ) * ℓ / (2 * n + 1) < ℓ := by
      rw [div_lt_iff₀ hn1]; nlinarith
    linarith
  · rintro ⟨m, i⟩
    rw [Real.log_exp]
    have htu0 : 0 < tu S.sd (0, i) := tu_pos S.hskew0 S.hup0 S.sd (0, i)
    have htu : Real.log (tu S.sd (m, i)) = m * ℓ + Real.log (tu S.sd (0, i)) := by
      rw [tu_eq S.hskew0 S.hup0, Real.log_mul (zpow_ne_zero _ hρ0.ne') htu0.ne', Real.log_zpow]
      simp only; push_cast; ring
    rw [htu]
    refine le_trans ?_ (hjgood m i)
    exact S.capDelta_le hβ

end CapSetup

end QuiverMutation.UserImpl
