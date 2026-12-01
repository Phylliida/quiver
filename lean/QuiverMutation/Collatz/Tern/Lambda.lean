import QuiverMutation.Collatz.Tern.Defs
import QuiverMutation.Collatz.Distance

/-!
# `λ` and `Δ`: basic facts

`docs/collatz/BAND-BLUEPRINT.md`, §3 (B2).

* `wwithin_within`, **`exists_wwithin_iff : (∃ w, WWithin w n) ↔ n ∈ compOne`**, **`cdist_le_deltaW`** (every
  weighted edge weighs at least `1`);
* `tern2` (the ternary word for `a^n` in `a, p`), **`lam3_le_log : λ(k) ≤ 4 ⌊log₃ |k|⌋ + 2`**;
* **`lam3_ge_log : 2 ⌊log₃ |k|⌋ + 1 ≤ λ(k)`** (`k ≠ 0`): a word with maximal prefix height `M` and returning to
  height `0` has at least `2M` letters `p^{±1}`, and its `a`-letters contribute at most `#a · 3^M`.

So `λ(k) = Θ(log |k|)`.
-/

namespace Collatz.Tern

open WordProblem Multiplicative Collatz

/-! ### `Δ` -/

theorem cStepW_cStep {m n : ℤ} {e : ℕ} (h : CStepW m n e) : CStep m n ∧ 1 ≤ e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
  · exact ⟨Or.inl rfl, by omega⟩
  · exact ⟨Or.inr ⟨k, rfl, rfl⟩, by omega⟩

theorem cStep_cStepW {m n : ℤ} (h : CStep m n) : ∃ e, CStepW m n e := by
  rcases h with rfl | ⟨k, rfl, rfl⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨k, rfl, rfl, rfl⟩⟩

theorem wwithin_within {w : ℕ} {n : ℤ} (h : WWithin w n) : Within w n := by
  induction h with
  | base => exact Within.base
  | mono _ ih => exact ih.mono
  | step _ hadj ih =>
    rcases hadj with h | h
    · obtain ⟨hs, he⟩ := cStepW_cStep h
      exact (ih.step (Or.inl hs)).le (by omega)
    · obtain ⟨hs, he⟩ := cStepW_cStep h
      exact (ih.step (Or.inr hs)).le (by omega)

theorem within_wwithin {ℓ : ℕ} {n : ℤ} (h : Within ℓ n) : ∃ w, WWithin w n := by
  induction h with
  | base => exact ⟨0, WWithin.base⟩
  | mono _ ih => exact ih
  | step _ hadj ih =>
    obtain ⟨w, hw⟩ := ih
    rcases hadj with h | h
    · obtain ⟨e, he⟩ := cStep_cStepW h
      exact ⟨_, hw.step (Or.inl he)⟩
    · obtain ⟨e, he⟩ := cStep_cStepW h
      exact ⟨_, hw.step (Or.inr he)⟩

/-- Finite weighted distance is membership in the component of `1`. -/
theorem exists_wwithin_iff (n : ℤ) : (∃ w, WWithin w n) ↔ n ∈ compOne :=
  ⟨fun ⟨w, h⟩ => (exists_within_iff n).1 ⟨w, wwithin_within h⟩,
    fun h => let ⟨_, hl⟩ := (exists_within_iff n).2 h; within_wwithin hl⟩

/-- **`δ ≤ Δ`.** -/
theorem cdist_le_deltaW {n : ℤ} (h : n ∈ compOne) : cdist n ≤ DeltaW n :=
  cdist_le (wwithin_within (deltaW_spec ((exists_wwithin_iff n).2 h)))

/-! ### The upper bound on `λ` -/

/-- The ternary word `a^{n % 3} p W(n / 3) p⁻¹` in `a, p`. -/
def tern2 : ℕ → Word 2
  | 0 => []
  | n + 1 => List.replicate ((n + 1) % 3) (0, true) ++
      (if (n + 1) / 3 = 0 then [] else (1, true) :: (tern2 ((n + 1) / 3) ++ [(1, false)]))
decreasing_by omega

theorem tern2_eval (n : ℕ) : evalW ![aΓ, pΓ] (tern2 n) = aΓ ^ (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [tern2]
    · have hq : (n + 1) / 3 < n + 1 := by omega
      have hpow : ∀ q : ℕ, pΓ * aΓ ^ (q : ℤ) * pΓ⁻¹ = aΓ ^ ((3 * q : ℕ) : ℤ) := by
        intro q
        rw [← conj_zpow, pΓ_aΓ, ← zpow_mul]
        push_cast; ring_nf
      rw [tern2]
      by_cases h0 : (n + 1) / 3 = 0
      · rw [if_pos h0]
        simp only [evalW_append, evalW_replicate, cond_true, Matrix.cons_val_zero, evalW_nil, mul_one]
        rw [← zpow_natCast]
        congr 1
        omega
      · rw [if_neg h0]
        simp only [evalW_append, evalW_replicate, cond_true, evalW_cons, cond_false, evalW_nil,
          mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [ih _ hq]
        have key := hpow ((n + 1) / 3)
        calc _ = aΓ ^ ((n + 1) % 3) * (pΓ * aΓ ^ (((n + 1) / 3 : ℕ) : ℤ) * pΓ⁻¹) := by group
          _ = aΓ ^ ((n + 1) % 3) * aΓ ^ ((3 * ((n + 1) / 3) : ℕ) : ℤ) := by rw [key]
          _ = aΓ ^ (((n + 1 : ℕ)) : ℤ) := by
            rw [← zpow_natCast, ← zpow_add]
            congr 1
            push_cast
            omega

theorem tern2_length (n : ℕ) (hn : 1 ≤ n) : (tern2 n).length ≤ 4 * Nat.log 3 n + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · omega
    · rw [tern2]
      by_cases h0 : (n + 1) / 3 = 0
      · rw [if_pos h0]
        simp only [List.length_append, List.length_replicate, List.length_nil]
        omega
      · rw [if_neg h0]
        have hq : (n + 1) / 3 < n + 1 := by omega
        have ih' := ih _ hq (by omega)
        have hlog : Nat.log 3 (n + 1) = Nat.log 3 ((n + 1) / 3) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega

/-- **`λ(k) ≤ 4 ⌊log₃ |k|⌋ + 2`.** -/
theorem lam3_le_log (k : ℤ) (hk : k ≠ 0) : lam3 k ≤ 4 * Nat.log 3 k.natAbs + 2 := by
  have h1 : 1 ≤ k.natAbs := by omega
  rcases le_or_gt 0 k with h | h
  · have hw : evalW ![aΓ, pΓ] (tern2 k.natAbs) = aΓ ^ k := by
      rw [tern2_eval, Int.natAbs_of_nonneg h]
    exact (lam3_le k _ hw).trans (tern2_length _ h1)
  · have hw : evalW ![aΓ, pΓ] (invWord (tern2 k.natAbs)) = aΓ ^ k := by
      rw [evalW_invWord, tern2_eval, ← zpow_neg, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
    have hl : (invWord (tern2 k.natAbs)).length = (tern2 k.natAbs).length := by simp [invWord]
    exact (lam3_le k _ hw).trans (hl ▸ tern2_length _ h1)

/-! ### The lower bound on `λ` -/

/-- The `p`-exponent of a letter. -/
def hgt (x : Fin 2 × Bool) : ℤ := if x.1 = 1 then (if x.2 then 1 else -1) else 0

/-- The `p`-exponent sum. -/
def pexp (w : Word 2) : ℤ := (w.map hgt).sum

/-- The maximal prefix height (at least `0`). -/
def maxH : Word 2 → ℕ
  | [] => 0
  | x :: w => (hgt x + maxH w).toNat

/-- The number of letters `a^{±1}`. -/
def numA (w : Word 2) : ℕ := w.countP (fun x => x.1 = 0)

/-- The number of letters `p^{±1}`. -/
def numP (w : Word 2) : ℕ := w.countP (fun x => x.1 = 1)

theorem length_eq_numA_add_numP (w : Word 2) : w.length = numA w + numP w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    simp only [numA, numP, List.countP_cons, List.length_cons] at ih ⊢
    fin_cases i <;> simp <;> omega

/-- **Going up to height `M` and back costs `2M` letters `p`.** -/
theorem two_maxH_le (w : Word 2) : 2 * (maxH w : ℤ) ≤ numP w + pexp w := by
  induction w with
  | nil => simp [maxH, numP, pexp]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have hM : (0 : ℤ) ≤ maxH w := by positivity
    fin_cases i <;> cases b <;>
      simp only [maxH, numP, pexp, hgt, List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢ <;>
      simp at ih ⊢ <;> omega

theorem left_mul_coe (x y : Γ) :
    ((toAdd (x * y).left : Z3) : ℚ) =
      ((toAdd x.left : Z3) : ℚ) + (3 : ℚ) ^ (toAdd x.right) * ((toAdd y.left : Z3) : ℚ) := by
  rw [SemidirectProduct.mul_left, toAdd_mul, Subring.coe_add, sc3_apply, toAdd_ofAdd, mul3_coe]

theorem right_mul_toAdd (x y : Γ) : toAdd (x * y).right = toAdd x.right + toAdd y.right := by
  rw [SemidirectProduct.mul_right, toAdd_mul]

theorem pΓ_left : ((toAdd pΓ.left : Z3) : ℚ) = 0 := by simp [pΓ]
theorem pΓ_right : toAdd pΓ.right = 1 := by simp [pΓ]
theorem pΓinv_left : ((toAdd (pΓ⁻¹).left : Z3) : ℚ) = 0 := by simp [pΓ, ← map_inv]
theorem pΓinv_right : toAdd (pΓ⁻¹).right = -1 := by simp [pΓ, ← map_inv]

/-- **The `a`-letters contribute at most `#a · 3^M`.** -/
theorem abs_left_le (w : Word 2) :
    |((toAdd (evalW ![aΓ, pΓ] w).left : Z3) : ℚ)| ≤ numA w * (3 : ℚ) ^ maxH w ∧
      toAdd (evalW ![aΓ, pΓ] w).right = pexp w := by
  induction w with
  | nil => simp [numA, maxH, pexp]
  | cons x w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨i, b⟩ := x
    set v : ℚ := ((toAdd (evalW ![aΓ, pΓ] w).left : Z3) : ℚ)
    have h3 : (1 : ℚ) ≤ 3 ^ maxH w := one_le_pow₀ (by norm_num)
    have hM : (0 : ℤ) ≤ maxH w := by positivity
    rw [evalW_cons]
    fin_cases i <;> cases b
    · -- `a⁻¹`
      simp only [Fin.zero_eta, Fin.isValue, cond_false, Matrix.cons_val_zero]
      refine ⟨?_, ?_⟩
      · rw [left_mul_coe]
        simp only [aΓ, ← map_inv, SemidirectProduct.left_inl, SemidirectProduct.right_inl, toAdd_one,
          zpow_zero, one_mul, toAdd_inv, toAdd_ofAdd, Subring.coe_neg, Subring.coe_one]
        have hmax : maxH ((0, false) :: w) = maxH w := by simp [maxH, hgt]
        simp only [numA, List.countP_cons, hmax] at ih1 ⊢
        simp only [Fin.isValue, decide_true, if_true]
        push_cast
        calc |-1 + v| ≤ |(-1 : ℚ)| + |v| := abs_add_le _ _
          _ ≤ 1 + (w.countP fun x => x.1 = 0 : ℕ) * 3 ^ maxH w := by simp only [abs_neg, abs_one]; linarith
          _ ≤ _ := by nlinarith
      · rw [right_mul_toAdd, ih2]
        simp [aΓ, pexp, hgt]
    · -- `a`
      simp only [Fin.zero_eta, Fin.isValue, cond_true, Matrix.cons_val_zero]
      refine ⟨?_, ?_⟩
      · rw [left_mul_coe]
        simp only [aΓ, SemidirectProduct.left_inl, SemidirectProduct.right_inl, toAdd_one,
          zpow_zero, one_mul, toAdd_ofAdd, Subring.coe_one]
        have hmax : maxH ((0, true) :: w) = maxH w := by simp [maxH, hgt]
        simp only [numA, List.countP_cons, hmax] at ih1 ⊢
        simp only [Fin.isValue, decide_true, if_true]
        push_cast
        calc |1 + v| ≤ |(1 : ℚ)| + |v| := abs_add_le _ _
          _ ≤ 1 + (w.countP fun x => x.1 = 0 : ℕ) * 3 ^ maxH w := by simp only [abs_one]; linarith
          _ ≤ _ := by nlinarith
      · rw [right_mul_toAdd, ih2]
        simp [aΓ, pexp, hgt]
    · -- `p⁻¹`
      simp only [Fin.mk_one, Fin.isValue, cond_false, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨?_, ?_⟩
      · rw [left_mul_coe, pΓinv_left, pΓinv_right, zero_add]
        have hnA : numA ((1, false) :: w) = numA w := by simp [numA]
        rw [hnA]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 3 ^ (-1 : ℤ))]
        by_cases hm : maxH w = 0
        · have hmax : maxH ((1, false) :: w) = 0 := by simp [maxH, hgt, hm]
          rw [hmax, pow_zero, mul_one]
          rw [hm, pow_zero, mul_one] at ih1
          have : (3 : ℚ) ^ (-1 : ℤ) * |v| ≤ |v| := by
            have h0 : 0 ≤ |v| := abs_nonneg v
            rw [zpow_neg_one]
            nlinarith
          linarith
        · have hmax : maxH ((1, false) :: w) = maxH w - 1 := by
            simp only [maxH, hgt]; simp; omega
          rw [hmax]
          have hpow : (3 : ℚ) ^ maxH w = 3 * 3 ^ (maxH w - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpow] at ih1
          rw [zpow_neg_one]
          have h0 : (0 : ℚ) ≤ numA w * 3 ^ (maxH w - 1) := by positivity
          nlinarith
      · rw [right_mul_toAdd, ih2]
        simp [pΓ, pexp, hgt]
    · -- `p`
      simp only [Fin.mk_one, Fin.isValue, cond_true, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨?_, ?_⟩
      · rw [left_mul_coe, pΓ_left, pΓ_right, zero_add]
        have hnA : numA ((1, true) :: w) = numA w := by simp [numA]
        have hmax : maxH ((1, true) :: w) = maxH w + 1 := by simp only [maxH, hgt]; simp; omega
        rw [hnA, hmax, abs_mul, zpow_one, abs_of_pos (by norm_num : (0 : ℚ) < 3), pow_succ]
        nlinarith
      · rw [right_mul_toAdd, ih2]
        simp [pΓ, pexp, hgt]

theorem two_mul_le_three_pow (j : ℕ) : 2 * j + 1 ≤ 3 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

/-- **`2 ⌊log₃ |k|⌋ + 1 ≤ λ(k)`** for `k ≠ 0`. -/
theorem lam3_ge_log (k : ℤ) (hk : k ≠ 0) : 2 * Nat.log 3 k.natAbs + 1 ≤ lam3 k := by
  obtain ⟨w, hl, hw⟩ := lam3_spec k
  obtain ⟨h1, h2⟩ := abs_left_le w
  rw [hw, aΓ_zpow] at h1 h2
  simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, toAdd_ofAdd, toAdd_one,
    Subring.coe_intCast] at h1 h2
  have hP := two_maxH_le w
  rw [← h2] at hP
  simp only [add_zero] at hP
  have hlen := length_eq_numA_add_numP w
  set L := Nat.log 3 k.natAbs
  set M := maxH w
  have hkL : 3 ^ L ≤ k.natAbs := Nat.pow_log_le_self 3 (by omega)
  -- `|k| ≤ #a · 3^M` in `ℕ`
  have hA : k.natAbs ≤ numA w * 3 ^ M := by
    have : ((k.natAbs : ℕ) : ℚ) ≤ (numA w : ℚ) * 3 ^ M := by
      rw [Nat.cast_natAbs]; push_cast; exact h1
    exact_mod_cast this
  have hP' : 2 * M ≤ numP w := by omega
  have hA1 : 1 ≤ numA w := by
    rcases Nat.eq_zero_or_pos (numA w) with h0 | h0
    · rw [h0, zero_mul] at hA; omega
    · exact h0
  rcases le_or_gt L M with hLM | hLM
  · omega
  · -- `#a ≥ 3^{L-M} ≥ 2 (L - M) + 1`
    have hpow : 3 ^ L = 3 ^ (L - M) * 3 ^ M := by rw [← pow_add]; congr 1; omega
    have hA2 : 3 ^ (L - M) ≤ numA w := by
      have h3 : 3 ^ (L - M) * 3 ^ M ≤ numA w * 3 ^ M := by rw [← hpow]; omega
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    have := two_mul_le_three_pow (L - M)
    omega

end Collatz.Tern
