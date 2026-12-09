import QuiverMutation.FPSTDec.GridOrder

/-!
# Recovery of `{a, b}` from `μ`, `gcd` and the tropical order

P1-PROOF §4 (last paragraph): for `a, b, a', b' ≥ 2`, equal `μ = (a-1)(b-1)`, equal `gcd` and (when `μ ≥ 2`) equal
`ordAB` force `{a, b} = {a', b'}`.
-/

namespace QuiverMutation.FPSTDec

lemma ordAB_gen {a b : ℕ} (ha : a ≠ 2) (hb : b ≠ 2) : ordAB a b = 2 * ((a + b) / Nat.gcd a b) := by
  unfold ordAB; simp [ha, hb]

lemma ordAB_two_left (b : ℕ) : ordAB 2 b = b + 2 := by unfold ordAB; simp

lemma ordAB_two_right {a : ℕ} (ha : a ≠ 2) : ordAB a 2 = a + 2 := by unfold ordAB; simp [ha]

lemma ordAB_comm (a b : ℕ) : ordAB a b = ordAB b a := by
  unfold ordAB
  by_cases ha : a = 2 <;> by_cases hb : b = 2 <;> simp [ha, hb, Nat.gcd_comm, Nat.add_comm]

/-- Equal sum and product determine the pair. -/
lemma pair_of_sum_prod {a b a' b' : ℕ} (hs : a + b = a' + b') (hp : a * b = a' * b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have h : ((a : ℤ) - a') * (a - b') = 0 := by
    have hs' : (a : ℤ) + b = a' + b' := by exact_mod_cast hs
    have hp' : (a : ℤ) * b = a' * b' := by exact_mod_cast hp
    have hb : (b : ℤ) = a' + b' - a := by linarith
    rw [hb] at hp'
    linear_combination -hp'
  rcases mul_eq_zero.mp h with h1 | h1
  · left; constructor <;> omega
  · right; constructor <;> omega

/-- The mixed case `(2, b)` versus `(a', b')` with `a', b' ≥ 3` is impossible. -/
lemma mixed_impossible {b a' b' : ℕ} (hb : 3 ≤ b) (ha' : 3 ≤ a') (hb' : 3 ≤ b')
    (hμ : b - 1 = (a' - 1) * (b' - 1)) (hg : Nat.gcd 2 b = Nat.gcd a' b')
    (ho : b + 2 = 2 * ((a' + b') / Nat.gcd a' b')) : False := by
  have hg2 : Nat.gcd 2 b = 1 ∨ Nat.gcd 2 b = 2 := (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 b)
  obtain ⟨a'', rfl⟩ : ∃ c, a' = c + 3 := ⟨a' - 3, by omega⟩
  obtain ⟨b'', rfl⟩ : ∃ c, b' = c + 3 := ⟨b' - 3, by omega⟩
  have hμ' : b = (a'' + 2) * (b'' + 2) + 1 := by
    rw [show a'' + 3 - 1 = a'' + 2 by omega, show b'' + 3 - 1 = b'' + 2 by omega] at hμ; omega
  rcases hg2 with h1 | h2
  · rw [h1] at hg
    rw [← hg, Nat.div_one] at ho
    -- (a'' ) * (b'') = 5
    have h5 : a'' * b'' = 5 := by subst hμ'; nlinarith
    have hd : a'' ∣ 5 := ⟨b'', h5.symm⟩
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd with h | h
    · subst h; have : b'' = 5 := by omega
      subst this; norm_num at hg
    · subst h; have : b'' = 1 := by omega
      subst this; norm_num at hg
  · rw [h2] at hg
    have hdvd : 2 ∣ a'' + 3 + (b'' + 3) := hg ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [← hg, Nat.mul_div_cancel' hdvd] at ho
    subst hμ'
    nlinarith

/-- **Recovery** (P1-PROOF §4). -/
theorem recovery {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2 ≤ a') (hb' : 2 ≤ b')
    (hμ : (a - 1) * (b - 1) = (a' - 1) * (b' - 1)) (hg : Nat.gcd a b = Nat.gcd a' b')
    (ho : 2 ≤ (a - 1) * (b - 1) → ordAB a b = ordAB a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  -- one vertex
  by_cases h1 : (a - 1) * (b - 1) = 1
  · have e1 : a = 2 ∧ b = 2 := by
      rcases Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1 with ⟨h, h'⟩
      omega
    have e2 : a' = 2 ∧ b' = 2 := by
      rw [hμ] at h1
      rcases Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1 with ⟨h, h'⟩
      omega
    left; omega
  have h2 : 2 ≤ (a - 1) * (b - 1) := by
    have : 1 ≤ (a - 1) * (b - 1) := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    omega
  have ho' := ho h2
  -- reduce to `a ≤ b`-free case analysis on which entries are `2`
  by_cases hA : a = 2 ∨ b = 2
  · by_cases hA' : a' = 2 ∨ b' = 2
    · -- both of type `(c, 2)`: `μ` determines `c`
      rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl <;> simp at hμ <;> omega
    · simp only [not_or] at hA'
      exfalso
      rcases hA with rfl | rfl
      · rw [ordAB_two_left, ordAB_gen hA'.1 hA'.2] at ho'
        exact mixed_impossible (b := b) (by simp at h1 h2; omega) (by omega) (by omega)
          (by simpa using hμ) hg ho'
      · have ha2 : a ≠ 2 := by intro h; subst h; simp at h1
        rw [ordAB_two_right ha2, ordAB_gen hA'.1 hA'.2] at ho'
        rw [Nat.gcd_comm] at hg
        exact mixed_impossible (b := a) (by simp at h1 h2; omega) (by omega) (by omega)
          (by simpa using hμ) hg ho'
  · simp only [not_or] at hA
    by_cases hA' : a' = 2 ∨ b' = 2
    · exfalso
      rcases hA' with rfl | rfl
      · rw [ordAB_two_left, ordAB_gen hA.1 hA.2] at ho'
        rw [hμ] at h1 h2
        exact mixed_impossible (b := b') (by simp at h1 h2; omega) (by omega) (by omega)
          (by simpa using hμ.symm) hg.symm ho'.symm
      · have ha2 : a' ≠ 2 := by intro h; subst h; rw [hμ] at h1; simp at h1
        rw [ordAB_two_right ha2, ordAB_gen hA.1 hA.2] at ho'
        rw [Nat.gcd_comm a'] at hg
        rw [hμ] at h1 h2
        exact mixed_impossible (b := a') (by simp at h1 h2; omega) (by omega) (by omega)
          (by simpa [Nat.mul_comm] using hμ.symm) hg.symm ho'.symm
    · simp only [not_or] at hA'
      rw [ordAB_gen hA.1 hA.2, ordAB_gen hA'.1 hA'.2, hg] at ho'
      have hs : a + b = a' + b' := by
        have hd1 : Nat.gcd a' b' ∣ a + b := hg ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hd2 : Nat.gcd a' b' ∣ a' + b' := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        exact (Nat.div_left_inj hd1 hd2).mp (by omega)
      apply pair_of_sum_prod hs
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c, a' = c + 1 := ⟨a' - 1, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d, b' = d + 1 := ⟨b' - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hμ
      nlinarith

end QuiverMutation.FPSTDec
