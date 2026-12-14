import QuiverMutation.DyadicDecide.HeightsSpec

/-!
# Widths of the enclosures of `_heights` (DYAD2)

On every input, the enclosure `boundsAt e pr W k` has width at most `cTot e pr / 2^W` (`boundsAt_width`): the bracket
of `ρ` after `kW e W = W + size(S)` bisections of `[0, S]` has width `S/2^{kW} < 2^{-W}`, `Rho.bounds` widens by at
most `‖p‖₁ len(p) S^{len p}` times the bracket width, `t` is enclosed with width `2^{-W}` in `[0, 3]`, and `iv_mul`
adds at most `2·2^{-W}` by rounding.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### Bisection -/

lemma bisect_width (test : ℚ → Bool) : ∀ (k : ℕ) (lo hi : ℚ),
    (Exact.bisect test lo hi k).2 - (Exact.bisect test lo hi k).1 = (hi - lo) / 2 ^ k := by
  intro k
  induction k with
  | zero => intro lo hi; simp [Exact.bisect]
  | succ k ih =>
    intro lo hi
    simp only [Exact.bisect]
    split_ifs
    · rw [ih]; rw [pow_succ]; field_simp; ring
    · rw [ih]; rw [pow_succ]; field_simp; ring

lemma rhoBracket_facts (U : Mat n) (k : ℕ) :
    0 ≤ (rhoBracket U k).1 ∧ (rhoBracket U k).2 ≤ rhoS U ∧
      (rhoBracket U k).2 - (rhoBracket U k).1 = rhoS U / 2 ^ k := by
  have hS : (0 : ℚ) ≤ rhoS U := by unfold rhoS; positivity
  obtain ⟨h1, h2⟩ := Exact.bisect_bounds (Exact.rootTest (charL U) n 1) k 0 (rhoS U) hS
  refine ⟨h1, h2, ?_⟩
  rw [rhoBracket, bisect_width, sub_zero]

lemma one_le_rhoS (U : Mat n) : (1 : ℚ) ≤ rhoS U := by
  unfold rhoS rowS; push_cast; linarith [show (0 : ℚ) ≤ ((Finset.univ.sup fun k => ∑ l, ((phiU U) k l).natAbs : ℕ) : ℚ)
    from by positivity]

lemma bracket_width_le (e : EO n) (W : ℕ) :
    (rhoBracket e.U (kW e W)).2 - (rhoBracket e.U (kW e W)).1 ≤ 1 / 2 ^ W := by
  rw [(rhoBracket_facts e.U _).2.2, kW, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add,
    mul_comm ((2 : ℚ) ^ W)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := Nat.lt_size_self (rowS (phiU e.U))
  unfold rhoS
  exact_mod_cast this.le

/-! ### `Rho.bounds` -/

lemma boundsAux_width (lo hi : ℚ) {S : ℝ} (hS : 1 ≤ S) (h0 : 0 ≤ (lo : ℝ)) (hlh : (lo : ℝ) ≤ hi)
    (hhS : (hi : ℝ) ≤ S) : ∀ (p : List ℤ) (i : ℕ),
    ((boundsAux lo hi i p).2 : ℝ) - (boundsAux lo hi i p).1 ≤
      (Exact.lnorm p : ℝ) * (i + p.length) * S ^ (i + p.length) * (hi - lo) := by
  intro p
  induction p with
  | nil => intro i; simp [boundsAux, Exact.lnorm]
  | cons c l ih =>
    intro i
    have h := ih (i + 1)
    have hlo : |(lo : ℝ)| ≤ S := by rw [abs_of_nonneg h0]; linarith
    have hhi : |(hi : ℝ)| ≤ S := by rw [abs_of_nonneg (h0.trans hlh)]; exact hhS
    have hpow := Exact.pow_sub_pow_le hhi hlo i
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h0 hlh i)), abs_of_nonneg (sub_nonneg.2 hlh)] at hpow
    set K : ℝ := (i + (c :: l).length) * S ^ (i + (c :: l).length) * (hi - lo) with hK
    have hpow' : (hi : ℝ) ^ i - lo ^ i ≤ K := by
      refine hpow.trans ?_
      rw [hK, mul_assoc, mul_assoc]
      have hlen : (i : ℝ) ≤ (i : ℝ) + ((c :: l).length : ℝ) := by
        have : (0 : ℝ) ≤ ((c :: l).length : ℝ) := by positivity
        linarith
      have hSp : S ^ (i - 1) ≤ S ^ (i + (c :: l).length) := pow_le_pow_right₀ hS (by simp; omega)
      have hd : (0 : ℝ) ≤ (hi : ℝ) - lo := by linarith
      exact mul_le_mul hlen (mul_le_mul_of_nonneg_right hSp hd)
        (mul_nonneg (pow_nonneg (by linarith) _) hd) (by positivity)
    have hl : (Exact.lnorm l : ℝ) * (↑(i + 1) + l.length) * S ^ (i + 1 + l.length) * (hi - lo) =
        (Exact.lnorm l : ℝ) * K := by
      rw [hK]; simp only [List.length_cons]; push_cast; ring_nf
    rw [hl] at h
    have hln : (Exact.lnorm (c :: l) : ℝ) = |(c : ℝ)| + Exact.lnorm l := by
      simp [Exact.lnorm]
    have hgoal : (Exact.lnorm (c :: l) : ℝ) * (i + (c :: l).length) * S ^ (i + (c :: l).length) * (hi - lo) =
        (|(c : ℝ)| + Exact.lnorm l) * K := by rw [hln, hK]; ring
    rw [hgoal]
    simp only [boundsAux]
    split_ifs with hc
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      push_cast
      rw [abs_of_pos hc']
      have := mul_le_mul_of_nonneg_left hpow' hc'.le
      calc (c : ℝ) * hi ^ i + ((boundsAux lo hi (i + 1) l).2 : ℝ) - (c * lo ^ i + (boundsAux lo hi (i + 1) l).1)
          = c * (hi ^ i - lo ^ i) + (((boundsAux lo hi (i + 1) l).2 : ℝ) - (boundsAux lo hi (i + 1) l).1) := by
            ring
        _ ≤ c * K + Exact.lnorm l * K := add_le_add this h
        _ = (c + Exact.lnorm l) * K := by ring
    · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      push_cast
      rw [abs_of_nonpos hc']
      have := mul_le_mul_of_nonneg_left hpow' (neg_nonneg.2 hc')
      calc (c : ℝ) * lo ^ i + ((boundsAux lo hi (i + 1) l).2 : ℝ) - (c * hi ^ i + (boundsAux lo hi (i + 1) l).1)
          = -c * (hi ^ i - lo ^ i) + (((boundsAux lo hi (i + 1) l).2 : ℝ) - (boundsAux lo hi (i + 1) l).1) := by
            ring
        _ ≤ -c * K + Exact.lnorm l * K := add_le_add this h
        _ = (-c + Exact.lnorm l) * K := by ring

lemma boundsAux_abs (lo hi : ℚ) {S : ℝ} (hS : 1 ≤ S) (h0 : 0 ≤ (lo : ℝ)) (hlh : (lo : ℝ) ≤ hi)
    (hhS : (hi : ℝ) ≤ S) : ∀ (p : List ℤ) (i : ℕ),
    |((boundsAux lo hi i p).1 : ℝ)| ≤ (Exact.lnorm p : ℝ) * S ^ (i + p.length) ∧
      |((boundsAux lo hi i p).2 : ℝ)| ≤ (Exact.lnorm p : ℝ) * S ^ (i + p.length) := by
  intro p
  induction p with
  | nil => intro i; simp [boundsAux, Exact.lnorm]
  | cons c l ih =>
    intro i
    obtain ⟨h1, h2⟩ := ih (i + 1)
    have hloS : (lo : ℝ) ^ i ≤ S ^ (i + (c :: l).length) :=
      (pow_le_pow_left₀ h0 (by linarith) i).trans (pow_le_pow_right₀ hS (by simp))
    have hhiS : (hi : ℝ) ^ i ≤ S ^ (i + (c :: l).length) :=
      (pow_le_pow_left₀ (by linarith) hhS i).trans (pow_le_pow_right₀ hS (by simp))
    have hlo0 : (0 : ℝ) ≤ (lo : ℝ) ^ i := pow_nonneg h0 i
    have hhi0 : (0 : ℝ) ≤ (hi : ℝ) ^ i := pow_nonneg (by linarith) i
    have hl : (Exact.lnorm l : ℝ) * S ^ (i + 1 + l.length) = (Exact.lnorm l : ℝ) * S ^ (i + (c :: l).length) := by
      simp only [List.length_cons]; ring_nf
    have hln : (Exact.lnorm (c :: l) : ℝ) = |(c : ℝ)| + Exact.lnorm l := by simp [Exact.lnorm]
    rw [hln]
    rw [hl] at h1 h2
    have hcS1 : |(c : ℝ) * lo ^ i| ≤ |(c : ℝ)| * S ^ (i + (c :: l).length) := by
      rw [abs_mul, abs_of_nonneg hlo0]; exact mul_le_mul_of_nonneg_left hloS (abs_nonneg _)
    have hcS2 : |(c : ℝ) * hi ^ i| ≤ |(c : ℝ)| * S ^ (i + (c :: l).length) := by
      rw [abs_mul, abs_of_nonneg hhi0]; exact mul_le_mul_of_nonneg_left hhiS (abs_nonneg _)
    simp only [boundsAux]
    split_ifs <;> push_cast <;> constructor <;>
      first
      | exact (abs_add_le _ _).trans (by linarith)

lemma ivMul_width (a b : ℚ × ℚ) (P : ℕ) {A Bm : ℝ} (ha1 : |(a.1 : ℝ)| ≤ A) (ha2 : |(a.2 : ℝ)| ≤ A)
    (hb1 : |(b.1 : ℝ)| ≤ Bm) (hb2 : |(b.2 : ℝ)| ≤ Bm) (hab : (a.1 : ℝ) ≤ a.2) (hbb : (b.1 : ℝ) ≤ b.2) :
    ((ivMul a b P).2 : ℝ) - (ivMul a b P).1 ≤ A * (b.2 - b.1) + Bm * (a.2 - a.1) + 2 / (2 : ℝ) ^ P := by
  set D := A * ((b.2 : ℝ) - b.1) + Bm * ((a.2 : ℝ) - a.1) with hD
  have hdiff : ∀ x x' y y' : ℝ, |x| ≤ A → |y'| ≤ Bm → (a.1 : ℝ) ≤ x → x ≤ a.2 → (a.1 : ℝ) ≤ x' → x' ≤ a.2 →
      (b.1 : ℝ) ≤ y → y ≤ b.2 → (b.1 : ℝ) ≤ y' → y' ≤ b.2 → x * y - x' * y' ≤ D := by
    intro x x' y y' hx hy' h1 h2 h3 h4 h5 h6 h7 h8
    have e : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
    rw [e]
    have hyy : |y - y'| ≤ (b.2 : ℝ) - b.1 := by rw [abs_le]; constructor <;> linarith
    have hxx : |x - x'| ≤ (a.2 : ℝ) - a.1 := by rw [abs_le]; constructor <;> linarith
    have t1 : x * (y - y') ≤ A * (b.2 - b.1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hx hyy (abs_nonneg _) ((abs_nonneg _).trans hx)
    have t2 : y' * (x - x') ≤ Bm * (a.2 - a.1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hy' hxx (abs_nonneg _) ((abs_nonneg _).trans hy')
    linarith
  have hA : ∀ x : ℝ, x = a.1 ∨ x = a.2 → |x| ≤ A ∧ (a.1 : ℝ) ≤ x ∧ x ≤ a.2 := by
    rintro x (rfl | rfl)
    · exact ⟨ha1, le_rfl, hab⟩
    · exact ⟨ha2, hab, le_rfl⟩
  have hB : ∀ y : ℝ, y = b.1 ∨ y = b.2 → |y| ≤ Bm ∧ (b.1 : ℝ) ≤ y ∧ y ≤ b.2 := by
    rintro y (rfl | rfl)
    · exact ⟨hb1, le_rfl, hbb⟩
    · exact ⟨hb2, hbb, le_rfl⟩
  have hcorner : ∀ x y x' y' : ℝ, (x = a.1 ∨ x = a.2) → (y = b.1 ∨ y = b.2) → (x' = a.1 ∨ x' = a.2) →
      (y' = b.1 ∨ y' = b.2) → x * y - x' * y' ≤ D := by
    intro x y x' y' hx hy hx' hy'
    obtain ⟨hx1, hx2, hx3⟩ := hA x hx
    obtain ⟨-, hy2, hy3⟩ := hB y hy
    obtain ⟨-, hx2', hx3'⟩ := hA x' hx'
    obtain ⟨hy1', hy2', hy3'⟩ := hB y' hy'
    exact hdiff x x' y y' hx1 hy1' hx2 hx3 hx2' hx3' hy2 hy3 hy2' hy3'
  have hmax : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℚ) : ℝ) -
      ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℚ) : ℝ) ≤ D := by
    push_cast
    have L : ∀ x y, (x = (a.1 : ℝ) ∨ x = a.2) → (y = (b.1 : ℝ) ∨ y = b.2) →
        x * y - D ≤ min (min ((a.1 : ℝ) * b.1) (a.1 * b.2)) (min ((a.2 : ℝ) * b.1) (a.2 * b.2)) := by
      intro x y hx hy
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        linarith [hcorner x y _ _ hx hy (Or.inl rfl) (Or.inl rfl), hcorner x y _ _ hx hy (Or.inl rfl) (Or.inr rfl),
          hcorner x y _ _ hx hy (Or.inr rfl) (Or.inl rfl), hcorner x y _ _ hx hy (Or.inr rfl) (Or.inr rfl)]
    have := L _ _ (Or.inl rfl) (Or.inl rfl)
    have := L _ _ (Or.inl rfl) (Or.inr rfl)
    have := L _ _ (Or.inr rfl) (Or.inl rfl)
    have := L _ _ (Or.inr rfl) (Or.inr rfl)
    have hM : max (max ((a.1 : ℝ) * b.1) (a.1 * b.2)) (max ((a.2 : ℝ) * b.1) (a.2 * b.2)) ≤
        min (min ((a.1 : ℝ) * b.1) (a.1 * b.2)) (min ((a.2 : ℝ) * b.1) (a.2 * b.2)) + D :=
      max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith
  have hru : ∀ z : ℚ, ((ruP z P : ℚ) : ℝ) ≤ z + 1 / (2 : ℝ) ^ P := by
    intro z
    have : ruP z P ≤ z + 1 / (2 : ℚ) ^ P := by
      unfold ruP
      rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
      exact (Int.ceil_lt_add_one _).le
    have := Rat.cast_le (K := ℝ) |>.mpr this
    push_cast at this; exact this
  have hrd : ∀ z : ℚ, (z : ℝ) - 1 / (2 : ℝ) ^ P ≤ ((rdP z P : ℚ) : ℝ) := by
    intro z
    have : z - 1 / (2 : ℚ) ^ P ≤ rdP z P := by
      unfold rdP
      rw [le_div_iff₀ (by positivity), sub_mul, one_div_mul_cancel (by positivity)]
      exact (Int.sub_one_lt_floor _).le
    have := Rat.cast_le (K := ℝ) |>.mpr this
    push_cast at this; exact this
  simp only [ivMul]
  have h1 := hru (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))
  have h2 := hrd (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)))
  push_cast at h1 h2 hmax ⊢
  have e2 : (2 : ℝ) / 2 ^ P = 1 / 2 ^ P + 1 / 2 ^ P := by ring
  rw [e2]
  linarith

end QuiverMutation.Dyadic
