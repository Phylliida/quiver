import QuiverMutation.DyadicDecide.Exact

/-!
# Completeness of the root certificate (DYAD2)

At an order carrying a frame of a connected wild acyclic quiver (the hypotheses of `seed_oracle_inputs`), the root
certificate `rootCert U` of `exactOrder` passes:
* the bracket `[lo, hi]` of `ρ` has width `w = S/2^k` (`Exact.bracket_spec`), `a = lo − w`, so `ρ − a ∈ [w, 2w]`;
* `ρ − 1 ≥ (2S)^{-(n-1)}` (Liouville, `Exact.liouville_t` with `G = X − 1`), so `a ≥ 1`;
* `f'(ρ) ≥ Lf > 0` (simple root; positive because all coefficients of `f(x + X)` are positive for `x > ρ`,
  `Exact.dominance_test`; Liouville for the size) and `f'` is `C`-Lipschitz on `[0, S]` (`Exact.eval_sub_le`), so
  `f < 0` on `[ρ − Lf/C, ρ)` by the mean value theorem, in particular `f(a) < 0`;
* `f(hi) > 0` (constant coefficient of `f(hi + X)`, `dominance_test`).
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

/-! ### The derivative of a coefficient list -/

lemma getD_derivL (f : List ℤ) (k : ℕ) :
    (derivL f).getD k 0 = ((k + 1 : ℕ) : ℤ) * f.getD (k + 1) 0 := by
  unfold derivL
  by_cases hk : k < f.length - 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    rw [List.getD_eq_default _ _ (by omega), mul_zero]

lemma toPoly_derivL (f : List ℤ) : LP.toPoly (derivL f) = derivative (LP.toPoly f) := by
  ext k
  rw [LP.coeff_toPoly, coeff_derivative, LP.coeff_toPoly, getD_derivL]
  push_cast; ring

lemma realPoly_derivL (f : List ℤ) : Exact.realPoly (derivL f) = derivative (Exact.realPoly f) := by
  rw [Exact.realPoly, Exact.realPoly, toPoly_derivL, derivative_map]

/-! ### Negativity just below a simple root -/

/-- **Mean value step**: if `F(ρ) = 0`, `F'(ρ) ≥ Lf > 0` and `F'` is `C`-Lipschitz on `[a, ρ]` with
`C (ρ − a) < Lf`, then `F(a) < 0`. -/
lemma eval_neg_below {F : ℝ[X]} {ρ a C Lf : ℝ} (hroot : F.eval ρ = 0) (hd : Lf ≤ F.derivative.eval ρ)
    (hlip : ∀ x ∈ Set.Icc a ρ, |F.derivative.eval x - F.derivative.eval ρ| ≤ C * |x - ρ|)
    (haρ : a < ρ) (hsmall : C * (ρ - a) < Lf) : F.eval a < 0 := by
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (fun x => F.eval x) haρ F.continuousOn F.differentiableOn
  rw [Polynomial.deriv, hroot] at hξd
  have hl := hlip ξ ⟨hξ.1.le, hξ.2.le⟩
  have habs : |ξ - ρ| = ρ - ξ := by rw [abs_sub_comm, abs_of_pos (by linarith [hξ.2])]
  rw [habs] at hl
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have : 0 ≤ C * (ρ - ξ) := (abs_nonneg _).trans hl
    nlinarith [hξ.2]
  have hpos : 0 < F.derivative.eval ξ := by
    have h1 := (abs_le.1 hl).1
    have h2 : C * (ρ - ξ) ≤ C * (ρ - a) := mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hC
    linarith
  rw [hξd] at hpos
  have hρa : 0 < ρ - a := by linarith
  have := (div_pos_iff.1 hpos)
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
  · linarith
  · linarith

/-! ### The certificate passes -/

lemma coeff_comp_zero (F : ℝ[X]) (x : ℝ) : (F.comp (C x + X)).coeff 0 = F.eval x := by
  rw [add_comm, ← taylor_apply, taylor_coeff_zero]

lemma coeff_comp_one (F : ℝ[X]) (x : ℝ) : (F.comp (C x + X)).coeff 1 = F.derivative.eval x := by
  rw [add_comm, ← taylor_apply, taylor_coeff_one]

lemma natDegree_comp_shift (F : ℝ[X]) (x : ℝ) : (F.comp (C x + X)).natDegree = F.natDegree := by
  rw [natDegree_comp]
  have : (C x + X : ℝ[X]).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C _
  rw [this, mul_one]

lemma norm1_X_sub_one : Exact.norm1 (X - C (1 : ℤ)) = 2 := by
  unfold Exact.norm1
  rw [natDegree_X_sub_C, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X, coeff_one]; norm_num

/-- **Completeness of the root certificate** at an order whose `Φ` has a dominant simple root `ρ > 1` with an
eigenvector (the conclusions of `seed_oracle_inputs`). -/
theorem rootCert_complete {U : Mat n} {ρ : ℝ}
    (hmon : (Exact.realPoly (charL U)).Monic) (hdeg : (Exact.realPoly (charL U)).natDegree = n)
    (hroot : (Exact.realPoly (charL U)).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (Exact.realPoly (charL U)) = 0 → μ.re ≤ ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : ((phiU U).map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    (hS1 : (1 : ℚ) ≤ rhoS U) (hc : ∀ k, ∑ l, (|(phiU U) k l| : ℝ) ≤ ((rhoS U : ℚ) : ℝ))
    (hρS : ρ < ((rhoS U : ℚ) : ℝ)) (hρ1 : 1 < ρ)
    (hsimp : (Exact.realPoly (charL U)).derivative.eval ρ ≠ 0) : rootCert U = true := by
  set F := Exact.realPoly (charL U) with hFdef
  set S : ℚ := rhoS U with hSdef
  set SR : ℝ := (S : ℝ) with hSR
  have hSR1 : (1 : ℝ) ≤ SR := by rw [hSR]; exact_mod_cast hS1
  have hρ0 : 0 < ρ := by linarith
  set g := derivL (charL U) with hgdef
  set G' : ℤ[X] := LP.toPoly g with hG'def
  have hG'eval : ∀ x : ℝ, aeval x G' = F.derivative.eval x := fun x => by
    rw [hFdef, ← realPoly_derivL, eval_realPoly, LP.eval_eq]
  -- the Liouville bounds
  have hn1 : 1 * n - 1 = n - 1 := by omega
  have hL1 : 1 ≤ |ρ - 1| * (2 * SR) ^ (n - 1) := by
    have h := Exact.liouville_t 1 one_pos (phiU U) (pow_one ρ) hv0 hv hSR1 hc (X - C (1 : ℤ))
      (by simp; linarith)
    rw [norm1_X_sub_one, natDegree_X_sub_C, pow_one, hn1] at h
    simpa using h
  have hG'ne : G' ≠ 0 := by
    intro h0; apply hsimp; rw [← hG'eval, h0, map_zero]
  have hLf : 1 ≤ |F.derivative.eval ρ| * (Exact.norm1 G' * SR ^ G'.natDegree) ^ (n - 1) := by
    have h := Exact.liouville_t 1 one_pos (phiU U) (pow_one ρ) hv0 hv hSR1 hc G'
      (by rw [hG'eval]; exact hsimp)
    rwa [hG'eval, hn1] at h
  -- the constants of `kRho`
  set X1 : ℚ := (Exact.lnorm g : ℚ) * S ^ g.length with hX1
  have hnorm : Exact.norm1 G' ≤ (Exact.lnorm g : ℝ) := Exact.norm1_toPoly_le g
  have hdegG : G'.natDegree ≤ g.length := Exact.natDegree_toPoly_le g
  have hn1G : 1 ≤ Exact.norm1 G' := Exact.norm1_ge_one hG'ne
  have hX1R : Exact.norm1 G' * SR ^ G'.natDegree ≤ (X1 : ℝ) := by
    rw [hX1]; push_cast
    exact mul_le_mul hnorm (pow_le_pow_right₀ hSR1 hdegG) (by positivity) (by linarith)
  have hX1pos : (1 : ℝ) ≤ X1 := by
    have : 1 ≤ Exact.norm1 G' * SR ^ G'.natDegree := one_le_mul_of_one_le_of_one_le hn1G (one_le_pow₀ hSR1)
    linarith
  -- `n ≥ 1`
  have hn : 1 ≤ n := by
    by_contra h0
    have hd0 : F.natDegree = 0 := by rw [hdeg]; omega
    have := (Polynomial.Monic.natDegree_eq_zero hmon).1 hd0
    rw [Polynomial.IsRoot.def, this, eval_one] at hroot
    exact one_ne_zero hroot
  -- `f'(ρ) > 0`
  have hderpos : 0 < F.derivative.eval ρ := by
    rcases lt_or_gt_of_ne hsimp with hneg | hpos
    · exfalso
      have hopen : IsOpen {x : ℝ | F.derivative.eval x < 0} :=
        isOpen_lt F.derivative.continuous continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ρ hneg
      have hx : ρ + ε / 2 ∈ Metric.ball ρ ε := by
        rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith
      have hneg' : F.derivative.eval (ρ + ε / 2) < 0 := hball hx
      have hcp := (Exact.dominance_test hmon hroot hdom (ρ + ε / 2)).2 (by linarith)
      have h1 := hcp 1 (by rw [natDegree_comp_shift, hdeg]; omega)
      rw [coeff_comp_one] at h1
      linarith
    · exact hpos
  set Lf : ℚ := 1 / X1 ^ (n - 1) with hLfdef
  have hLfR : (Lf : ℝ) ≤ F.derivative.eval ρ := by
    rw [hLfdef]; push_cast
    rw [abs_of_pos hderpos] at hLf
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ F.derivative.eval ρ * (Exact.norm1 G' * SR ^ G'.natDegree) ^ (n - 1) := hLf
      _ ≤ F.derivative.eval ρ * (X1 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX1R _) hderpos.le
  have hLfpos : (0 : ℝ) < Lf := by rw [hLfdef]; push_cast; positivity
  set L1 : ℚ := 1 / (2 * S ^ 2) ^ (n - 1) with hL1def
  have hL1R : (L1 : ℝ) ≤ ρ - 1 := by
    rw [hL1def]; push_cast
    rw [abs_of_pos (by linarith)] at hL1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ (ρ - 1) * (2 * SR) ^ (n - 1) := hL1
      _ ≤ (ρ - 1) * (2 * SR ^ 2) ^ (n - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
  have hL1pos : (0 : ℝ) < L1 := by rw [hL1def]; push_cast; positivity
  set CC : ℚ := (g.length : ℚ) * X1 with hCC
  -- the Lipschitz bound for `f'` on `[0, S]`
  have hlip : ∀ x : ℝ, 0 ≤ x → x ≤ SR →
      |F.derivative.eval x - F.derivative.eval ρ| ≤ (CC : ℝ) * |x - ρ| := by
    intro x hx0 hxS
    have h := Exact.eval_sub_le G' hSR1 (by rw [abs_of_nonneg hx0]; exact hxS)
      (by rw [abs_of_pos hρ0]; exact hρS.le)
    rw [hG'eval, hG'eval] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hCC]; push_cast
    calc (G'.natDegree : ℝ) * Exact.norm1 G' * SR ^ G'.natDegree
        = (G'.natDegree : ℝ) * (Exact.norm1 G' * SR ^ G'.natDegree) := by ring
      _ ≤ (g.length : ℝ) * (X1 : ℝ) :=
          mul_le_mul (by exact_mod_cast hdegG) hX1R (by positivity) (by positivity)
  have hCCnn : (0 : ℝ) ≤ CC := by rw [hCC]; push_cast; positivity
  have hk : 4 * S * CC / Lf + 4 * S / L1 < 2 ^ kRho U := by
    have h1 : (⌈4 * S * CC / Lf + 4 * S / L1⌉₊ : ℚ) < 2 ^ kRho U := by
      have h2 : ⌈4 * S * CC / Lf + 4 * S / L1⌉₊ < 2 ^ (Nat.size ⌈4 * S * CC / Lf + 4 * S / L1⌉₊ + 1) := by
        have := Nat.lt_size_self ⌈4 * S * CC / Lf + 4 * S / L1⌉₊
        rw [pow_succ]; omega
      exact_mod_cast h2
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hbr : ∀ k : ℕ, _ := fun k => Exact.bracket_spec (d := n) (q := 1) one_pos hmon hdeg hroot hdom hρ0
    (pow_one ρ) k (lo := 0) (hi := S) (by simp; linarith) hρS
  clear_value F S SR g G' X1 Lf L1 CC
  -- the bracket, for any precision `k` with enough bits
  have key : ∀ k : ℕ, 4 * S * CC / Lf + 4 * S / L1 < 2 ^ k →
      (1 ≤ (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1 -
          ((Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).2 -
            (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1) ∧
        (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1 -
          ((Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).2 -
            (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1) ≤
          (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).2) ∧
      LP.eval ((Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1 -
          ((Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).2 -
            (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).1)) ((charL U).map (Int.cast : ℤ → ℚ)) < 0 ∧
      0 < LP.eval (Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k).2 ((charL U).map (Int.cast : ℤ → ℚ)) := by
    intro k hk
    have hevq : ∀ x : ℚ, ((LP.eval x ((charL U).map (Int.cast : ℤ → ℚ)) : ℚ) : ℝ) = F.eval (x : ℝ) := by
      intro x; rw [eval_map_cast, Exact.eval_cast, hFdef, eval_realPoly]
    obtain ⟨hb1, hb2, hb3⟩ := hbr k
    clear hbr hX1 hLfdef hL1def hCC hgdef hG'def hSdef hFdef hSR hLf hL1 hG'eval
    generalize Exact.bisect (Exact.rootTest (charL U) n 1) 0 S k = p at hb1 hb2 hb3 ⊢
    have hb3' : p.2 - p.1 = S / 2 ^ k := by rw [hb3, sub_zero]
    have hS0 : (0 : ℚ) < S := by linarith
    have h2k : (0 : ℚ) < 2 ^ k := by positivity
    have hwk : S / 2 ^ k * (4 * CC / Lf + 4 / L1) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one h2k]
      calc S * (4 * CC / Lf + 4 / L1) = 4 * S * CC / Lf + 4 * S / L1 := by ring
        _ < 2 ^ k := hk
    set wR : ℝ := ((S / 2 ^ k : ℚ) : ℝ) with hwR
    have hwpos : 0 < wR := by rw [hwR]; exact_mod_cast div_pos hS0 h2k
    have hk' : wR * (4 * CC / Lf + 4 / L1) < 1 := by rw [hwR]; exact_mod_cast hwk
    have hw1 : wR * (4 * CC / Lf) < 1 := by
      have : (0 : ℝ) ≤ wR * (4 / L1) := by positivity
      nlinarith
    have hw2 : wR * (4 / L1) < 1 := by
      have : (0 : ℝ) ≤ wR * (4 * CC / Lf) := by positivity
      nlinarith
    have hwCC : 4 * wR * CC < Lf := by
      have := hw1; rw [mul_div_assoc', div_lt_one hLfpos] at this; linarith
    have hwL1 : 4 * wR < L1 := by
      have := hw2; rw [mul_div_assoc', div_lt_one hL1pos] at this; linarith
    have hhilo : ((p.2 : ℚ) : ℝ) - (p.1 : ℝ) = wR := by rw [hwR, ← hb3']; push_cast; ring
    -- the certificate point
    have haR : ((p.1 - (p.2 - p.1) : ℚ) : ℝ) = (p.1 : ℝ) - wR := by push_cast; linarith
    have hρa1 : wR ≤ ρ - ((p.1 - (p.2 - p.1) : ℚ) : ℝ) := by rw [haR]; linarith
    have hρa2 : ρ - ((p.1 - (p.2 - p.1) : ℚ) : ℝ) < 2 * wR := by rw [haR]; linarith
    have ha1 : (1 : ℝ) ≤ ((p.1 - (p.2 - p.1) : ℚ) : ℝ) := by linarith
    have hFa : F.eval ((p.1 - (p.2 - p.1) : ℚ) : ℝ) < 0 := by
      refine eval_neg_below hroot hLfR (fun x hx => hlip x (by linarith [hx.1]) (by linarith [hx.2]))
        (by linarith) ?_
      calc (CC : ℝ) * (ρ - ((p.1 - (p.2 - p.1) : ℚ) : ℝ)) ≤ CC * (2 * wR) :=
            mul_le_mul_of_nonneg_left hρa2.le hCCnn
        _ < Lf := by linarith
    have hFhi : 0 < F.eval (p.2 : ℝ) := by
      have hcp := (Exact.dominance_test hmon hroot hdom (p.2 : ℝ)).2 hb2
      have h0 := hcp 0 (Nat.zero_le _)
      rwa [coeff_comp_zero] at h0
    -- the rational checks
    have c1 : (1 : ℚ) ≤ p.1 - (p.2 - p.1) := by exact_mod_cast ha1
    have c2 : p.1 - (p.2 - p.1) ≤ p.2 := by
      have : ((p.1 - (p.2 - p.1) : ℚ) : ℝ) ≤ p.2 := by rw [haR]; linarith
      exact_mod_cast this
    have c3 : LP.eval (p.1 - (p.2 - p.1)) ((charL U).map (Int.cast : ℤ → ℚ)) < 0 := by
      have := hevq (p.1 - (p.2 - p.1)); rw [← this] at hFa; exact Rat.cast_lt_zero.1 hFa
    have c4 : 0 < LP.eval p.2 ((charL U).map (Int.cast : ℤ → ℚ)) := by
      have := hevq p.2; rw [← this] at hFhi; exact Rat.cast_pos.1 hFhi
    exact ⟨⟨c1, c2⟩, c3, c4⟩
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := key (kRho U) hk
  have hrb : rhoBracket U (kRho U) = Exact.bisect (Exact.rootTest (charL U) n 1) 0 S (kRho U) := by
    rw [hSdef]; rfl
  unfold rootCert
  rw [hrb]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩

end QuiverMutation.Dyadic
