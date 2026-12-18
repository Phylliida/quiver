import QuiverMutation.Plane.Free.Oracle

/-! # The signed bisection agrees with the Perron root on transported orders

We need more than existence in the sign-changing interval. Its width,
used in `Dyadic.rootCert_complete` for existence, actually isolates the
simple root. Here the derivative estimate in that proof is applied to an
arbitrary second root using Rolle, without a dominance assumption on it. -/
namespace QuiverMutation.Plane.Free
open Matrix Polynomial Dyadic Exact
variable {n : ℕ} {Q U L : Mat n} {r : ℝ}

private lemma close_zero {F : ℝ[X]} {x y c t : ℝ}
    (zx : F.eval x = 0) (zy : F.eval y = 0) (xy : x < y)
    (h : ∀ z ∈ Set.Icc x y, |F.derivative.eval z - F.derivative.eval t| ≤ c) :
    |F.derivative.eval t| ≤ c := by
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (fun v => F.eval v) xy F.continuousOn F.differentiableOn
  rw [Polynomial.deriv,zx,zy,sub_self,zero_div] at hz'
  have := h z ⟨hz.1.le,hz.2.le⟩
  rwa [hz',zero_sub,abs_neg] at this

set_option maxHeartbeats 900000 in
private theorem iso (hr : Root U r) {ρ : ℝ}
    (hmon : (Exact.realPoly (charL U)).Monic) (hdeg : (Exact.realPoly (charL U)).natDegree = n)
    (hroot : (Exact.realPoly (charL U)).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (Exact.realPoly (charL U)) = 0 → μ.re ≤ ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : ((Dyadic.phiU U).map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    (hS1 : (1 : ℚ) ≤ rhoS U) (hc : ∀ k, ∑ l, (|(Dyadic.phiU U) k l| : ℝ) ≤ ((rhoS U : ℚ) : ℝ))
    (hρS : ρ < ((rhoS U : ℚ) : ℝ)) (hρ1 : 1 < ρ)
    (hsimp : (Exact.realPoly (charL U)).derivative.eval ρ ≠ 0) : r = ρ := by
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
  have hG'ne : G' ≠ 0 := by
    intro h0; apply hsimp; rw [← hG'eval, h0, map_zero]
  have hLf : 1 ≤ |F.derivative.eval ρ| * (Exact.norm1 G' * SR ^ G'.natDegree) ^ (n - 1) := by
    have h := Exact.liouville_t 1 one_pos (Dyadic.phiU U) (pow_one ρ) hv0 hv hSR1 hc G'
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
  set Lf : ℚ := 1 / X1 ^ (n - 1) with hLfdef
  have hLfR : (Lf : ℝ) ≤ |F.derivative.eval ρ| := by
    rw [hLfdef];push_cast
    rw [div_le_iff₀ (by positivity)]
    exact hLf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX1R _) (abs_nonneg _))
  have hLfpos : (0 : ℝ) < Lf := by rw [hLfdef]; push_cast; positivity
  set L1 : ℚ := 1 / (2 * S ^ 2) ^ (n - 1) with hL1def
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
  have bound := bracket_spec (d := n) (q := 1) one_pos hmon hdeg hroot hdom hρ0
    (pow_one ρ) (kRho U) (lo := 0) (hi := S) (by simp; linarith) hρS
  let p := rhoBracket U (kRho U)
  have lo : (p.1:ℝ) ≤ ρ := bound.1
  have hi : ρ < (p.2:ℝ) := bound.2.1
  have width : p.2 - p.1 = S/2^kRho U := by have := bound.2.2;rw [sub_zero] at this;exact this
  have hw : ((p.2:ℝ)-p.1) * (CC:ℝ) * 4 < Lf := by
    have hpos : (0:ℚ) < L1 := by exact_mod_cast hL1pos
    have hpos' : (0:ℚ) < Lf := by exact_mod_cast hLfpos
    have le : 4 * S * CC / Lf < 2 ^ kRho U := by
      have t : 0 ≤ 4*S/L1 := by have : 0 ≤ S := by linarith
                                positivity
      linarith
    rw [div_lt_iff₀ hpos'] at le
    have w : (p.2-p.1)*CC*4 < Lf := by
      rw [width,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith
    exact_mod_cast w
  have lb : (p.1:ℝ)-((p.2:ℝ)-p.1) < r := by
    have e : ((p.1 - (p.2 - p.1) : ℚ) : ℝ) < r := hr.left
    push_cast at e;exact e
  have upro : r ≤ ρ := by
    by_contra! h
    have pos := (dominance_test hmon hroot hdom r).mpr h 0 (Nat.zero_le _)
    rw [coeff_comp_zero] at pos
    exact pos.ne' hr.root
  have hr1 := hr.one_lt
  have hS : ρ < SR := hρS
  change r = ρ
  apply upro.eq_or_lt.resolve_right
  intro lt
  have bd := close_zero (F:=F) (t:=ρ) (c:=(CC:ℝ)*(ρ-r)) hr.root hroot lt (fun z hz => by
    apply (hlip z (by linarith [hz.1]) (by linarith [hz.2])).trans
    exact mul_le_mul_of_nonneg_left (by rw [abs_le];constructor <;> linarith [hz.1,hz.2]) hCCnn)
  have sm := mul_le_mul_of_nonneg_left
    (show ρ-r ≤ ((p.2:ℝ)-p.1)*4 by linarith) hCCnn
  linarith

theorem Root.agrees (hr : Root U r) (hs : IsSkew Q) (hu : UpperLabelled Q)
    (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U) : r = sd.ρ := by
  obtain ⟨hmon,hdeg,hroot,hdom,⟨v,hv0,hv⟩,hS1,hc,hρS⟩ :=
    seed_oracle_inputs sd hg ht (coxP hs hu hg ht) (q := 1) one_pos (t := sd.ρ) (pow_one _)
  exact iso hr hmon hdeg hroot hdom hv0 hv hS1 hc hρS sd.one_lt (deriv_ne hs hu sd hg ht)

lemma transported_root (hs : IsSkew Q) (hu : UpperLabelled Q) (sd : SpectralData Q)
    (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U) : Root U sd.ρ := by
  obtain ⟨r,h⟩ := root_exists (rootCert_pos hs hu sd hg ht)
  rwa [← h.agrees hs hu sd hg ht]

end QuiverMutation.Plane.Free
