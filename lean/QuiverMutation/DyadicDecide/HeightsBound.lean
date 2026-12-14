import QuiverMutation.DyadicDecide.HeightsWidth

/-!
# The width of an enclosure of `_heights` is at most `cTot / 2^W` (every input; DYAD2)
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

lemma lnorm_nonneg (p : List ℤ) : 0 ≤ Exact.lnorm p := by
  unfold Exact.lnorm
  exact List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y)

lemma cPol_cast (S : ℕ) (p : List ℤ) :
    (cPol S p : ℝ) = (Exact.lnorm p : ℝ) * (p.length + 1) * (S : ℝ) ^ p.length := by
  unfold cPol
  have h : (((Exact.lnorm p).toNat : ℕ) : ℝ) = ((Exact.lnorm p : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (lnorm_nonneg p)]
  push_cast
  rw [h]

lemma tR_le_two (n : ℕ) : tR n ≤ 2 := by
  have h := tR_pow n
  have h1 : 1 ≤ tR n := by
    by_contra hc; push Not at hc
    have : tR n ^ (n + 1) < 1 := pow_lt_one₀ (tR_pos n).le hc (by omega)
    linarith
  calc tR n = tR n ^ 1 := (pow_one _).symm
    _ ≤ tR n ^ (n + 1) := pow_le_pow_right₀ h1 (by omega)
    _ = 2 := h

/-- **The width bound** for one enclosure. -/
theorem boundsAt_width (e : EO n) (pr : Fin n → List ℤ × List ℤ) (W : ℕ) (k : Fin n) :
    ((boundsAt e pr W k).2 : ℝ) - (boundsAt e pr W k).1 ≤ (cTot e pr : ℝ) / 2 ^ W := by
  set br := rhoBracket e.U (kW e W) with hbr
  obtain ⟨hlo0, hhiS, -⟩ := rhoBracket_facts e.U (kW e W)
  rw [← hbr] at hlo0 hhiS
  have hδ := bracket_width_le e W
  rw [← hbr] at hδ
  set S : ℕ := rowS (phiU e.U) with hSdef
  have hSR : ((rhoS e.U : ℚ) : ℝ) = (S : ℝ) := by rw [rhoS]; push_cast; rfl
  have hS1 : (1 : ℝ) ≤ S := by rw [← hSR]; exact_mod_cast one_le_rhoS e.U
  have h0 : (0 : ℝ) ≤ (br.1 : ℝ) := by exact_mod_cast hlo0
  have hhi : (br.2 : ℝ) ≤ S := by rw [← hSR]; exact_mod_cast hhiS
  have hδR : (br.2 : ℝ) - br.1 ≤ 1 / 2 ^ W := by
    have := Rat.cast_le (K := ℝ) |>.mpr hδ; push_cast at this; exact this
  have hlh : (br.1 : ℝ) ≤ br.2 := by
    have : (0 : ℚ) ≤ br.2 - br.1 := by
      rw [(rhoBracket_facts e.U (kW e W)).2.2]; exact div_nonneg (by unfold rhoS; positivity) (by positivity)
    have := Rat.cast_le (K := ℝ) |>.mpr this; push_cast at this; linarith
  set P := (pr k).1
  set Q := (pr k).2
  have hW : (0 : ℝ) < 2 ^ W := by positivity
  set ε : ℝ := 1 / 2 ^ W with hε
  have hε0 : 0 < ε := by positivity
  -- `Rho.bounds` of `P` and `Q`
  have wP := boundsAux_width br.1 br.2 hS1 h0 hlh hhi P 0
  have wQ := boundsAux_width br.1 br.2 hS1 h0 hlh hhi Q 0
  obtain ⟨aP1, aP2⟩ := boundsAux_abs br.1 br.2 hS1 h0 hlh hhi P 0
  simp only [zero_add, Nat.cast_zero] at wP wQ aP1 aP2
  have encP := boundsAux_spec br.1 br.2 h0 le_rfl hlh P 0
  have hPle : ((boundsAux br.1 br.2 0 P).1 : ℝ) ≤ (boundsAux br.1 br.2 0 P).2 := encP.1.trans encP.2
  -- `t`
  obtain ⟨ht1, ht2⟩ := tIv_spec n W
  have htwR : ((tIv n W).2 : ℝ) - (tIv n W).1 = ε := by
    have := congrArg (fun q : ℚ => (q : ℝ)) (tIv_width n W); push_cast at this; rw [hε]; exact this
  have ht0 := tR_pos n
  have ht2' := tR_le_two n
  have hW1 : ε ≤ 1 := by rw [hε, div_le_one hW]; exact one_le_pow₀ (by norm_num)
  have ha1 : |((tIv n W).1 : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have ha2 : |((tIv n W).2 : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have hiv := ivMul_width (tIv n W) (boundsP br.1 br.2 P) W ha1 ha2 aP1 aP2 (by linarith) hPle
  rw [htwR, show (2 : ℝ) / 2 ^ W = 2 * ε by rw [hε]; ring] at hiv
  -- assemble
  have hP0 : (0 : ℝ) ≤ Exact.lnorm P := by exact_mod_cast lnorm_nonneg P
  have hQ0 : (0 : ℝ) ≤ Exact.lnorm Q := by exact_mod_cast lnorm_nonneg Q
  have hSP : (0 : ℝ) ≤ (S : ℝ) ^ P.length := by positivity
  have hSQ : (0 : ℝ) ≤ (S : ℝ) ^ Q.length := by positivity
  have wP' : ((boundsAux br.1 br.2 0 P).2 : ℝ) - (boundsAux br.1 br.2 0 P).1 ≤
      (Exact.lnorm P : ℝ) * P.length * (S : ℝ) ^ P.length * ε :=
    wP.trans (mul_le_mul_of_nonneg_left hδR (by positivity))
  have wQ' : ((boundsAux br.1 br.2 0 Q).2 : ℝ) - (boundsAux br.1 br.2 0 Q).1 ≤
      (Exact.lnorm Q : ℝ) * Q.length * (S : ℝ) ^ Q.length * ε :=
    wQ.trans (mul_le_mul_of_nonneg_left hδR (by positivity))
  have hk : (4 * cPol S P + cPol S Q + 2 : ℝ) ≤ (cTot e pr : ℝ) := by
    have := Finset.single_le_sum (f := fun j => (4 * cPol (rowS (phiU e.U)) (pr j).1 +
      cPol (rowS (phiU e.U)) (pr j).2 + 2 : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    unfold cTot
    exact_mod_cast this
  rw [cPol_cast, cPol_cast] at hk
  have hfinal : 3 * ((Exact.lnorm P : ℝ) * P.length * (S : ℝ) ^ P.length * ε) +
      (Exact.lnorm P : ℝ) * (S : ℝ) ^ P.length * ε + 2 * ε +
      (Exact.lnorm Q : ℝ) * Q.length * (S : ℝ) ^ Q.length * ε ≤ (cTot e pr : ℝ) / 2 ^ W := by
    rw [div_eq_mul_one_div, ← hε]
    have : 3 * ((Exact.lnorm P : ℝ) * P.length * (S : ℝ) ^ P.length) + (Exact.lnorm P : ℝ) * (S : ℝ) ^ P.length +
        2 + (Exact.lnorm Q : ℝ) * Q.length * (S : ℝ) ^ Q.length ≤ (cTot e pr : ℝ) := by
      refine le_trans ?_ hk
      have hlP : (0 : ℝ) ≤ P.length := by positivity
      nlinarith [mul_nonneg hP0 hSP, mul_nonneg hQ0 hSQ, mul_nonneg (mul_nonneg hP0 hSP) hlP]
    nlinarith
  simp only [boundsAt, boundsP] at hiv ⊢
  push_cast at hiv ⊢
  have h3 : (3 : ℝ) * ((((boundsAux br.1 br.2 0 P).2 : ℚ) : ℝ) - (boundsAux br.1 br.2 0 P).1) ≤
      3 * ((Exact.lnorm P : ℝ) * P.length * (S : ℝ) ^ P.length * ε) :=
    mul_le_mul_of_nonneg_left wP' (by norm_num)
  have hBm : (Exact.lnorm P : ℝ) * (S : ℝ) ^ P.length * ε = (Exact.lnorm P : ℝ) * (S : ℝ) ^ P.length * ε := rfl
  linarith

end QuiverMutation.Dyadic
