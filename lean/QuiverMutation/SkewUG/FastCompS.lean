import QuiverMutation.SkewUG.TailCompS

/-!
# Completeness of the affine fast path (SKEWAFF)

**`fastS_complete`**: on affine data `AffDataS R e δ0` (`δ0` primitive) at negative level `Σ δ0_a P_a < 0`, the
fast path returns the fired totals of a sort of `P`: a positive play `w0` after which all positions are
nonpositive.

Proof: the null vector and the shear words are computed exactly (`nullV_eq`, `shearOf_spec`); the prefix is
accepted (`prefixTot_eq`) and shifts `P` by `|ℓ| Σ s_a k_a r_a` (`play_prefixW`); the coefficients satisfy
`Σ_a cvS_a r_a = Σδ0 P - ℓ` (`cv_identity`); hence the roots positive after the prefix have height
`≤ 2 m K Dcap` (`tail_ht_le`; residuals `|ρ_a| ≤ k_a/2`, pairings `≤ 4`), so the tail fits its fuel
(`card_box`, `tailT_complete`). Signed preliminary words (`isAct_wordS`) and actual positivity at `t = 1/|ℓ|`
(`Qfam_actualS`) identify prefix + tail with a sort of `P`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

/-! ### The prefix -/

lemma prefix_foldl (hA : AffDataS R e δ0) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (s : Fin (m - 1) → ℤ)
    (p β : Fin m → ℤ) : ∀ (L : List (Fin (m - 1))) (E : List (Fin m)),
      L.foldl (fun acc a => acc.bind fun t =>
        (spowTot R (W a) (s a) t.2.1).bind fun r =>
          (spowTot R (W a) (s a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2))
        (some (regG R.transpose p E, playG R.transpose p E, playG R.transpose β E)) =
      some (regG R.transpose p (E ++ (L.map fun a => spowW (W a) (s a)).flatten),
        playG R.transpose p (E ++ (L.map fun a => spowW (W a) (s a)).flatten),
        playG R.transpose β (E ++ (L.map fun a => spowW (W a) (s a)).flatten)) := by
  intro L
  induction L with
  | nil => intro E; simp
  | cons a L ih =>
    intro E
    simp only [List.foldl_cons, Option.bind_some, spowTot_eq hA (hW a), Option.map_some]
    have := ih (E ++ spowW (W a) (s a))
    rw [← regG_append, ← playG_append, ← playG_append]
    rw [this]
    simp [List.append_assoc]

lemma prefixTot_eq (hA : AffDataS R e δ0) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (s : Fin (m - 1) → ℤ)
    (p β : Fin m → ℤ) :
    prefixTot R W s p β = some (regG R.transpose p (prefixW W s), playG R.transpose p (prefixW W s),
      playG R.transpose β (prefixW W s)) := by
  have := prefix_foldl hA W kk hW s p β (List.finRange (m - 1)) []
  simp only [List.nil_append] at this
  unfold prefixTot prefixW
  rw [← this]
  simp [regG]

lemma play_flat (hA : AffDataS R e δ0) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (s : Fin (m - 1) → ℤ) :
    ∀ (L : List (Fin (m - 1))) (q : Fin m → ℤ),
      playG R.transpose q ((L.map fun a => spowW (W a) (s a)).flatten) =
        fun j => q j - (L.map fun a => s a * kk a * R (emb a) j).sum * evG q δ0 := by
  intro L
  induction L with
  | nil => intro q; funext j; simp
  | cons a L ih =>
    intro q
    simp only [List.map_cons, List.flatten_cons]
    rw [playG_append, play_spowW hA (hW a), ih]
    funext j
    have hl : evG (fun j => q j - s a * kk a * R (emb a) j * evG q δ0) δ0 = evG q δ0 := by
      have : (fun j => q j - s a * kk a * R (emb a) j * evG q δ0) =
          q + (-(s a * kk a * evG q δ0)) • fun j => R (emb a) j := by
        funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, evG_fadd, evG_fsmul, evG_row hA, mul_zero, add_zero]
    rw [hl, List.sum_cons]
    ring

lemma play_prefixW (hA : AffDataS R e δ0) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (s : Fin (m - 1) → ℤ)
    (q : Fin m → ℤ) :
    playG R.transpose q (prefixW W s) = fun j => q j - (∑ a, s a * kk a * R (emb a) j) * evG q δ0 := by
  unfold prefixW
  rw [play_flat hA W kk hW s]
  funext j
  rw [Fin.sum_univ_def]

/-! ### The coefficients -/

lemma cv_identity (hA : AffDataS R e δ0) (hm : 0 < m) {P : Fin m → ℤ} (cvS : Fin (m - 1) → ℚ)
    (hcv : ∀ i, ∑ a, subAT R i a * cvS a =
      (((∑ a, δ0 a) * P (emb i) - ∑ a, δ0 a * P a : ℤ) : ℚ)) (j : Fin m) :
    ∑ a, cvS a * R (emb a) j = (((∑ a, δ0 a) * P j - ∑ a, δ0 a * P a : ℤ) : ℚ) := by
  set u : Fin m → ℚ := fun j => ∑ a, cvS a * R (emb a) j - (((∑ a, δ0 a) * P j - ∑ a, δ0 a * P a : ℤ) : ℚ)
  have hu : ∀ i : Fin (m - 1), u (emb i) = 0 := by
    intro i
    simp only [u, ← hcv i, subAT]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hA1 : ∑ j, (δ0 j : ℚ) * (∑ a, cvS a * R (emb a) j) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h' : ((∑ y, R (emb a) y * δ0 y : ℤ) : ℚ) = 0 := by exact_mod_cast hA.null (emb a)
    push_cast at h'
    rw [show ∑ y, (δ0 y : ℚ) * (cvS a * R (emb a) y) = cvS a * ∑ y, (R (emb a) y : ℚ) * δ0 y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, h', mul_zero]
  have hA2 : ∑ j, (δ0 j : ℚ) * ((((∑ a, δ0 a) * P j - ∑ a, δ0 a * P a : ℤ)) : ℚ) = 0 := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ j, (δ0 j : ℚ) * ((∑ a, (δ0 a : ℚ)) * P j) = (∑ a, (δ0 a : ℚ)) * ∑ j, (δ0 j : ℚ) * P j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← Finset.sum_mul]
    ring
  have hsum : ∑ j, (δ0 j : ℚ) * u j = 0 := by
    simp only [u, mul_sub, Finset.sum_sub_distrib, hA1, hA2, sub_zero]
  rw [sum_split hm] at hsum
  simp only [hu, mul_zero, Finset.sum_const_zero, zero_add] at hsum
  have hl : (δ0 (lastF hm) : ℚ) ≠ 0 := by exact_mod_cast (hA.pos _).ne'
  have hlast : u (lastF hm) = 0 := (mul_eq_zero.1 hsum).resolve_left hl
  by_cases hj : j.val < m - 1
  · have hj' := hu ⟨j.val, hj⟩
    have e : (emb ⟨j.val, hj⟩ : Fin m) = j := Fin.ext rfl
    rw [e] at hj'
    exact sub_eq_zero.1 hj'
  · have : j = lastF hm := Fin.ext (by simp only [lastF]; have := j.isLt; omega)
    rw [this]; exact sub_eq_zero.1 hlast

/-! ### Heights of roots positive after the prefix -/

/-- **The tail is short**: roots positive after the prefix have bounded height. -/
lemma tail_ht_le (hA : AffDataS R e δ0) (hm : 0 < m) {P : Fin m → ℤ} {ℓ Sd : ℤ} (hℓ : ℓ = ∑ a, δ0 a * P a)
    (hSd : Sd = ∑ a, δ0 a) (hl0 : ℓ < 0) (hSdle : Sd ≤ Dcap m)
    (cvS : Fin (m - 1) → ℚ) (hcv : ∀ j, ∑ a, cvS a * R (emb a) j = ((Sd * P j - ℓ : ℤ) : ℚ))
    (kk : Fin (m - 1) → ℤ) (hk1 : ∀ a, 1 ≤ kk a) (hkK : ∀ a, kk a ≤ Kper m)
    (s : Fin (m - 1) → ℤ) (hs : ∀ a, s a = -round (cvS a / ((Sd * kk a * (-ℓ) : ℤ) : ℚ)))
    (p' : Fin m → ℤ) (hp' : p' = fun j => P j - (∑ a, s a * kk a * R (emb a) j) * ℓ)
    {z : Fin m → ℤ} (hz : z ∈ Spos R) (hzp : 0 ≤ ∑ j, z j * p' j) :
    ht z ≤ 2 * m * Kper m * Dcap m := by
  obtain ⟨hzr, hz0⟩ := hz
  have hSd0 : 0 < Sd := by
    rw [hSd]; exact Finset.sum_pos (fun a _ => hA.pos a) ⟨lastF hm, Finset.mem_univ _⟩
  set Lp : ℤ := -ℓ with hLp
  have hLp0 : 0 < Lp := by omega
  have hSdq : (0 : ℚ) < Sd := by exact_mod_cast hSd0
  have hLpq : (0 : ℚ) < Lp := by exact_mod_cast hLp0
  have hD : ∀ a, (0 : ℚ) < (Sd * Lp * kk a : ℚ) := by
    intro a
    have : (0 : ℚ) < kk a := by exact_mod_cast (by have := hk1 a; omega : (0 : ℤ) < kk a)
    exact mul_pos (mul_pos hSdq hLpq) this
  set pc : Fin (m - 1) → ℤ := fun a => pairC R z (emb a) with hpc
  have hpc4 : ∀ a, |pc a| ≤ 4 := fun a => abs_pair_le4 hA hzr (emb a)
  -- `Σ z P` through the coefficients
  have hzP : (Sd : ℚ) * ∑ j, (z j : ℚ) * P j = ∑ a, cvS a * pc a + ℓ * ht z := by
    have : ∀ j, (Sd : ℚ) * P j = ∑ a, cvS a * R (emb a) j + ℓ := by
      intro j; rw [hcv j]; push_cast; ring
    rw [Finset.mul_sum]
    simp only [show ∀ j, (Sd : ℚ) * ((z j : ℚ) * P j) = (z j : ℚ) * ((Sd : ℚ) * P j) from fun j => by ring, this,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hpc, pairC, ht]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  -- `Σ z p'`
  have hint : (∑ j, z j * p' j) = ∑ j, z j * P j + Lp * ∑ a, s a * kk a * pc a := by
    rw [hp']
    simp only [mul_sub, Finset.sum_sub_distrib, hLp, hpc, pairC]
    have : ∑ j, z j * ((∑ a, s a * kk a * R (emb a) j) * ℓ) =
        ℓ * ∑ a, s a * kk a * ∑ j, R (emb a) j * z j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hzp' : ((∑ j, z j * p' j : ℤ) : ℚ) = ∑ j, (z j : ℚ) * P j + Lp * ∑ a, (s a * kk a : ℚ) * pc a := by
    rw [hint]; push_cast; ring
  -- residuals
  have hres : ∀ a, |cvS a + (Sd * Lp * kk a : ℚ) * s a| ≤ (Sd * Lp * kk a : ℚ) / 2 := by
    intro a
    set t := cvS a / ((Sd * kk a * (-ℓ) : ℤ) : ℚ) with ht'
    have hden' : ((Sd * kk a * (-ℓ) : ℤ) : ℚ) = (Sd * Lp * kk a : ℚ) := by rw [hLp]; push_cast; ring
    have hkq : (kk a : ℚ) ≠ 0 := by exact_mod_cast (by have := hk1 a; omega : kk a ≠ 0)
    have hcvt : cvS a = (Sd * Lp * kk a : ℚ) * t := by
      rw [ht', hden']; field_simp [(hD a).ne']
    have hsa : (s a : ℚ) = -(round t : ℚ) := by rw [hs a, Int.cast_neg]
    rw [hsa, hcvt]
    rw [show (Sd * Lp * kk a : ℚ) * t + (Sd * Lp * kk a : ℚ) * -(round t : ℚ) =
      (Sd * Lp * kk a : ℚ) * (t - round t) by ring, abs_mul, abs_of_pos (hD a)]
    have := abs_sub_round t
    have := hD a
    nlinarith
  -- combine
  have key : (Lp : ℚ) * ht z ≤ ∑ a, (Sd * Lp * kk a : ℚ) / 2 * 4 := by
    have h0 : (0 : ℚ) ≤ (Sd : ℚ) * ((∑ j, z j * p' j : ℤ) : ℚ) := by
      have : (0 : ℚ) ≤ ((∑ j, z j * p' j : ℤ) : ℚ) := by exact_mod_cast hzp
      exact mul_nonneg hSdq.le this
    rw [hzp', mul_add, hzP] at h0
    have e1 : (∑ a, cvS a * pc a + ℓ * ht z) + Sd * (Lp * ∑ a, (s a * kk a : ℚ) * pc a) =
        ∑ a, (cvS a + (Sd * Lp * kk a : ℚ) * s a) * pc a - Lp * ht z := by
      have hl : (ℓ : ℚ) = -Lp := by rw [hLp]; push_cast; ring
      rw [hl]
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have : ∀ a, (Sd : ℚ) * (Lp * ((s a * kk a : ℚ) * pc a)) = (Sd * Lp * kk a : ℚ) * s a * pc a :=
        fun a => by ring
      simp only [this]
      ring
    rw [e1] at h0
    have h2 : ∑ a, (cvS a + (Sd * Lp * kk a : ℚ) * s a) * pc a ≤ ∑ a, (Sd * Lp * kk a : ℚ) / 2 * 4 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h4 : |(pc a : ℚ)| ≤ 4 := by exact_mod_cast hpc4 a
      calc (cvS a + (Sd * Lp * kk a : ℚ) * s a) * pc a ≤ |(cvS a + (Sd * Lp * kk a : ℚ) * s a) * pc a| :=
            le_abs_self _
        _ = |cvS a + (Sd * Lp * kk a : ℚ) * s a| * |(pc a : ℚ)| := abs_mul _ _
        _ ≤ (Sd * Lp * kk a : ℚ) / 2 * 4 :=
            mul_le_mul (hres a) h4 (abs_nonneg _) (by have := hD a; linarith)
    linarith
  have hKq : (0 : ℚ) ≤ Kper m := by positivity
  have hK : ∑ a : Fin (m - 1), (Sd * Lp * kk a : ℚ) / 2 * 4 ≤ (m : ℚ) * (2 * Sd * Lp * Kper m) := by
    calc ∑ a : Fin (m - 1), (Sd * Lp * kk a : ℚ) / 2 * 4 ≤ ∑ a : Fin (m - 1), (2 * Sd * Lp * Kper m : ℚ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have : (kk a : ℚ) ≤ Kper m := by exact_mod_cast hkK a
          have : (0 : ℚ) < Sd * Lp := mul_pos hSdq hLpq
          nlinarith
      _ = ((m - 1 : ℕ) : ℚ) * (2 * Sd * Lp * Kper m) := by simp
      _ ≤ (m : ℚ) * (2 * Sd * Lp * Kper m) := by
          apply mul_le_mul_of_nonneg_right _ (by have := mul_pos hSdq hLpq; nlinarith)
          exact_mod_cast Nat.sub_le m 1
  have hfin : (Lp : ℚ) * ht z ≤ (Lp : ℚ) * (2 * m * Kper m * Dcap m) := by
    have : (Sd : ℚ) ≤ Dcap m := by exact_mod_cast hSdle
    have hm0 : (0 : ℚ) ≤ (m : ℚ) * 2 * Lp * Kper m := by
      have : (0 : ℚ) ≤ (m : ℚ) := by positivity
      have := mul_nonneg (mul_nonneg (mul_nonneg this (by norm_num : (0:ℚ) ≤ 2)) hLpq.le) hKq
      exact this
    nlinarith
  have := le_of_mul_le_mul_left hfin hLpq
  exact_mod_cast this


end SkewUG

end QuiverMutation
