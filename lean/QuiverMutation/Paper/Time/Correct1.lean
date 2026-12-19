import QuiverMutation.Paper.Time.Correct

/-!
# Correctness of the computable run: helpers for completeness

* `adjM_signs_exact`: on mutation-acyclic inputs the sign decisions for `adj M(ρ)` are exact;
* `colQ_spec`: the chosen column has an entry above the margin;
* `trial_round`: the trial rows satisfy the rounding condition (6.3) at the exact `ρ`;
* `rhoHat_close`: `ρ̂` satisfies the precision required in §6.3.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly

variable {n m : ℕ}

lemma sgnQ_ne_zero_iff (θ a : ℚ) : sgnQ θ a ≠ 0 ↔ θ ≤ |a| := by
  unfold sgnQ; split_ifs with h1 h2 <;> simp_all <;> decide

lemma colQ_spec {k : ℕ} {θ : ℚ} {A : Matrix (Fin k) (Fin k) ℚ} {c : Fin k} (h : colQ θ A = some c) :
    ∃ i, θ ≤ |A i c| := by
  have := List.find?_some h
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at this
  exact this

lemma colQ_isSome {k : ℕ} {θ : ℚ} {A : Matrix (Fin k) (Fin k) ℚ} {i c : Fin k} (h : θ ≤ |A i c|) :
    ∃ c', colQ θ A = some c' := by
  unfold colQ
  rcases hf : (List.finRange k).find? (fun c => (List.finRange k).any fun i => decide (θ ≤ |A i c|)) with _ | c'
  · rw [List.find?_eq_none] at hf
    exact absurd (by simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]; exact ⟨i, h⟩)
      (hf c (List.mem_finRange c))
  · exact ⟨c', rfl⟩

/-- `ρ - ρ̂ ≤ 𝓗^{-n}/(2D)`. -/
theorem eps_ok {n β : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : d ≤ 2 / 2 ^ (gridP n β)) :
    d ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β) := by
  have h1 := hd.trans (delta_le n β)
  have hH := two_le_Hn (β := β) hn
  have hD := Dn_ge n β (by omega)
  have hDH : (Dn n β : ℝ) + 1 ≤ Hn n β := by exact_mod_cast D_add_one_le_Hn (β := β) hn
  have hH0 : (0 : ℝ) < Hn n β := by linarith
  have hD0 : (0 : ℝ) < Dn n β := by linarith
  refine h1.trans ?_
  rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, ← mul_assoc]
  rw [← mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have e : (Hn n β : ℝ) ^ (4 * n + 8) = (Hn n β : ℝ) ^ n * (Hn n β : ℝ) ^ (3 * n + 8) := by
    rw [← pow_add]; congr 1; ring
  rw [e]
  have h2 : 2 * (Dn n β : ℝ) ≤ (Hn n β : ℝ) ^ (3 * n + 8) := by
    have : (Hn n β : ℝ) ^ 2 ≤ (Hn n β : ℝ) ^ (3 * n + 8) := pow_mono' (by linarith) (by omega)
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (Hn n β : ℝ) ^ n)
  linarith

/-- `2(1 + D²) ≤ 𝓗`. -/
lemma D_sq_le_Hn {n β : ℕ} (hn : 2 ≤ n) : 2 * (1 + (Dn n β : ℝ) ^ 2) ≤ Hn n β := by
  have hD := Dn_ge n β (by omega)
  set K : ℝ := (n : ℝ)
  set D : ℝ := (Dn n β : ℝ)
  have hK : 2 ≤ K := by simp only [K]; exact_mod_cast hn
  have hD2 : 2 ≤ D := by linarith
  have hKD : 1 ≤ K * D := by nlinarith
  rw [Hn_real]
  have h1 : (K * D) ^ 3 ≤ (K * D) ^ (2 * n ^ 2) := pow_mono' hKD (by nlinarith)
  have h2 : 2 * (1 + D ^ 2) ≤ (K * D) ^ 3 := by
    have : 2 * D ≤ K * D := by nlinarith
    have h3 : (2 * D) ^ 3 ≤ (K * D) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
    nlinarith
  linarith

/-- **The rounding condition (6.3)** for the computed trial rows, at the exact `ρ`. -/
theorem trial_round {B : Mat (m + 1)} (hm : 1 ≤ m) (o : Equiv.Perm (Fin (m + 1))) {ρ : ℝ}
    (hρ : (realP (fU (companionAt B o))).IsRoot ρ) {lo : ℕ} (hlo : gridX (PB B) lo < ρ)
    (hhi : ρ ≤ gridX (PB B) (lo + 1)) (hK : KU (companionAt B o) ρ 0 0 ≠ 0) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ m + 2) (i : Fin (m + 1)) :
    |((trialQ (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j i : ℤ) : ℝ) -
      Mn (m + 1) (betaB B) * (xRow (companionAt B o) ρ i -
        (tj (m + 1) (tB B lo) j : ℝ) * yRow (companionAt B o) ρ i)| ≤ 1 := by
  set U := companionAt B o
  set β := betaB B
  have hn : 2 ≤ m + 1 := by omega
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ β := companionAt_abs_le (fun a b => abs_le_betaB B a b) o
  have hsg := K_signs_exact (B := B) hm o hρ hlo hhi
  set t : ℚ := tB B lo
  have ht : ((t : ℚ) : ℝ) = gridX (PB B) lo := rhoHat_cast _ _
  have hρD : ρ ≤ Dn (m + 1) β := by
    have := roots_le_D hU hβU (z := (ρ : ℂ)) (by
      rw [isRoot_map_iff_aeval, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ, Complex.ofReal_zero])
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self ρ).trans this
  have hx1 : (1 : ℝ) < gridX (PB B) lo := one_lt_gridX _ _
  -- the sign of `K₁₁`
  have hs00 : ((sZ (sgnQ (thB B) (KQ U t 0 0)) : ℤ) : ℝ) = (SignType.sign (KU U ρ 0 0) : ℝ) := by
    rw [hsg, sZ_sign hK]
    rcases lt_or_gt_of_ne hK with h | h
    · rw [sign_neg h]; simp [sgnZ, not_lt.2 h.le]
    · rw [sign_pos h]; simp [sgnZ, h]
  -- Lipschitz error
  have hb : ∀ a b, |((U a b : ℤ) : ℝ)| ≤ (β : ℝ) := fun a b => by
    have := abs_le_of_unitri hU hβ1 hβU a b; exact_mod_cast this
  have hlip : ∀ a b, |KU U (gridX (PB B) lo) a b - KU U ρ a b| ≤ ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹ := by
    intro a b
    have hl := KU_lip (n := m + 1) (U := U) (b := β) (by exact_mod_cast hβ1) hb (T := Dn (m + 1) β)
      (t := gridX (PB B) lo) (t' := ρ) (by linarith) (by linarith) (by linarith) hρD a b
    have hd : |gridX (PB B) lo - ρ| ≤ 2 / 2 ^ (PB B) := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      have := gridX_succ (PB B) lo; linarith
    exact hl.trans (small_of_lip (β := β) hn (LK_le hn hβ1) (abs_nonneg _) hd)
  -- `t_j ≤ D²`
  have htj0 : (0 : ℝ) ≤ (tj (m + 1) t j : ℝ) := by
    simp only [tj, dhat]; push_cast; rw [ht]
    have h1 : (0 : ℝ) ≤ gridX (PB B) lo ^ 2 - 1 := by nlinarith
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : (0 : ℝ) ≤ 2 * (j : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
    have : 0 ≤ (2 * (j : ℝ) - 1) * ((gridX (PB B) lo ^ 2 - 1) / (2 * ((m : ℝ) + 1) + 2)) :=
      mul_nonneg h2 (div_nonneg h1 h3.le)
    linarith
  have htjD : (tj (m + 1) t j : ℝ) ≤ (Dn (m + 1) β : ℝ) ^ 2 := by
    simp only [tj, dhat]; push_cast; rw [ht]
    have hx2 : gridX (PB B) lo ^ 2 ≤ (Dn (m + 1) β : ℝ) ^ 2 := by nlinarith
    have hj : (2 * (j : ℝ) - 1) ≤ 2 * ((m : ℝ) + 1) + 2 - 1 := by
      have : (j : ℝ) ≤ m + 2 := by exact_mod_cast hj2
      linarith
    have hq : 0 ≤ gridX (PB B) lo ^ 2 - 1 := by nlinarith
    have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
    rw [mul_div_assoc']
    have : (2 * (j : ℝ) - 1) * (gridX (PB B) lo ^ 2 - 1) / (2 * ((m : ℝ) + 1) + 2) ≤ gridX (PB B) lo ^ 2 - 1 := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith
  -- the estimate
  have hMn : (Mn (m + 1) β : ℝ) = (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) := by unfold Mn; push_cast; ring
  have hH := two_le_Hn (β := β) hn
  have hH0 : (0 : ℝ) < Hn (m + 1) β := by linarith
  have hDsq := D_sq_le_Hn (β := β) hn
  set q : ℚ := (Mn (m + 1) β : ℚ) * (KQ U t i 0 - (tj (m + 1) t j : ℚ) *
    (-(sZ (sgnQ (thB B) (KQ U t 0 0)) : ℚ) * KQ U t 0 i))
  have hq : (q : ℝ) = Mn (m + 1) β * (KU U (gridX (PB B) lo) i 0 - (tj (m + 1) t j : ℝ) *
      (-(SignType.sign (KU U ρ 0 0) : ℝ) * KU U (gridX (PB B) lo) 0 i)) := by
    simp only [q]; push_cast
    rw [KQ_cast_apply, KQ_cast_apply, ht, ← hs00]
  have hround : |((round q : ℤ) : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
    have := abs_sub_round q
    rw [abs_sub_comm]
    have h2 : (((round q : ℤ) : ℚ) : ℝ) = ((round q : ℤ) : ℝ) := by push_cast; rfl
    rw [← h2, ← Rat.cast_sub, ← Rat.cast_abs]
    have h3 : ((|q - (round q : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 this
    simpa using h3
  have hσ : |(SignType.sign (KU U ρ 0 0) : ℝ)| ≤ 1 := by
    rcases lt_trichotomy (KU U ρ 0 0) 0 with h | h | h
    · rw [sign_neg h]; simp
    · rw [h, sign_zero]; simp
    · rw [sign_pos h]; simp
  have hyR : yRow U ρ i = -(SignType.sign (KU U ρ 0 0) : ℝ) * KU U ρ 0 i := rfl
  have hxR : xRow U ρ i = KU U ρ i 0 := rfl
  have herr : |(q : ℝ) - Mn (m + 1) β * (xRow U ρ i - (tj (m + 1) t j : ℝ) * yRow U ρ i)| ≤ 1 / 2 := by
    rw [hq, hxR, hyR]
    set e1 := KU U (gridX (PB B) lo) i 0 - KU U ρ i 0
    set e2 := KU U (gridX (PB B) lo) 0 i - KU U ρ 0 i
    set σ := (SignType.sign (KU U ρ 0 0) : ℝ)
    set τ := (tj (m + 1) t j : ℝ)
    have e : Mn (m + 1) β * (KU U (gridX (PB B) lo) i 0 - τ * (-σ * KU U (gridX (PB B) lo) 0 i)) -
        Mn (m + 1) β * (KU U ρ i 0 - τ * (-σ * KU U ρ 0 i)) = Mn (m + 1) β * (e1 + τ * σ * e2) := by
      simp only [e1, e2]; ring
    rw [e, abs_mul, hMn, abs_of_pos (by positivity)]
    have h1 := hlip i 0
    have h2 := hlip 0 i
    have hb2 : |e1 + τ * σ * e2| ≤ (1 + τ) * ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg htj0]
      have : |σ| * |e2| ≤ ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹ := by
        calc |σ| * |e2| ≤ 1 * |e2| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact h2
      nlinarith [abs_nonneg σ, abs_nonneg e2]
    have hpow : (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹ =
        (Hn (m + 1) β : ℝ)⁻¹ := by
      rw [show (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5) = (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * Hn (m + 1) β by
        rw [← pow_succ], mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * |e1 + τ * σ * e2|
        ≤ (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * ((1 + τ) * ((Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 5))⁻¹) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (1 + τ) * (Hn (m + 1) β : ℝ)⁻¹ := by rw [mul_comm (1 + τ), ← mul_assoc, hpow]; ring
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hH0]
          nlinarith
  have hw : trialQ U (thB B) t (Mn (m + 1) β) j i = round q := rfl
  rw [hw]
  calc |((round q : ℤ) : ℝ) - Mn (m + 1) β * (xRow U ρ i - (tj (m + 1) t j : ℝ) * yRow U ρ i)|
      ≤ |((round q : ℤ) : ℝ) - (q : ℝ)| + |(q : ℝ) - Mn (m + 1) β * (xRow U ρ i - (tj (m + 1) t j : ℝ) * yRow U ρ i)| :=
        abs_sub_le _ _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hround herr
    _ = 1 := by norm_num

end QuiverMutation.Paper
