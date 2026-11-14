import QuiverMutation.Transport

/-!
# Lemma `transport`(c): some `s ∈ S` is generic

`ρ` and `ρ⁻¹` are eigenvalues of the integer matrix `Φ`, hence algebraic integers, so `ρ^{2k}` is not
rational for `k ≠ 0` (it would be an integer whose inverse is an integer, but it is `> 1`). Hence
for each `i` at most one rational value of `s²` makes `u(s) = -κ₋/(κ₊ s²)` equal to some
`u(τ^m P_i) = ρ^{2m} u(P_i)`, and among `n + 1` positive rationals one is generic.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

lemma isIntegral_of_eigvec {M : Mat n} {μ : ℝ} {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (hv : toReal M *ᵥ v = μ • v) : IsIntegral ℤ μ := by
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
  have hroot : (toReal M).charpoly.IsRoot μ := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, hv]; ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  rw [toReal, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at hroot
  exact hroot

lemma rho_isIntegral (sd : SpectralData B) : IsIntegral ℤ sd.ρ :=
  isIntegral_of_eigvec (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos) sd.yp_eig

lemma rho_inv_isIntegral (sd : SpectralData B) : IsIntegral ℤ sd.ρ⁻¹ :=
  isIntegral_of_eigvec (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos) sd.ym_eig

/-- A rational number integral over `ℤ` is an integer. -/
lemma int_of_isIntegral_rat {q : ℚ} (h : IsIntegral ℤ (q : ℝ)) : ∃ z : ℤ, (z : ℚ) = q := by
  have h' : IsIntegral ℤ q := by
    exact (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective (x := q)).1
      (by simpa using h)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨z, by simpa using hz⟩

/-- `ρ^{2k}` is not rational for `k ≠ 0`. -/
lemma rho_zpow_ne_rat (sd : SpectralData B) {k : ℤ} (hk : k ≠ 0) (q : ℚ) :
    sd.ρ ^ (2 * k) ≠ q := by
  have hρ1 := sd.one_lt
  have hρ0 : sd.ρ ≠ 0 := by linarith
  -- reduce to `k > 0`
  have key : ∀ m : ℕ, 0 < m → ∀ q : ℚ, sd.ρ ^ (2 * m) ≠ q := by
    intro m hm q hq
    have hi : IsIntegral ℤ ((q : ℚ) : ℝ) := hq ▸ (rho_isIntegral sd).pow _
    have hi' : IsIntegral ℤ (((q⁻¹ : ℚ)) : ℝ) := by
      have : ((q⁻¹ : ℚ) : ℝ) = sd.ρ⁻¹ ^ (2 * m) := by rw [Rat.cast_inv, ← hq, inv_pow]
      rw [this]; exact (rho_inv_isIntegral sd).pow _
    obtain ⟨z, hz⟩ := int_of_isIntegral_rat hi
    obtain ⟨z', hz'⟩ := int_of_isIntegral_rat hi'
    have hgt : (1 : ℝ) < q := by
      rw [← hq]; exact one_lt_pow₀ hρ1 (by omega)
    have hz1 : (1 : ℤ) < z := by
      have : ((1 : ℤ) : ℝ) < (z : ℝ) := by
        have := hz; rw [← Rat.cast_intCast (n := z), this]; exact_mod_cast hgt
      exact_mod_cast this
    have hzz : (z : ℚ) * z' = 1 := by rw [hz, hz', mul_inv_cancel₀]; rintro rfl; norm_num at hgt
    have : z * z' = 1 := by exact_mod_cast hzz
    have := Int.eq_one_or_neg_one_of_mul_eq_one this
    omega
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · intro hq
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have hm : 0 < m := by omega
    apply key m hm q⁻¹
    rw [Rat.cast_inv, ← hq, mul_neg, _root_.zpow_neg, inv_inv, _root_.zpow_mul, zpow_natCast]
    norm_cast; rw [pow_mul]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have hm : 0 < m := by exact_mod_cast hpos
    have := key m hm q
    rwa [show sd.ρ ^ (2 * (m : ℤ)) = sd.ρ ^ (2 * m) by norm_cast]

namespace DerivedModel

variable (D : DerivedModel B)

/-- **Lemma `transport`(c).** Among `n + 1` distinct positive rationals there is `s` with
`u(s) = A/s²` (`A > 0`) not in `u(T)`. -/
theorem exists_generic_s (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {A : ℝ} (hA : 0 < A) (S : Finset ℚ) (hS : S.card = n + 1) (hSpos : ∀ s ∈ S, 0 < s) :
    ∃ s ∈ S, ∀ x : ℤ × Fin n, D.uT sd x ≠ A / ((s : ℝ) ^ 2) := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  -- pigeonhole on the orbit index
  obtain ⟨s, hs, s', hs', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S.attach) (t := (Finset.univ : Finset (Fin n)))
    (f := fun s => (f s.1 s.2).2) (by simp [hS]) (fun _ _ => Finset.mem_univ _)
  set x := f s.1 s.2
  set x' := f s'.1 s'.2
  have h1 := hf s.1 s.2
  have h2 := hf s'.1 s'.2
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [D.uT_eq sd hskew hup] at h1 h2
  change sd.ρ ^ (2 * x.1) * D.uT sd (0, x.2) = _ at h1
  change sd.ρ ^ (2 * x'.1) * D.uT sd (0, x'.2) = _ at h2
  have hidx : x.2 = x'.2 := heq
  rw [← hidx] at h2
  have hu0 := D.uT_pos sd hskew hup (0, x.2)
  have hs0 : (0 : ℝ) < s.1 := by exact_mod_cast hSpos _ s.2
  have hs0' : (0 : ℝ) < s'.1 := by exact_mod_cast hSpos _ s'.2
  -- `ρ^{2(x₁ - x'₁)} = s'²/s²`
  have hratio : sd.ρ ^ (2 * (x.1 - x'.1)) = (((s'.1 : ℚ) ^ 2 / (s.1 : ℚ) ^ 2 : ℚ) : ℝ) := by
    have e : sd.ρ ^ (2 * (x.1 - x'.1)) = sd.ρ ^ (2 * x.1) / sd.ρ ^ (2 * x'.1) := by
      rw [mul_sub, zpow_sub₀ hρ0]
    rw [e]
    have hp : sd.ρ ^ (2 * x.1) = A / (s.1 : ℝ) ^ 2 / D.uT sd (0, x.2) := by
      rw [eq_div_iff hu0.ne']; exact h1
    have hp' : sd.ρ ^ (2 * x'.1) = A / (s'.1 : ℝ) ^ 2 / D.uT sd (0, x.2) := by
      rw [eq_div_iff hu0.ne']; exact h2
    rw [hp, hp']; push_cast; field_simp
  by_cases hm : x.1 - x'.1 = 0
  · -- then `s² = s'²`, so `s = s'`
    apply hne
    rw [hm, mul_zero, zpow_zero] at hratio
    have : ((s'.1 : ℚ) ^ 2 / (s.1 : ℚ) ^ 2 : ℚ) = 1 := by exact_mod_cast hratio.symm
    have hs0q : (0 : ℚ) < s.1 := hSpos _ s.2
    have hs0q' : (0 : ℚ) < s'.1 := hSpos _ s'.2
    rw [div_eq_one_iff_eq (by positivity)] at this
    have : s'.1 = s.1 := by nlinarith [sq_nonneg (s'.1 - s.1), sq_nonneg (s'.1 + s.1)]
    exact Subtype.ext this.symm
  · exact rho_zpow_ne_rat sd hm _ hratio

/-- **Lemma `transport`(c), counting form.** At most `n` positive rationals `s` have `A/s²` in
`u(T)`. -/
theorem card_nongeneric_le (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {A : ℝ} (hA : 0 < A) (S : Finset ℚ) (hSpos : ∀ s ∈ S, 0 < s) [DecidablePred fun s : ℚ =>
      ∃ x : ℤ × Fin n, D.uT sd x = A / ((s : ℝ) ^ 2)] :
    (S.filter fun s : ℚ => ∃ x : ℤ × Fin n, D.uT sd x = A / ((s : ℝ) ^ 2)).card ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show n + 1 ≤
    (S.filter fun s : ℚ => ∃ x : ℤ × Fin n, D.uT sd x = A / ((s : ℝ) ^ 2)).card by omega)
  obtain ⟨s, hsT, hgen⟩ := D.exists_generic_s hskew hup sd hA T hTcard
    (fun s hs => hSpos s (Finset.mem_filter.1 (hTsub hs)).1)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 (hTsub hsT)).2
  exact hgen x hx

end DerivedModel

end QuiverMutation
