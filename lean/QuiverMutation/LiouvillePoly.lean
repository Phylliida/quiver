import QuiverMutation.LiouvilleEigen

/-!
# Liouville bounds for polynomial values `f(ρ)` at an eigenvalue `ρ` of an integer matrix

If `ρ` is an eigenvalue of an integer `n × n` matrix `M` and `f ∈ ℤ[X]`, then `f(ρ)` is an
eigenvalue of the integer matrix `f(M)`, whose eigenvalues are the `f(λ)`, `λ` running over the
eigenvalues of `M` (spectral mapping). So if `f(ρ) ≠ 0` and `|f(λ)| ≤ X` for every eigenvalue `λ` of
`M`, then `|f(ρ)| ≥ X^{1-n}`. This is how all conjugate bounds of writeup §6.5 are formalized.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

lemma map_aeval_int (M : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) :
    (aeval M f).map (algebraMap ℤ ℂ) = aeval (M.map (algebraMap ℤ ℂ)) (f.map (algebraMap ℤ ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]
    ext i j; simp [Matrix.map_apply]
  | monomial k a =>
    simp only [aeval_monomial, Polynomial.map_monomial, ← Algebra.smul_def]
    rw [show (M.map (algebraMap ℤ ℂ)) ^ k = (M ^ k).map (algebraMap ℤ ℂ) from
      (map_pow (RingHom.mapMatrix (algebraMap ℤ ℂ)) M k).symm]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply]
    simp only [algebraMap_int_eq, eq_intCast, ← zsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring

/-- The complex eigenvalues of `f(M)` are the values `f(λ)` at eigenvalues `λ` of `M`. -/
lemma roots_aeval_subset (M : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) {z : ℂ}
    (hz : ((aeval M f).charpoly.map (algebraMap ℤ ℂ)).IsRoot z) :
    ∃ l : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot l ∧ z = eval l (f.map (algebraMap ℤ ℂ)) := by
  set MC := M.map (algebraMap ℤ ℂ)
  rw [← Matrix.charpoly_map, map_aeval_int] at hz
  have hzs : z ∈ spectrum ℂ (aeval MC (f.map (algebraMap ℤ ℂ))) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 hz
  by_cases hne : (spectrum ℂ MC).Nonempty
  · rw [spectrum.map_polynomial_aeval_of_nonempty MC _ hne] at hzs
    obtain ⟨l, hl, rfl⟩ := hzs
    exact ⟨l, by rw [← Matrix.charpoly_map]; exact Matrix.mem_spectrum_iff_isRoot_charpoly.1 hl, rfl⟩
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hne
    -- an empty spectrum forces `n = 0`, and then the characteristic polynomial is `1`
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Matrix.charpoly, Matrix.det_isEmpty] at hz
    · obtain ⟨l, hl⟩ := IsAlgClosed.exists_root MC.charpoly (by
        rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn.ne')
      have := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hl
      rw [hne] at this; exact this

/-- **Liouville for polynomial values.** -/
theorem liouville_poly (M : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) {ρ : ℂ}
    (hρ : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot ρ)
    (h0 : eval ρ (f.map (algebraMap ℤ ℂ)) ≠ 0) {X : ℝ} (hX1 : 1 ≤ X)
    (hX : ∀ l : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot l →
      ‖eval l (f.map (algebraMap ℤ ℂ))‖ ≤ X) :
    1 ≤ ‖eval ρ (f.map (algebraMap ℤ ℂ))‖ * X ^ (n - 1) := by
  set N := aeval M f
  set MC := M.map (algebraMap ℤ ℂ)
  set ξ := eval ρ (f.map (algebraMap ℤ ℂ))
  have hroot : aeval ξ N.charpoly = 0 := by
    have hρs : ρ ∈ spectrum ℂ MC := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]; exact hρ
    have hξs : ξ ∈ spectrum ℂ (aeval MC (f.map (algebraMap ℤ ℂ))) :=
      spectrum.subset_polynomial_aeval MC _ ⟨ρ, hρs, rfl⟩
    rw [← map_aeval_int, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hξs
    rw [aeval_def, ← eval_map]; exact hξs
  have := liouville_of_root h0 (Matrix.charpoly_monic N) hroot hX1 (fun z hz => by
    obtain ⟨l, hl, rfl⟩ := roots_aeval_subset M f (mem_roots'.1 hz).2
    exact hX l hl)
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

/-- Adjugate entries: if all entries of a complex matrix have modulus at most `c ≥ 1`, every
entry of its adjugate has modulus at most `n! cⁿ`. -/
lemma norm_adjugate_le {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 1 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) (i j : Fin n) : ‖A.adjugate i j‖ ≤ n.factorial * c ^ n := by
  rw [adjugate_apply]
  have h := det_le (abv := NormedField.toAbsoluteValue ℂ)
    (A := A.updateRow j (Pi.single i 1)) (x := c) (fun a b => by
      show ‖(A.updateRow j (Pi.single i 1)) a b‖ ≤ c
      rw [updateRow_apply]
      split_ifs
      · simp only [Pi.single_apply]; split_ifs <;> simp [hc, le_trans zero_le_one hc]
      · exact hA a b)
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

end QuiverMutation
