import Mathlib

/-!
# Sign tests in the base field (RESULTS "Base-field sign tests (R16)")

`docs/adjacent-descent/PROVER-INSIGHTS.md`, R16.1.

* `sign_add_eq_sign_pow_add`: for odd `q`, `sgn(u + v) = sgn(u^q + v^q)` (ties included), since `x ↦ x^q` is
  strictly increasing.
* `sign_rpow_query`: for `ρ > 0`, odd `q` and integer polynomials `A, D`,
  `sgn(ρ^{2j/q} A(ρ) + D(ρ)) = sgn F(ρ)` with `F = X^{2j} A^q + D^q ∈ ℤ[X]`.
* `sign_linear_query`: the linear sign query `sgn(s λ₊ + s⁻¹ λ₋)` with `s = ρ^{j/q}`, where
  `ρ^{n−1} λ₊ = A(ρ)` and `ρ^{n−1} λ₋ = D(ρ)` for integer polynomials `A, D`, equals `sgn F(ρ)` for the same
  integer polynomial `F`; `F(ρ)` lies in `ℚ(ρ)`, of degree `≤ n` when `ρ` is a root of a nonzero integer
  polynomial of degree `n` (`finrank_adjoin_le`).
-/

namespace SpecBounds

open Polynomial

/-- **Odd powers preserve signs of sums.** -/
theorem sign_add_eq_sign_pow_add {q : ℕ} (hq : Odd q) (u v : ℝ) :
    SignType.sign (u + v) = SignType.sign (u ^ q + v ^ q) := by
  have hmono : StrictMono (fun x : ℝ => x ^ q) := hq.strictMono_pow
  have key : ∀ a b : ℝ, a < b ↔ a ^ q < b ^ q := fun a b => hmono.lt_iff_lt.symm
  have hneg : ∀ x : ℝ, (-x) ^ q = -x ^ q := fun x => hq.neg_pow x
  rcases lt_trichotomy (u + v) 0 with h | h | h
  · have : u ^ q < (-v) ^ q := (key u (-v)).mp (by linarith)
    rw [hneg] at this
    rw [sign_neg h, sign_neg (by linarith)]
  · have : u = -v := by linarith
    rw [h, this, hneg]; simp
  · have : (-v) ^ q < u ^ q := (key (-v) u).mp (by linarith)
    rw [hneg] at this
    rw [sign_pos h, sign_pos (by linarith)]

/-- The integer polynomial of the query: `F = X^{2j} A^q + D^q`. -/
noncomputable def queryPoly (j q : ℕ) (A D : ℤ[X]) : ℤ[X] := X ^ (2 * j) * A ^ q + D ^ q

/-- **The query in the base field.** -/
theorem sign_rpow_query {ρ : ℝ} (hρ : 0 < ρ) {q : ℕ} (hq : Odd q) (j : ℕ) (A D : ℤ[X]) :
    SignType.sign (ρ ^ ((2 * j : ℝ) / q) * A.eval₂ (Int.castRingHom ℝ) ρ + D.eval₂ (Int.castRingHom ℝ) ρ) =
      SignType.sign ((queryPoly j q A D).eval₂ (Int.castRingHom ℝ) ρ) := by
  rw [sign_add_eq_sign_pow_add hq, mul_pow]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.pos.ne'
  have : (ρ ^ ((2 * j : ℝ) / q)) ^ q = ρ ^ (2 * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ hq0]
    exact_mod_cast Real.rpow_natCast ρ (2 * j)
  rw [this]
  simp [queryPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]

/-- **Linear sign queries are base-field sign tests.** -/
theorem sign_linear_query {ρ : ℝ} (hρ : 0 < ρ) {q : ℕ} (hq : Odd q) (j n : ℕ) (A D : ℤ[X])
    (lp lm : ℝ) (hA : ρ ^ (n - 1) * lp = A.eval₂ (Int.castRingHom ℝ) ρ)
    (hD : ρ ^ (n - 1) * lm = D.eval₂ (Int.castRingHom ℝ) ρ) :
    SignType.sign (ρ ^ ((j : ℝ) / q) * lp + (ρ ^ ((j : ℝ) / q))⁻¹ * lm) =
      SignType.sign ((queryPoly j q A D).eval₂ (Int.castRingHom ℝ) ρ) := by
  set s := ρ ^ ((j : ℝ) / q) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hρ _
  have hc : 0 < s * ρ ^ (n - 1) := mul_pos hs0 (pow_pos hρ _)
  have hss : s * s = ρ ^ ((2 * j : ℝ) / q) := by
    rw [hs, ← Real.rpow_add hρ]; congr 1; ring
  rw [← sign_rpow_query hρ hq j A D, ← hA, ← hD, ← hss]
  have : s * lp + s⁻¹ * lm = (s * s * (ρ ^ (n - 1) * lp) + ρ ^ (n - 1) * lm) / (s * ρ ^ (n - 1)) := by
    field_simp
  rw [this, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hc), mul_one]

/-- The field `ℚ(ρ)` has degree `≤ n` over `ℚ` when `ρ` is a root of a nonzero integer polynomial of
degree `n`; it contains every value `F(ρ)` of an integer polynomial. -/
theorem finrank_adjoin_le {ρ : ℝ} (P : ℤ[X]) (hP : P ≠ 0) (hroot : P.eval₂ (Int.castRingHom ℝ) ρ = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ρ} : Set ℝ)) ≤ P.natDegree := by
  have hP' : P.map (Int.castRingHom ℚ) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]; exact hP
  have hint : IsIntegral ℚ ρ := by
    refine ⟨(P.map (Int.castRingHom ℚ)) * Polynomial.C (P.map (Int.castRingHom ℚ)).leadingCoeff⁻¹, ?_, ?_⟩
    · exact Polynomial.monic_mul_leadingCoeff_inv hP'
    · rw [eval₂_mul, eval₂_map]
      have : (Int.castRingHom ℝ) = (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) := by ext; simp
      rw [← this, hroot, zero_mul]
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly ℚ ρ).natDegree ≤ (P.map (Int.castRingHom ℚ)).natDegree := by
        apply Polynomial.natDegree_le_of_dvd _ hP'
        apply minpoly.dvd
        rw [aeval_def, eval₂_map]
        have : (Int.castRingHom ℝ) = (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) := by ext; simp
        rw [← this, hroot]
    _ = P.natDegree := Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _

theorem queryPoly_mem_adjoin (ρ : ℝ) (F : ℤ[X]) :
    F.eval₂ (Int.castRingHom ℝ) ρ ∈ IntermediateField.adjoin ℚ ({ρ} : Set ℝ) := by
  have : F.eval₂ (Int.castRingHom ℝ) ρ = aeval ρ (F.map (Int.castRingHom ℚ)) := by
    rw [aeval_def, eval₂_map]; congr 1
  rw [this]
  have h := Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin ℚ ({ρ} : Set ℝ)))
    (IntermediateField.AdjoinSimple.gen ℚ ρ) (F.map (Int.castRingHom ℚ))
  have hg : IntermediateField.val (IntermediateField.adjoin ℚ ({ρ} : Set ℝ))
      (IntermediateField.AdjoinSimple.gen ℚ ρ) = ρ := rfl
  rw [hg] at h
  rw [h]
  exact SetLike.coe_mem _

end SpecBounds
