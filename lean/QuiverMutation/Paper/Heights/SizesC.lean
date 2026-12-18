import QuiverMutation.Paper.Heights.SizesA

/-!
# Paper §6.2, Lemma 6.2(c): `ρ - 1` and the entries of `K(U)`, `K(E')`

* `KPoly A`: the integer polynomial matrix `-Aᵀ adj(A + XAᵀ) A`; `aeval_KPoly_real`: at `ρ` it is `K(A)`.
* `norm_K_le`: at a complex `z` with `|z| ≤ D`, and `|A_ij| ≤ D`, its entries have modulus at most
  `n²D²·n!(2D²)ⁿ ≤ 𝓗` (`n ≥ 2`).
* `isSmall_KU`: hence every entry of `K(A)` satisfies the hypothesis of Lemma 6.2(b).
* `rho_sub_one_ge`: `ρ - 1 ≥ 𝓗^{1-n}`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### `n ≥ 2` in the setting -/

lemma Standing.two_le {Q : Mat n} (hS : Standing Q) : 2 ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := hS.indef.1
  interval_cases n
  · simp [dotProduct] at hx
  · simp only [dotProduct, mulVec, Fin.sum_univ_one, toReal, map_apply, add_apply, transpose_apply,
      companion, if_true] at hx
    norm_num at hx
    nlinarith [sq_nonneg (x 0)]

/-! ### Numerical facts about `𝓗` -/

lemma K_bound_le {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) :
    n ^ 2 * D ^ 2 * n.factorial * (2 * D ^ 2) ^ n ≤ (n * D) ^ (2 * n ^ 2) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : 2 ^ n ≤ D ^ n := Nat.pow_le_pow_left hD n
  have h3 : n ^ (n + 2) ≤ n ^ (3 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 1 ≤ n * D := Nat.mul_pos (by omega) (by omega)
  have h5 : 3 * n + 2 ≤ 2 * n ^ 2 := by nlinarith
  calc n ^ 2 * D ^ 2 * n.factorial * (2 * D ^ 2) ^ n
      ≤ n ^ 2 * D ^ 2 * n ^ n * (D ^ n * (D ^ 2) ^ n) := by
        rw [mul_pow]; gcongr
    _ = n ^ (n + 2) * D ^ (3 * n + 2) := by ring
    _ ≤ n ^ (3 * n + 2) * D ^ (3 * n + 2) := Nat.mul_le_mul_right _ h3
    _ = (n * D) ^ (3 * n + 2) := by rw [mul_pow]
    _ ≤ (n * D) ^ (2 * n ^ 2) := Nat.pow_le_pow_right h4 h5

lemma D_add_one_le_Hn {n β : ℕ} (hn : 2 ≤ n) : Dn n β + 1 ≤ Hn n β := by
  have hD := two_le_Dn n β
  unfold Hn
  have h1 : Dn n β + 1 ≤ n * Dn n β := by nlinarith
  have h2 : n * Dn n β ≤ (n * Dn n β) ^ (2 * n ^ 2) :=
    Nat.le_self_pow (by nlinarith) _
  omega

/-! ### The polynomial matrix `-Aᵀ adj(A + XAᵀ) A` -/

/-- `A` as a matrix of constant polynomials. -/
noncomputable def CM (A : Mat n) : Matrix (Fin n) (Fin n) ℤ[X] := (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix A

/-- The integer polynomial matrix `-Aᵀ adj(A + XAᵀ) A`; its value at `ρ` is `K(A)` (6.1). -/
noncomputable def KPoly (A : Mat n) : Matrix (Fin n) (Fin n) ℤ[X] :=
  -(CM A)ᵀ * adjugate (CM A + (X : ℤ[X]) • (CM A)ᵀ) * CM A

lemma mapMatrix_aeval_CM {R : Type*} [CommRing R] (A : Mat n) (r : R) :
    ((aeval r : ℤ[X] →ₐ[ℤ] R) : ℤ[X] →+* R).mapMatrix (CM A) = A.map (algebraMap ℤ R) := by
  ext i j; simp [CM]

lemma aeval_KPoly {R : Type*} [CommRing R] (A : Mat n) (r : R) (i j : Fin n) :
    aeval r (KPoly A i j) = (-(A.map (algebraMap ℤ R))ᵀ *
      adjugate (A.map (algebraMap ℤ R) + r • (A.map (algebraMap ℤ R))ᵀ) * A.map (algebraMap ℤ R)) i j := by
  set φ : ℤ[X] →+* R := ((aeval r : ℤ[X] →ₐ[ℤ] R) : ℤ[X] →+* R)
  have h : φ.mapMatrix (KPoly A) = -(A.map (algebraMap ℤ R))ᵀ *
      adjugate (A.map (algebraMap ℤ R) + r • (A.map (algebraMap ℤ R))ᵀ) * A.map (algebraMap ℤ R) := by
    have hT : ∀ M : Matrix (Fin n) (Fin n) ℤ[X], φ.mapMatrix Mᵀ = (φ.mapMatrix M)ᵀ := fun M => by
      ext; simp
    have hX : ∀ M : Matrix (Fin n) (Fin n) ℤ[X], φ.mapMatrix ((X : ℤ[X]) • M) = r • φ.mapMatrix M :=
      fun M => by ext; simp [φ]
    rw [KPoly, map_mul, map_mul, map_neg, hT, RingHom.map_adjugate, map_add, hX, hT,
      mapMatrix_aeval_CM]
  have := congrFun (congrFun h i) j
  simpa [φ] using this

lemma aeval_KPoly_real (A : Mat n) (ρ : ℝ) (i j : Fin n) : aeval ρ (KPoly A i j) = KU A ρ i j := by
  rw [aeval_KPoly, KU, pen, algebraMap_int_eq]
  rfl

lemma norm_K_le {A : Mat n} {D : ℕ} (hD : 1 ≤ D) (hA : ∀ i j, |A i j| ≤ D) {z : ℂ} (hz : ‖z‖ ≤ D)
    (i j : Fin n) :
    ‖(-(A.map (algebraMap ℤ ℂ))ᵀ * adjugate (A.map (algebraMap ℤ ℂ) + z • (A.map (algebraMap ℤ ℂ))ᵀ) *
      A.map (algebraMap ℤ ℂ)) i j‖ ≤ n ^ 2 * D ^ 2 * n.factorial * (2 * D ^ 2) ^ n := by
  set AC := A.map (algebraMap ℤ ℂ)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hAC : ∀ i j, ‖AC i j‖ ≤ D := fun i j => by
    simp only [AC, map_apply, eq_intCast, Complex.norm_intCast]
    exact_mod_cast hA i j
  have hc : (1 : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by nlinarith
  have hent : ∀ k l, ‖(AC + z • ACᵀ) k l‖ ≤ 2 * (D : ℝ) ^ 2 := fun k l => by
    simp only [add_apply, smul_apply, transpose_apply, smul_eq_mul]
    calc ‖AC k l + z * AC l k‖ ≤ ‖AC k l‖ + ‖z‖ * ‖AC l k‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ D + D * D := by gcongr; exact hAC k l; exact hAC l k
      _ ≤ 2 * (D : ℝ) ^ 2 := by nlinarith
  have hadj := norm_adjugate_le hc hent
  set c : ℝ := n.factorial * (2 * (D : ℝ) ^ 2) ^ n
  have hc0 : 0 ≤ c := by positivity
  rw [Matrix.mul_apply]
  calc ‖∑ l, ((-ACᵀ) * adjugate (AC + z • ACᵀ)) i l * AC l j‖
      ≤ ∑ l, ‖((-ACᵀ) * adjugate (AC + z • ACᵀ)) i l * AC l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, (n * (D * c)) * D := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        refine mul_le_mul ?_ (hAC l j) (norm_nonneg _) (by positivity)
        rw [Matrix.mul_apply]
        calc ‖∑ k, (-ACᵀ) i k * adjugate (AC + z • ACᵀ) k l‖
            ≤ ∑ k, ‖(-ACᵀ) i k * adjugate (AC + z • ACᵀ) k l‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin n, D * c := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul]
              refine mul_le_mul ?_ (hadj k l) (norm_nonneg _) (by positivity)
              simp only [neg_apply, transpose_apply, norm_neg]
              exact hAC k i
          _ = n * (D * c) := by simp
    _ = n ^ 2 * D ^ 2 * n.factorial * (2 * D ^ 2) ^ n := by simp [c]; ring

/-- **Entries of `K(A)` satisfy the hypothesis of Lemma 6.2(b)** whenever `|A_ij| ≤ D` and all complex roots of
`f` have modulus at most `D` (`n ≥ 2`). -/
lemma isSmall_KU {f : ℤ[X]} {D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D)
    (hroots : ∀ z : ℂ, (f.map (algebraMap ℤ ℂ)).IsRoot z → ‖z‖ ≤ D) {A : Mat n} (hA : ∀ i j, |A i j| ≤ D)
    (ρ : ℝ) (i j : Fin n) : IsSmallExpr f (((n * D) ^ (2 * n ^ 2) : ℕ) : ℝ) ρ (KU A ρ i j) := by
  refine ⟨KPoly A i j, aeval_KPoly_real A ρ i j, fun z hz => ?_⟩
  rw [aeval_KPoly]
  refine (norm_K_le (by omega) hA (hroots z hz) i j).trans ?_
  exact_mod_cast K_bound_le hn hD

/-! ### `ρ - 1` -/

/-- The Perron data at the largest real root of `f_U` in the §6 setting. -/
lemma exists_perron_at {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) :
    ∃ η ξ, PerronData Q ρ η ξ := by
  obtain ⟨ρ', η, ξ, hP⟩ := exists_perronData h6.stand
  have hf : fU U = fU (companion Q) := eq_3_1_frame h6.unitri h6.frame
  have h1 := hP.largest
  rw [← hf] at h1
  have : ρ = ρ' := le_antisymm (h1.2 ρ hρ.1) (hρ.2 ρ' h1.1)
  subst this
  exact ⟨η, ξ, hP⟩

lemma one_lt_of_setting {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) :
    1 < ρ := by
  obtain ⟨η, ξ, hP⟩ := exists_perron_at h6 hρ
  exact hP.one_lt h6.stand

/-- Lemma 6.2(c), first claim: `ρ - 1 ≥ 𝓗^{1-n}`. -/
theorem rho_sub_one_ge_H {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) : (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ ρ - 1 := by
  have h1 := one_lt_of_setting h6 hρ
  have hn := h6.stand.two_le
  have hs : IsSmallExpr (fU U) (Hn n β) ρ (ρ - 1) := by
    refine ⟨X - C 1, by simp, fun z hz => ?_⟩
    have hzD := roots_le_D h6.unitri hβ hz
    have hH : ((Dn n β : ℕ) : ℝ) + 1 ≤ Hn n β := by exact_mod_cast D_add_one_le_Hn (β := β) hn
    simp only [map_sub, aeval_X, map_one]
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Dn n β + 1 := by rw [norm_one]; linarith
      _ ≤ Hn n β := hH
  have := lemma_6_2_b h6.unitri hρ.1 (by linarith) hs
  rwa [abs_of_pos (by linarith)] at this

end QuiverMutation.Paper
