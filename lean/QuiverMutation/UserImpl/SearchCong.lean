import QuiverMutation.UserImpl.SearchSound

/-!
# Invariants along a candidate congruence; the bound on `N` (SEARCH-RULE-BLUEPRINT C1, C2)

For a candidate `(N, S)` of `(U, ψ)` put `B = 1 − N` and let `quivN N = N − Nᵀ` be the acyclic quiver with
`companion (quivN N) = B` (`companion_quivN`). With `c_U = reflProd (U + Uᵀ) simple` and `c_B = coxeter (quivN N)`:
* `cand_conj`: `S c_U = c_B S` (from `Sᵀ B S = U`, `U c_U = −Uᵀ`, `B c_B = −Bᵀ`);
* `cand_charpoly`, `cand_trace`: `c_B` and `c_U` have the same characteristic polynomial and trace;
* `cand_N_le`: `N_ij ≤ n + tr c_U` (from `Σ_{i<j} N_ij² ≤ n + tr c_B`, `sum_sq_le_trace`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The quiver `N − Nᵀ`. -/
def quivN (N : Mat n) : Mat n := N - Nᵀ

/-- The integer Coxeter matrix `c_U = s_1 ⋯ s_n`. -/
def coxU (U : Mat n) : Mat n := reflProd (U + Uᵀ) simple

section Cand

variable {U : Mat n} {ψ : Fin n → ℝ} {N S : Mat n}

lemma quivN_skew (N : Mat n) : IsSkew (quivN N) := by
  intro i j; simp only [quivN, Matrix.sub_apply, Matrix.transpose_apply]; ring

lemma quivN_apply_lt (h : IsCand U ψ N S) {i j : Fin n} (hij : i < j) : quivN N i j = N i j := by
  simp [quivN, h.2.1 j i hij.le]

lemma quivN_upper (h : IsCand U ψ N S) : UpperLabelled (quivN N) := fun i j hij => by
  rw [quivN_apply_lt h hij]; exact h.1 i j

lemma companion_quivN (h : IsCand U ψ N S) : companion (quivN N) = 1 - N := by
  ext a b
  simp only [companion, Matrix.sub_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [h.2.1 a a le_rfl]
  · rw [if_neg hab, if_neg hab]
    by_cases hlt : a < b
    · rw [if_pos hlt, quivN_apply_lt h hlt]; ring
    · rw [if_neg hlt, h.2.1 a b (not_lt.1 hlt)]; ring

lemma cand_B_unitri (h : IsCand U ψ N S) : IsUnitri (1 - N) := by
  rw [← companion_quivN h]; exact companion_isUnitri _

lemma cand_B_mul_cox (h : IsCand U ψ N S) : (1 - N) * coxeter (quivN N) = -(1 - N)ᵀ := by
  rw [← companion_quivN h]; exact companion_mul_coxeter (quivN_skew N) (quivN_upper h)

/-- **The congruence intertwines the Coxeter matrices.** -/
theorem cand_conj (hU : IsUnitri U) (h : IsCand U ψ N S) : S * coxU U = coxeter (quivN N) * S := by
  have hS := h.2.2.1
  have hSBS := h.2.2.2.1
  set B := 1 - N
  have hB : IsUnit B.det := by rw [det_eq_one_of_unitri (cand_B_unitri h)]; exact isUnit_one
  have hSB : IsUnit (Sᵀ * B).det := by rw [det_mul, det_transpose]; exact hS.mul hB
  have hUc : U * coxU U = -Uᵀ := mul_reflProd_simple hU
  have key : (Sᵀ * B) * (S * coxU U) = (Sᵀ * B) * (coxeter (quivN N) * S) := by
    calc (Sᵀ * B) * (S * coxU U) = (Sᵀ * B * S) * coxU U := by simp only [Matrix.mul_assoc]
      _ = -Uᵀ := by rw [hSBS, hUc]
      _ = -(Sᵀ * Bᵀ * S) := by rw [← hSBS]; simp [transpose_mul, Matrix.mul_assoc]
      _ = Sᵀ * (B * coxeter (quivN N)) * S := by
        rw [cand_B_mul_cox h, Matrix.mul_neg, Matrix.neg_mul]
      _ = (Sᵀ * B) * (coxeter (quivN N) * S) := by simp only [Matrix.mul_assoc]
  calc S * coxU U = (Sᵀ * B)⁻¹ * ((Sᵀ * B) * (S * coxU U)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSB, Matrix.one_mul]
    _ = (Sᵀ * B)⁻¹ * ((Sᵀ * B) * (coxeter (quivN N) * S)) := by rw [key]
    _ = coxeter (quivN N) * S := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSB, Matrix.one_mul]

lemma cand_conj' (hU : IsUnitri U) (h : IsCand U ψ N S) : coxeter (quivN N) = S * coxU U * S⁻¹ := by
  rw [cand_conj hU h, Matrix.mul_assoc, mul_nonsing_inv S h.2.2.1, Matrix.mul_one]

/-- **Equal characteristic polynomials.** -/
theorem cand_charpoly (hU : IsUnitri U) (h : IsCand U ψ N S) :
    (coxeter (quivN N)).charpoly = (coxU U).charpoly := by
  rw [cand_conj' hU h]
  exact charpoly_units_conj (nonsingInvUnit S h.2.2.1) (coxU U)

theorem cand_trace (hU : IsUnitri U) (h : IsCand U ψ N S) : trace (coxeter (quivN N)) = trace (coxU U) := by
  rw [cand_conj' hU h, trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul S h.2.2.1, Matrix.one_mul]

/-- **The bound on `N`.** -/
theorem cand_N_le (hU : IsUnitri U) (h : IsCand U ψ N S) (i j : Fin n) : N i j ≤ n + trace (coxU U) := by
  have hsum := sum_sq_le_trace (quivN_skew N) (quivN_upper h)
  rw [cand_trace hU h] at hsum
  rcases lt_or_ge i j with hij | hji
  · have hle : N i j ^ 2 ≤ ∑ a, ∑ b, (if a < b then quivN N a b ^ 2 else 0) := by
      have h1 : (if i < j then quivN N i j ^ 2 else 0) ≤ ∑ b, (if i < b then quivN N i b ^ 2 else 0) :=
        Finset.single_le_sum (f := fun b => if i < b then quivN N i b ^ 2 else 0)
          (fun b _ => ite_nonneg (sq_nonneg _) le_rfl) (Finset.mem_univ j)
      have h2 : ∑ b, (if i < b then quivN N i b ^ 2 else 0) ≤
          ∑ a, ∑ b, (if a < b then quivN N a b ^ 2 else 0) :=
        Finset.single_le_sum (f := fun a => ∑ b, if a < b then quivN N a b ^ 2 else 0)
          (fun a _ => Finset.sum_nonneg fun b _ => ite_nonneg (sq_nonneg _) le_rfl) (Finset.mem_univ i)
      rw [if_pos hij, quivN_apply_lt h hij] at h1
      linarith
    have h0 := h.1 i j
    nlinarith
  · rw [h.2.1 i j hji]
    have : (0 : ℤ) ≤ ∑ a, ∑ b, (if a < b then quivN N a b ^ 2 else 0) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ite_nonneg (sq_nonneg _) le_rfl
    linarith

end Cand

end QuiverMutation.UserImpl
