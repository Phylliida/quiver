import QuiverMutation.Paper.Time.CostRun
import QuiverMutation.Paper.Time.SubresChain

/-!
# Size of the coefficients of `f` on every input (Paper §8.3, steps 3–5)

"The sum of the absolute values of its coefficients is less than `D`." We prove the coefficient bound
`|f_k| ≤ FB n β = n!((β + 1)(2n + 2))ⁿ` for every connected `B`: the cleared pencil has entries
`tⁿ + t^{n+1}` and `±b_{ij} t^e` with `e ≤ 2n`, all majorized by `(β + 1)(1 + t + ⋯ + t^{2n+1})`, and the
determinant of a matrix of majorized entries is majorized by `n!·qⁿ` (`LinAlg.maj_det`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Plane.Laurent

variable {m : ℕ}

/-- The coefficient bound for `f`. -/
def FB (n β : ℕ) : ℕ := n.factorial * ((β + 1) * (2 * n + 2)) ^ n

/-- The majorant of the entries of the cleared pencil. -/
noncomputable def qMaj (n β : ℕ) : ℤ[X] := C ((β : ℤ) + 1) * ∑ e ∈ Finset.range (2 * n + 2), X ^ e

lemma coeff_qMaj (n β k : ℕ) : (qMaj n β).coeff k = if k < 2 * n + 2 then (β : ℤ) + 1 else 0 := by
  simp only [qMaj, coeff_C_mul, finset_sum_coeff, coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> simp

lemma toPoly_mono (e : ℕ) (c : ℤ) : LP.toPoly (Exact.mono e c) = C c * X ^ e := by
  have := toPoly_shiftX e [c]
  simp only [shiftX] at this
  rw [Exact.mono, this]; simp; ring

/-- The polynomial matrix of the cleared pencil. -/
noncomputable def clearedP (B : Mat (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X] :=
  (cleared B).map LP.toPoly

lemma toPoly_detCl (B : Mat (m + 1)) : LP.toPoly (detCl B) = (clearedP B).det := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) (Int.castRingHom ℝ).injective_int
  apply Polynomial.funext
  intro t
  rw [← rP_eq, ← lpEval_eq, detCl, detP_eval, eval_map, ← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [atR, map_apply, RingHom.mapMatrix_apply, clearedP, coe_eval₂RingHom]
  rw [lpEval_eq, rP_eq, eval_map]

lemma maj_cleared {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (i j : Fin (m + 1)) :
    LinAlg.Maj (clearedP B i j) (qMaj (m + 1) (betaB B)) := by
  intro k
  rw [coeff_qMaj]
  simp only [clearedP, map_apply, cleared, of_apply]
  have hβ := abs_le_betaB B i j
  split_ifs with h1 h2 h2
  · rw [LP.toPoly_add, toPoly_mono, toPoly_mono, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    split_ifs <;> simp <;> omega
  · rw [LP.toPoly_add, toPoly_mono, toPoly_mono, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  · rw [toPoly_mono, coeff_C_mul, coeff_X_pow]
    split_ifs with h3
    · rw [mul_one, abs_mul, show |parity (power B i j)| = 1 from QuiverMutation.Plane.Bit.phase_abs _, mul_one, abs_neg]
      linarith
    · simp; positivity
  · rw [toPoly_mono, coeff_C_mul, coeff_X_pow]
    split_ifs with h3
    · exfalso
      have hp : power B i j ≤ (m : ℤ) := by
        unfold power
        by_cases nz : B i j = 0
        · simp [Plane.Laurent.coeff, nz]
        · have := abs_le.mp (coeff_bound hb co nz); split <;> omega
      have : (((m : ℤ) + 1 + power B i j).toNat) < 2 * (m + 1) + 2 := by omega
      omega
    · simp

lemma coeff_le_eval_one {q : ℤ[X]} (hq : ∀ i, 0 ≤ q.coeff i) (k : ℕ) : q.coeff k ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ q.natDegree
  · exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_nonneg fun i _ => hq i

/-- **The coefficients of the cleared determinant are at most `FB n β`.** -/
theorem abs_coeff_detCl_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (k : ℕ) :
    |(LP.toPoly (detCl B)).coeff k| ≤ FB (m + 1) (betaB B) := by
  rw [toPoly_detCl]
  have hM := LinAlg.maj_det (clearedP B) (qMaj (m + 1) (betaB B)) (maj_cleared hb co)
  rw [Fintype.card_fin] at hM
  refine (hM k).trans ((coeff_le_eval_one (fun i => hM.nonneg i) k).trans (le_of_eq ?_))
  simp only [eval_mul, eval_C, eval_pow, qMaj, eval_finset_sum, eval_X, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, FB]
  push_cast; ring

/-- **The coefficients of `f` are at most `FB n β`.** -/
theorem abs_fList_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (k : ℕ) :
    |(fList B).getD k 0| ≤ FB (m + 1) (betaB B) := by
  rw [fList, getD_trim, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    ← LP.coeff_toPoly]
  exact abs_coeff_detCl_le hb co _

end QuiverMutation.Paper
