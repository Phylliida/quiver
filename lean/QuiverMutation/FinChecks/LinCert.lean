import Mathlib
import QuiverMutation.LinAlg.Berkowitz

/-!
# Certificates for ranks, determinants and characteristic polynomials of integer matrices

* `det_eq_berk`: `det M = (−1)ⁿ · (berk n M)₀` (the Berkowitz algorithm `LinAlg.berk` is computed by
  `decide`).
* `charpoly_eq_of_berk`: if `berk n A = L` then `χ_A = ∑ L_i Xⁱ`.
* `qrank`: the rank over `ℚ`; `le_qrank_of_minor` (a nonzero `r × r` minor gives `rank ≥ r`) and
  `qrank_add_le_of_kernel` (an `n × c` kernel matrix with a nonzero `c × c` minor gives `rank + c ≤ n`).
-/

namespace FinChecks

open QuiverMutation Matrix Polynomial

theorem det_eq_berk {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    M.det = (-1) ^ r * (LinAlg.berk r M).getD 0 0 := by
  rw [LinAlg.berk_getD, det_eq_sign_charpoly_coeff]; simp

theorem charpoly_eq_of_berk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (L : List ℤ)
    (h : LinAlg.berk n A = L) : A.charpoly = ∑ i ∈ Finset.range (n + 1), C (L.getD i 0) * X ^ i := by
  ext k
  rw [Polynomial.finset_sum_coeff, ← LinAlg.berk_getD, h]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hk
    simp only [Finset.mem_range, not_lt] at hk
    have hl : L.length = n + 1 := by rw [← h, LinAlg.berk_length]
    rw [List.getD_eq_default _ _ (by omega : L.length ≤ k)]
    simp

/-- Rank over `ℚ` of an integer matrix. -/
noncomputable def qrank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ := (A.map (Int.cast : ℤ → ℚ)).rank

theorem le_qrank_of_minor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (rows : Fin r → Fin m)
    (cols : Fin r → Fin n) (h : (A.submatrix rows cols).det ≠ 0) : r ≤ qrank A := by
  have hsub : (A.map (Int.cast : ℤ → ℚ)).submatrix rows cols =
      (A.submatrix rows cols).map (Int.cast : ℤ → ℚ) := rfl
  have hdet : ((A.submatrix rows cols).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast h
  have hu : IsUnit ((A.submatrix rows cols).map (Int.cast : ℤ → ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have := rank_of_isUnit _ hu
  simp only [Fintype.card_fin] at this
  calc r = ((A.map (Int.cast : ℤ → ℚ)).submatrix rows cols).rank := by rw [hsub, this]
    _ ≤ qrank A := rank_submatrix_le _ _ _

theorem qrank_add_le_of_kernel {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (K : Matrix (Fin n) (Fin c) ℤ)
    (hAK : A * K = 0) (rowsK : Fin c → Fin n) (hK : (K.submatrix rowsK id).det ≠ 0) :
    qrank A + c ≤ n := by
  have hc : c ≤ qrank K := le_qrank_of_minor K rowsK id hK
  set A' := A.map (Int.cast : ℤ → ℚ)
  set K' := K.map (Int.cast : ℤ → ℚ)
  have hAK' : A' * K' = 0 := by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) hAK
    simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at this
    exact this
  have hle : LinearMap.range K'.mulVecLin ≤ LinearMap.ker A'.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hAK']
    ext; simp
  have h1 := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
  have h2 := Submodule.finrank_mono hle
  simp only [Module.finrank_fin_fun] at h1
  have : qrank K = Module.finrank ℚ (LinearMap.range K'.mulVecLin) := rfl
  have : qrank A = Module.finrank ℚ (LinearMap.range A'.mulVecLin) := rfl
  omega

/-- Rank certificate: a nonzero `r × r` minor and an `n × c` kernel matrix with a nonzero `c × c`
minor, `r + c = n`, give `rank A = r` over `ℚ`. -/
theorem qrank_eq {m n r c : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hrc : r + c = n)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) (h : (A.submatrix rows cols).det ≠ 0)
    (K : Matrix (Fin n) (Fin c) ℤ) (hAK : A * K = 0) (rowsK : Fin c → Fin n)
    (hK : (K.submatrix rowsK id).det ≠ 0) : qrank A = r := by
  have := le_qrank_of_minor A rows cols h
  have := qrank_add_le_of_kernel A K hAK rowsK hK
  omega

/-- A left multiple `X M = d·I` with `d ≠ 0` certifies `det M ≠ 0` (cheap to check for large `M`). -/
theorem det_ne_zero_of_left_mul {r : ℕ} (M X : Matrix (Fin r) (Fin r) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h : X * M = d • (1 : Matrix (Fin r) (Fin r) ℤ)) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one, Fintype.card_fin] at this
  have h2 : d ^ r = 0 := this.symm
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp at h2
  · exact hd ((pow_eq_zero_iff hr.ne').mp h2)

end FinChecks
