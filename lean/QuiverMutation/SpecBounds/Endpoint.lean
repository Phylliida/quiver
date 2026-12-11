import QuiverMutation.SpecBounds.Mahler
import QuiverMutation.TheoremA
import QuiverMutation.Spectral

/-!
# Endpoint bounds (R15.3): adjugate identity and Mahler-measure value bounds

`docs/adjacent-descent/PROVER-INSIGHTS.md`, R15.3, and `docs/RESULTS.md` ("Endpoint bounds (R15)").
Let `U` be an integer upper unitriangular matrix with `|U_{ik}| ≤ β`, `c = s₁ ⋯ sₙ` its Coxeter matrix
(`cox U = reflProd (U + Uᵀ) simple`, so `U c = −Uᵀ`), and `H = n! (2(β+1))ⁿ` (`Hb n β`).

* `adj_eq`: **`adj(zI − c) = adj(zU + Uᵀ) U`** over any commutative ring (uses `det U = 1`); equivalently
  `adj(c − zI) = (−1)^{n−1} adj(Uᵀ + zU) U`.
* `norm_aeval_adjPoly_le`: the entries `P = adj(XI − c)_{rk} ∈ ℤ[X]` satisfy `|P(z)| ≤ H max(1,|z|)^{n−1}`.
* `mahlerProd_cox_le`: the Mahler measure of the Coxeter polynomial `f = det(XI − c) = det(XU + Uᵀ)` is `≤ H`
  (`|f| ≤ H` on the unit circle); in particular every eigenvalue has modulus `≤ H` (`norm_root_le_Hb`).
* `endpoint_upper`, `endpoint_lower`: **a nonzero value `adj(αI − c)_{rk}` at a real eigenvalue `α` lies in
  `[H^{−2(n−1)}, Hⁿ]`** (the norm argument `norm_value_lower`).
* `endpoint_ratio`: for two real eigenvalues `α₁, α₂` (e.g. `ρ^{±1}`) and `adj(α₁I − c)_{r₁k} ≠ 0`,
  `|adj(α₂I − c)_{r₂k}| ≤ H^{3n−2} |adj(α₁I − c)_{r₁k}|`: the endpoints `−λ₋(e_k)/λ₊(e_k)` are `≤ H^{3n−2}`.
-/

namespace QuiverMutation

open Matrix Polynomial SpecBounds

variable {n : ℕ}

namespace Endpoint

/-- The coefficient bound `H = n! (2(β+1))ⁿ` of R15.3. -/
def Hb (n β : ℕ) : ℕ := n.factorial * (2 * (β + 1)) ^ n

lemma one_le_Hb (n β : ℕ) : 1 ≤ Hb n β :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero n) (pow_ne_zero _ (by omega)))

lemma one_le_Hb_real (n β : ℕ) : (1 : ℝ) ≤ Hb n β := by exact_mod_cast one_le_Hb n β

/-- The Coxeter matrix `s₁ ⋯ sₙ` of the unitriangular `U` (`= −U⁻¹Uᵀ`). -/
abbrev cox (U : Mat n) : Mat n := reflProd (U + Uᵀ) simple

/-- The adjugate entry `adj(X I − c)_{rk} ∈ ℤ[X]`. -/
noncomputable def adjPoly (U : Mat n) (r k : Fin n) : ℤ[X] := adjugate (charmatrix (cox U)) r k

section Ring

variable {R : Type*} [CommRing R]

lemma charmatrix_map_aeval (M : Mat n) (z : R) :
    (charmatrix M).map (aeval z) = scalar (Fin n) z - M.map (Int.castRingHom R) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]
  · simp [charmatrix_apply_ne _ _ _ h, h]

lemma aeval_adjPoly (U : Mat n) (r k : Fin n) (z : R) :
    aeval z (adjPoly U r k) = adjugate (scalar (Fin n) z - (cox U).map (Int.castRingHom R)) r k := by
  have h := RingHom.map_adjugate (aeval z).toRingHom (charmatrix (cox U))
  have h' := congrFun (congrFun h r) k
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h'
  rw [← charmatrix_map_aeval]
  exact h'

lemma aeval_charpoly_cox (U : Mat n) (z : R) :
    aeval z (cox U).charpoly = (scalar (Fin n) z - (cox U).map (Int.castRingHom R)).det := by
  rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← charpoly_map, eval_charpoly]

variable {U : Mat n}

lemma det_map_U (hU : IsUnitri U) : (U.map (Int.castRingHom R)).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_one_of_unitri hU, map_one]

/-- `zU + Uᵀ = U (zI − c)`. -/
lemma gram_factor (hU : IsUnitri U) (z : R) :
    z • U.map (Int.castRingHom R) + (U.map (Int.castRingHom R))ᵀ =
      U.map (Int.castRingHom R) * (scalar (Fin n) z - (cox U).map (Int.castRingHom R)) := by
  have h := congrArg (fun M : Mat n => M.map (Int.castRingHom R)) (mul_reflProd_simple hU)
  simp only [Matrix.map_mul, Matrix.map_neg, Matrix.transpose_map] at h
  rw [Matrix.mul_sub, h, scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  ext i j; simp [sub_neg_eq_add]

/-- **The adjugate identity** `adj(zI − c) = adj(zU + Uᵀ) U`. -/
theorem adj_eq (hU : IsUnitri U) (z : R) :
    adjugate (scalar (Fin n) z - (cox U).map (Int.castRingHom R)) =
      adjugate (z • U.map (Int.castRingHom R) + (U.map (Int.castRingHom R))ᵀ) *
        U.map (Int.castRingHom R) := by
  rw [gram_factor hU z, adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul, det_map_U hU, one_smul,
    Matrix.mul_one]

/-- `det(zI − c) = det(zU + Uᵀ)`. -/
theorem det_eq (hU : IsUnitri U) (z : R) :
    (scalar (Fin n) z - (cox U).map (Int.castRingHom R)).det =
      (z • U.map (Int.castRingHom R) + (U.map (Int.castRingHom R))ᵀ).det := by
  rw [gram_factor hU z, det_mul, det_map_U hU, one_mul]

end Ring

/-! ### Pointwise bounds over `ℂ` -/

lemma norm_det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ m.factorial * x ^ m := by
  have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) hx
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

lemma norm_adjugate_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x)
    (i j : Fin m) : ‖adjugate A i j‖ ≤ (m - 1).factorial * x ^ (m - 1) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa using norm_det_le _ (fun a b => hx _ _)

variable {U : Mat n} {β : ℕ}

lemma norm_U_le (hβ : ∀ i k, |U i k| ≤ β) (i k : Fin n) :
    ‖((U i k : ℤ) : ℂ)‖ ≤ β := by
  rw [Complex.norm_intCast]; exact_mod_cast hβ i k

lemma entry_bound (hβ : ∀ i k, |U i k| ≤ β) (z : ℂ) (a b : Fin n) :
    ‖(z • U.map (Int.castRingHom ℂ) + (U.map (Int.castRingHom ℂ))ᵀ) a b‖ ≤
      2 * ((β : ℝ) + 1) * max 1 ‖z‖ := by
  simp only [add_apply, smul_apply, map_apply, transpose_apply, smul_eq_mul, eq_intCast]
  have h1 := norm_U_le hβ a b
  have h2 := norm_U_le hβ b a
  have hm1 : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hmz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  calc ‖z * ((U a b : ℤ) : ℂ) + ((U b a : ℤ) : ℂ)‖
      ≤ ‖z‖ * ‖((U a b : ℤ) : ℂ)‖ + ‖((U b a : ℤ) : ℂ)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ max 1 ‖z‖ * β + max 1 ‖z‖ * β := by
        gcongr
        calc ‖((U b a : ℤ) : ℂ)‖ ≤ β := h2
          _ = 1 * β := (one_mul _).symm
          _ ≤ max 1 ‖z‖ * β := by gcongr
    _ ≤ 2 * ((β : ℝ) + 1) * max 1 ‖z‖ := by nlinarith

/-- **Entry polynomials of `adj(XI − c)`**: `|P(z)| ≤ H max(1,|z|)^{n−1}`. -/
theorem norm_aeval_adjPoly_le (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) (r k : Fin n) (z : ℂ) :
    ‖aeval z (adjPoly U r k)‖ ≤ (Hb n β : ℝ) * max 1 ‖z‖ ^ (n - 1) := by
  rw [aeval_adjPoly, adj_eq hU, mul_apply]
  set K : ℝ := 2 * ((β : ℝ) + 1) * max 1 ‖z‖ with hK
  have hadj : ∀ j, ‖adjugate (z • U.map (Int.castRingHom ℂ) + (U.map (Int.castRingHom ℂ))ᵀ) r j‖ ≤
      (n - 1).factorial * K ^ (n - 1) := fun j => norm_adjugate_le _ (entry_bound hβ z) r j
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  have hsum : ‖∑ j, adjugate (z • U.map (Int.castRingHom ℂ) + (U.map (Int.castRingHom ℂ))ᵀ) r j *
      U.map (Int.castRingHom ℂ) j k‖ ≤ ∑ _j : Fin n, ((n - 1).factorial * K ^ (n - 1)) * β := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hadj j) (by simpa using norm_U_le hβ j k) (norm_nonneg _) (by positivity)
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Hb
  rcases n with _ | m
  · simp
  · have hK' : K ^ m = (2 * ((β : ℝ) + 1)) ^ m * max 1 ‖z‖ ^ m := by rw [hK, mul_pow]
    rw [Nat.add_sub_cancel, hK']
    set X : ℝ := ((m : ℝ) + 1) * m.factorial * (2 * ((β : ℝ) + 1)) ^ m * max 1 ‖z‖ ^ m with hXdef
    have hX : 0 ≤ X := by positivity
    have hb : (β : ℝ) ≤ 2 * ((β : ℝ) + 1) := by linarith
    have := mul_le_mul_of_nonneg_left hb hX
    calc _ = X * β := by rw [hXdef]; push_cast; ring
      _ ≤ X * (2 * ((β : ℝ) + 1)) := this
      _ = _ := by rw [hXdef, Nat.factorial_succ]; push_cast; ring

/-- **Mahler measure of the Coxeter polynomial**: `M(det(XI − c)) ≤ H`. -/
theorem mahlerProd_cox_le (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) :
    mahlerProd (cox U).charpoly ≤ Hb n β := by
  apply mahlerProd_le_of_circle (charpoly_monic _) (one_le_Hb_real n β)
  intro z hz
  rw [aeval_charpoly_cox, det_eq hU]
  have := norm_det_le _ (entry_bound hβ z)
  rw [hz, max_self, mul_one] at this
  unfold Hb; push_cast; exact this

/-! ### Values at real eigenvalues -/

lemma toReal_cox (U : Mat n) : toReal (cox U) = (cox U).map (Int.castRingHom ℝ) := rfl

lemma aeval_ofReal (P : ℤ[X]) (α : ℝ) : aeval (α : ℂ) P = ((aeval α P : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply]

lemma adjPoly_real (U : Mat n) (r k : Fin n) (α : ℝ) :
    ‖aeval (α : ℂ) (adjPoly U r k)‖ = |adjugate (scalar (Fin n) α - toReal (cox U)) r k| := by
  rw [aeval_ofReal, Complex.norm_real, Real.norm_eq_abs, aeval_adjPoly, toReal_cox]

lemma root_of_det (U : Mat n) {α : ℝ} (hdet : (scalar (Fin n) α - toReal (cox U)).det = 0) :
    aeval (α : ℂ) (cox U).charpoly = 0 := by
  rw [aeval_ofReal, aeval_charpoly_cox, ← toReal_cox, hdet, Complex.ofReal_zero]

/-- Every real eigenvalue of `c` is at most `H` in absolute value (`max(1,|α|) ≤ M(f) ≤ H`). -/
theorem norm_root_le_Hb (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) {α : ℝ}
    (hdet : (scalar (Fin n) α - toReal (cox U)).det = 0) : max 1 |α| ≤ Hb n β := by
  have h := max_one_norm_root_le (charpoly_monic (cox U)).ne_zero (root_of_det U hdet)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (mahlerProd_cox_le hU hβ)

/-- **Upper endpoint bound**: `|adj(αI − c)_{rk}| ≤ Hⁿ` at a real eigenvalue `α`. -/
theorem endpoint_upper (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) {α : ℝ}
    (hdet : (scalar (Fin n) α - toReal (cox U)).det = 0) (r k : Fin n) :
    |adjugate (scalar (Fin n) α - toReal (cox U)) r k| ≤ (Hb n β : ℝ) ^ n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => (h ▸ r).elim0)
  rw [← adjPoly_real]
  have h1 := norm_aeval_adjPoly_le hU hβ r k α
  have h2 := norm_root_le_Hb hU hβ hdet
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have hH : (0 : ℝ) ≤ Hb n β := by positivity
  calc _ ≤ (Hb n β : ℝ) * max 1 |α| ^ (n - 1) := h1
    _ ≤ (Hb n β : ℝ) * (Hb n β : ℝ) ^ (n - 1) := by
        gcongr
    _ = (Hb n β : ℝ) ^ n := by rw [← pow_succ']; congr 1; omega

/-- **Lower endpoint bound** (the norm argument): a nonzero `adj(αI − c)_{rk}` at a real eigenvalue `α` has
`|adj(αI − c)_{rk}| ≥ H^{−2(n−1)}`. -/
theorem endpoint_lower (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) {α : ℝ}
    (hdet : (scalar (Fin n) α - toReal (cox U)).det = 0) (r k : Fin n)
    (hne : adjugate (scalar (Fin n) α - toReal (cox U)) r k ≠ 0) :
    1 ≤ |adjugate (scalar (Fin n) α - toReal (cox U)) r k| * (Hb n β : ℝ) ^ (2 * (n - 1)) := by
  have hP : aeval (α : ℂ) (adjPoly U r k) ≠ 0 := by
    rw [aeval_ofReal, aeval_adjPoly, ← toReal_cox]; exact_mod_cast hne
  have h := norm_value_lower (charpoly_monic (cox U)) (root_of_det U hdet) hP (one_le_Hb_real n β)
    (norm_aeval_adjPoly_le hU hβ r k)
  rw [adjPoly_real, charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hM := mahlerProd_cox_le hU hβ
  have hM0 : 0 ≤ mahlerProd (cox U).charpoly := le_trans zero_le_one (one_le_mahlerProd _)
  have hH : (0 : ℝ) ≤ Hb n β := by positivity
  calc (1 : ℝ) ≤ _ := h
    _ ≤ |adjugate (scalar (Fin n) α - toReal (cox U)) r k| *
          ((Hb n β : ℝ) ^ (n - 1) * (Hb n β : ℝ) ^ (n - 1)) := by gcongr
    _ = _ := by rw [← pow_add, two_mul]

/-- **Endpoint ratio** (R15.3): for real eigenvalues `α₁, α₂` of `c` and `adj(α₁I − c)_{r₁k} ≠ 0`,
`|adj(α₂I − c)_{r₂k}| ≤ H^{3n−2} |adj(α₁I − c)_{r₁k}|`. -/
theorem endpoint_ratio (hU : IsUnitri U) (hβ : ∀ i k, |U i k| ≤ β) {α₁ α₂ : ℝ}
    (hdet₁ : (scalar (Fin n) α₁ - toReal (cox U)).det = 0)
    (hdet₂ : (scalar (Fin n) α₂ - toReal (cox U)).det = 0) (r₁ r₂ k : Fin n)
    (hne : adjugate (scalar (Fin n) α₁ - toReal (cox U)) r₁ k ≠ 0) :
    |adjugate (scalar (Fin n) α₂ - toReal (cox U)) r₂ k| ≤
      (Hb n β : ℝ) ^ (3 * n - 2) * |adjugate (scalar (Fin n) α₁ - toReal (cox U)) r₁ k| := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => (h ▸ k).elim0)
  have hup := endpoint_upper hU hβ hdet₂ r₂ k
  have hlo := endpoint_lower hU hβ hdet₁ r₁ k hne
  have hH : (0 : ℝ) ≤ (Hb n β : ℝ) ^ n := by positivity
  calc _ ≤ (Hb n β : ℝ) ^ n := hup
    _ ≤ (Hb n β : ℝ) ^ n * (|adjugate (scalar (Fin n) α₁ - toReal (cox U)) r₁ k| *
          (Hb n β : ℝ) ^ (2 * (n - 1))) := le_mul_of_one_le_right hH hlo
    _ = _ := by
        rw [show 3 * n - 2 = n + 2 * (n - 1) by omega, pow_add]; ring

end Endpoint

end QuiverMutation
