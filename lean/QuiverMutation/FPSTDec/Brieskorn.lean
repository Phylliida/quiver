import QuiverMutation.FPSTDec.KronDet

/-!
# `det (Xᵀ - t X)` for `X = U_p ⊗ U_q` is the Brieskorn polynomial of `x^{p+1} + y^{q+1}`

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2. See `KronDet.lean` for the strategy.

**`isBrieskorn_kronE`**: `det (Xᵀ - t X) · (1 - t^{p+1})(1 - t^{q+1}) = (1 - t^L)^d (1 - t)` in `ℤ[t]`, for
`X = pathU p ε ⊗ₖ pathU q ε'`, `L = lcm (p+1) (q+1)`, `d = gcd (p+1) (q+1)`, all `p, q, ε, ε'`.
-/

namespace QuiverMutation.FPSTDec

open Matrix Finset Polynomial
open scoped Kronecker

section ring

variable {S : Type*} [CommRing S]

/-- `U_n` over `S`. -/
def matU (S : Type*) [CommRing S] (n ε : ℕ) : Matrix (Fin n) (Fin n) S := (pathU n ε).map (Int.cast : ℤ → S)

/-- `N_n` over `S`. -/
def matN (S : Type*) [CommRing S] (n ε : ℕ) : Matrix (Fin n) (Fin n) S := (pathN n ε).map (Int.cast : ℤ → S)

/-- `H = (Uᵀ)⁻¹ U = (1 + N)ᵀ U`. -/
def matH (S : Type*) [CommRing S] (n ε : ℕ) : Matrix (Fin n) (Fin n) S := (1 + matN S n ε)ᵀ * matU S n ε

/-- `X = U_p ⊗ U_q`. -/
def kronX (S : Type*) [CommRing S] (p q ε ε' : ℕ) : Matrix (Fin p × Fin q) (Fin p × Fin q) S :=
  matU S p ε ⊗ₖ matU S q ε'

/-- `E(t) = Xᵀ - t X`. -/
def kronE (S : Type*) [CommRing S] (p q ε ε' : ℕ) (t : S) : Matrix (Fin p × Fin q) (Fin p × Fin q) S :=
  (kronX S p q ε ε')ᵀ - t • kronX S p q ε ε'

lemma matU_mapMatrix (n ε : ℕ) : matU S n ε = (Int.castRingHom S).mapMatrix (pathU n ε) := rfl

lemma inv_mul_matU (n ε : ℕ) : (1 + matN S n ε) * matU S n ε = 1 := by
  have h := congrArg (Int.castRingHom S).mapMatrix (inv_mul_pathU n ε)
  rw [map_mul, map_add, map_one] at h
  exact h

lemma matU_transpose_mul_matH (n ε : ℕ) : (matU S n ε)ᵀ * matH S n ε = matU S n ε := by
  rw [matH, ← Matrix.mul_assoc, ← transpose_mul, inv_mul_matU, transpose_one, Matrix.one_mul]

lemma fp_zero (n : ℕ) : fp n (0 : S) = 1 := by
  simp only [fp, neg_zero]
  rw [sum_range_succ']
  simp

lemma pencil_eq (n ε : ℕ) (s : S) : pencil n ε s = (matU S n ε)ᵀ - s • matU S n ε := rfl

lemma det_matU (n ε : ℕ) : (matU S n ε).det = 1 := by
  have h := det_pencil n ε (0 : S)
  rw [pencil_eq, zero_smul, sub_zero, det_transpose, fp_zero] at h
  exact h

lemma det_one_sub_matH (n ε : ℕ) (c : S) : (1 - c • matH S n ε).det = fp n c := by
  have h : (matU S n ε)ᵀ * (1 - c • matH S n ε) = pencil n ε c := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, matU_transpose_mul_matH, pencil_eq]
  have hd := congrArg det h
  rw [det_mul, det_transpose, det_matU, one_mul, det_pencil] at hd
  exact hd

lemma kronE_factor (p q ε ε' : ℕ) (t : S) :
    kronE S p q ε ε' t = ((matU S p ε)ᵀ ⊗ₖ (matU S q ε')ᵀ) * (1 - (t • matH S p ε) ⊗ₖ matH S q ε') := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← mul_kronecker_mul, Matrix.mul_smul, matU_transpose_mul_matH,
    matU_transpose_mul_matH, smul_kronecker, kronE, kronX, kroneckerMap_transpose]

/-- `det E(t) = ∏_l f_p(β_l t)` once `H_q` is diagonalized with eigenvalues `β`. -/
theorem det_kronE_eq_prod (p q ε ε' : ℕ) (t : S) (Q : Matrix (Fin q) (Fin q) S) (β : Fin q → S)
    (hQ : IsUnit Q.det) (hHQ : matH S q ε' * Q = Q * diagonal β) :
    (kronE S p q ε ε' t).det = ∏ l, fp p (β l * t) := by
  rw [kronE_factor, det_mul, det_kronecker, det_transpose, det_transpose, det_matU, det_matU, one_pow,
    one_pow, one_mul, det_one_sub_kron _ _ Q β hQ hHQ, one_mul]
  apply Finset.prod_congr rfl
  intro l _
  rw [smul_smul, det_one_sub_matH]

end ring

/-! ### Roots of unity -/

/-- `∏_{i<n} (1 - η^i y) = 1 - y^n` for a primitive `n`-th root of unity `η` in a domain. -/
lemma prod_one_sub_pow_mul {R : Type*} [CommRing R] [IsDomain R] {η : R} {n : ℕ} (hn : 0 < n)
    (hη : IsPrimitiveRoot η n) (y : R) : ∏ i ∈ range n, (1 - η ^ i * y) = 1 - y ^ n := by
  have h := X_pow_sub_C_eq_prod hη hn (rfl : y ^ n = y ^ n)
  have := congrArg (Polynomial.eval 1) h
  simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow, eval_prod] at this
  exact this.symm

/-- `∏_{i < m d} (1 - η^i y) = (1 - y^m)^d` for a primitive `m`-th root of unity `η`. -/
lemma prod_one_sub_pow_mul' {R : Type*} [CommRing R] [IsDomain R] {η : R} {m : ℕ} (hm : 0 < m)
    (hη : IsPrimitiveRoot η m) (y : R) (d : ℕ) :
    ∏ i ∈ range (m * d), (1 - η ^ i * y) = (1 - y ^ m) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    congr 1
    rw [← prod_one_sub_pow_mul hm hη y]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]

/-- The final product identity over `ℂ[X]`. -/
theorem prod_geom_brieskorn (p q : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (q + 1)) :
    (∏ l : Fin q, ∑ i ∈ range (p + 1), (C (ξ ^ (l.val + 1)) * X) ^ i) *
        ((1 - X ^ (p + 1)) * (1 - X ^ (q + 1))) =
      (1 - X ^ (Nat.lcm (p + 1) (q + 1))) ^ (Nat.gcd (p + 1) (q + 1)) * (1 - X : ℂ[X]) := by
  set a := p + 1
  set b := q + 1
  set d := Nat.gcd a b
  have hξ' : IsPrimitiveRoot (C ξ : ℂ[X]) b := hξ.map_of_injective (Polynomial.C_injective)
  -- (i) `(1 - X) ∏_{l<q} (1 - ξ^{l+1} X) = 1 - X^b`
  have h1 : (∏ i ∈ range q, (1 - (C ξ) ^ (i + 1) * X)) * (1 - X) = (1 - X ^ b : ℂ[X]) := by
    have := prod_one_sub_pow_mul (Nat.succ_pos q) hξ' X
    rw [prod_range_succ'] at this
    simpa using this
  -- (iii) `η = ξ^a` is a primitive `(b/d)`-th root
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos p)
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hm : 0 < b / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) hdb) hd
  have hη : IsPrimitiveRoot ((C ξ : ℂ[X]) ^ a) (b / d) := by
    have h1 : IsPrimitiveRoot ((C ξ : ℂ[X]) ^ d) (b / d) :=
      hξ'.pow (Nat.succ_pos q) (Nat.mul_div_cancel' hdb).symm
    have h2 := h1.pow_of_coprime (a / d) (Nat.coprime_div_gcd_div_gcd hd)
    rwa [← pow_mul, Nat.mul_div_cancel' hda] at h2
  have hL : Nat.lcm a b = a * (b / d) := by
    rw [Nat.lcm, Nat.mul_div_assoc _ hdb]
  have h3 : (∏ i ∈ range q, (1 - ((C ξ) ^ a) ^ (i + 1) * X ^ a)) * (1 - X ^ a) =
      ((1 - X ^ (Nat.lcm a b)) ^ d : ℂ[X]) := by
    have := prod_one_sub_pow_mul' hm hη (X ^ a) d
    rw [Nat.div_mul_cancel hdb, prod_range_succ'] at this
    rw [hL, pow_mul]
    simpa using this
  -- (ii) termwise geometric sums
  have h2 : (∏ l : Fin q, ∑ i ∈ range a, (C (ξ ^ (l.val + 1)) * X) ^ i) *
      ∏ i ∈ range q, (1 - (C ξ) ^ (i + 1) * X) = ∏ i ∈ range q, (1 - ((C ξ) ^ a) ^ (i + 1) * X ^ a) := by
    rw [Fin.prod_univ_eq_prod_range (fun l => ∑ i ∈ range a, (C (ξ ^ (l + 1)) * X) ^ i), ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow, geom_sum_mul_neg, mul_pow, ← pow_mul, ← pow_mul, mul_comm (l + 1) a]
  calc (∏ l : Fin q, ∑ i ∈ range a, (C (ξ ^ (l.val + 1)) * X) ^ i) * ((1 - X ^ a) * (1 - X ^ b))
      = (∏ l : Fin q, ∑ i ∈ range a, (C (ξ ^ (l.val + 1)) * X) ^ i) *
          ((1 - X ^ a) * ((∏ i ∈ range q, (1 - (C ξ) ^ (i + 1) * X)) * (1 - X))) := by rw [h1]
    _ = ((∏ l : Fin q, ∑ i ∈ range a, (C (ξ ^ (l.val + 1)) * X) ^ i) *
          ∏ i ∈ range q, (1 - (C ξ) ^ (i + 1) * X)) * (1 - X ^ a) * (1 - X) := by ring
    _ = _ := by rw [h2, h3]

/-! ### Assembly -/

/-- The eigenvalue condition for `H_q` over `ℂ`. -/
lemma det_sub_matH_eq_zero (q ε' : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (q + 1)) (l : Fin q) :
    ((-ξ ^ (l.val + 1)) • (1 : Matrix (Fin q) (Fin q) ℂ) - matH ℂ q ε').det = 0 := by
  set β : ℂ := -ξ ^ (l.val + 1)
  have hne1 : ξ ^ (l.val + 1) ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (by omega)
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (Nat.succ_ne_zero q)
  have hβ : β ≠ 0 := by simp [β, hξ0]
  have hfac : β • (1 : Matrix (Fin q) (Fin q) ℂ) - matH ℂ q ε' = β • (1 - β⁻¹ • matH ℂ q ε') := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  rw [hfac, det_smul, det_one_sub_matH]
  -- `f_q(β⁻¹) = Σ_{i ≤ q} ω^i = 0` with `ω = ξ^{-(l+1)}`
  have hω : -β⁻¹ = (ξ ^ (l.val + 1))⁻¹ := by simp [β, inv_neg]
  have hω1 : (ξ ^ (l.val + 1))⁻¹ ≠ 1 := fun h => hne1 (inv_eq_one.mp h)
  have hωq : ((ξ ^ (l.val + 1))⁻¹) ^ (q + 1) = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow, inv_one]
  have : fp q β⁻¹ = 0 := by
    rw [fp, hω, geom_sum_eq hω1, hωq, sub_self, zero_div]
  rw [this, mul_zero]

lemma kronE_map (p q ε ε' : ℕ) :
    (Polynomial.mapRingHom (Int.castRingHom ℂ)).mapMatrix (kronE ℤ[X] p q ε ε' X) = kronE ℂ[X] p q ε ε' X := by
  ext i j
  simp [kronE, kronX, matU, kroneckerMap_apply]

lemma matH_map (q ε' : ℕ) : (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix (matH ℂ q ε') = matH ℂ[X] q ε' := by
  ext i j
  simp [matH, matU, matN, mul_apply, one_apply, apply_ite]

/-- **The graded Euler determinant of `U_p ⊗ U_q`** (Thom–Sebastiani for `x^{p+1} + y^{q+1}`):
`det (Xᵀ - t X) · (1 - t^{p+1})(1 - t^{q+1}) = (1 - t^L)^d (1 - t)`. -/
theorem isBrieskorn_kronE (p q ε ε' : ℕ) : IsBrieskorn (p + 1) (q + 1) (kronE ℤ[X] p q ε ε' X).det := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ (q + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (q + 1) (Nat.succ_ne_zero q)⟩
  set β : Fin q → ℂ := fun l => -ξ ^ (l.val + 1)
  have hβ : Function.Injective β := by
    intro l l' h
    simp only [β, neg_inj] at h
    have := hξ.pow_inj (by omega : l.val + 1 < q + 1) (by omega : l'.val + 1 < q + 1) h
    exact Fin.ext (by omega)
  obtain ⟨Q, hQ, hHQ⟩ := exists_diag (matH ℂ q ε') β hβ (det_sub_matH_eq_zero q ε' hξ)
  have hQ' : IsUnit ((Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Q).det := by
    rw [← RingHom.map_det]; exact hQ.map _
  have hHQ' : matH ℂ[X] q ε' * (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Q =
      (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix Q * diagonal (fun l => C (β l)) := by
    rw [← matH_map, ← map_mul, hHQ, map_mul]
    congr 1
    ext i j
    simp [diagonal_apply]; split_ifs <;> simp
  have hdet := det_kronE_eq_prod p q ε ε' (X : ℂ[X]) _ _ hQ' hHQ'
  have hC : (kronE ℂ[X] p q ε ε' X).det * ((1 - X ^ (p + 1)) * (1 - X ^ (q + 1))) =
      (1 - X ^ (Nat.lcm (p + 1) (q + 1))) ^ (Nat.gcd (p + 1) (q + 1)) * (1 - X) := by
    rw [hdet, ← prod_geom_brieskorn p q hξ]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [fp, β, map_neg, map_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- transfer to `ℤ[X]`
  unfold IsBrieskorn
  apply Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int _)
  have hm := RingHom.map_det (Polynomial.mapRingHom (Int.castRingHom ℂ)) (kronE ℤ[X] p q ε ε' X)
  rw [kronE_map] at hm
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
  rw [show Polynomial.map (Int.castRingHom ℂ) (kronE ℤ[X] p q ε ε' X).det = (kronE ℂ[X] p q ε ε' X).det from hm]
  exact hC

end QuiverMutation.FPSTDec
