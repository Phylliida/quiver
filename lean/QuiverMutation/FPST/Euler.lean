import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Casals' graded Euler matrix and its graded-mutation congruence (matrix level)

Notes: `docs/formalization-survey/fpst/EULER-NOTE.md` (§2–§3).

[C] R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484.

Let `Λ = ℤ[t, t⁻¹]` (`LaurentPolynomial ℤ`), `t = T 1`, and `\bar f(t) = f(t⁻¹)` (`LaurentPolynomial.invert`).
For a graded quiver `(Q, d)` the *arrow polynomials* are `A i j = Σ_{a : i → j} t^{d a}`; Casals' graded Euler
matrix [C, Prop. 3.6] is

  `E i j = (1 - t) δ_ij - Σ_{a : j → i} t^{d a} + Σ_{a : i → j} t^{1 - d a} = (1 - t) δ_ij - A j i + t \bar{A i j}`.

Here everything is stated for an arbitrary matrix `A : Matrix (Fin n) (Fin n) Λ` (`eulerMat A`); the graded
quiver layer is `FPST/Graded.lean`.

* `preMutL k A`: arrow polynomials of Casals' left graded pre-mutation [C, (2.2)–(2.4)]
  (`[ba] ↦ d a + d b`, `a* ↦ 1 - d a`, `b* ↦ - d b`).
* `mutMat k A`: the identity with row `k` replaced by `(\bar{A k j})_{j ≠ k}` and `-1` at `(k, k)`.
* **`eulerMat_preMutL`** (Theorem A of the note): if `A k k = 0` then
  `eulerMat (preMutL k A) = (mutMat k A)† * eulerMat A * mutMat k A`, where `M† = (M.map invert)ᵀ`.
* `eulerMat_add_balanced`: adding a *balanced* matrix (`T j i = t * \bar{T i j}`, the arrow polynomial of pairs
  of opposite arrows with degree sum one, i.e. of a trivial graded QP) does not change `eulerMat`.
* `mutMat_mul_self : M * M = 1`, `det_mutMat : det M = -1`.
* `cokerEquivOfMul`: `E' = P * E * Q` with `P, Q` invertible gives `coker E ≃ₗ[Λ] coker E'`.
-/

namespace QuiverMutation.FPST

open Matrix LaurentPolynomial

/-- The Laurent polynomial ring `Λ = ℤ[t, t⁻¹]`. -/
abbrev Λ := LaurentPolynomial ℤ

/-- Square matrices over `Λ`. -/
abbrev LMat (n : ℕ) := Matrix (Fin n) (Fin n) Λ

variable {n : ℕ}

@[simp] lemma invert_invert (f : Λ) : invert (invert f) = f := involutive_invert f

lemma T_one_mul_T_neg_one : (T 1 : Λ) * T (-1) = 1 := by rw [← T_add]; simp

/-- `M† = \bar{M}ᵀ` (conjugate transpose for the involution `t ↦ t⁻¹`). -/
noncomputable def dagger (M : LMat n) : LMat n := (M.map invert)ᵀ

@[simp] lemma dagger_apply (M : LMat n) (i j : Fin n) : dagger M i j = invert (M j i) := rfl

/-- **Casals' graded Euler matrix** [C, Prop. 3.6] in terms of the arrow polynomials `A`:
`E i j = (1 - t) δ_ij - A j i + t \bar{A i j}`. -/
noncomputable def eulerMat (A : LMat n) : LMat n :=
  Matrix.of fun i j => (if i = j then 1 - T 1 else 0) - A j i + T 1 * invert (A i j)

lemma eulerMat_apply (A : LMat n) (i j : Fin n) :
    eulerMat A i j = (if i = j then 1 - T 1 else 0) - A j i + T 1 * invert (A i j) := rfl

/-- Arrow polynomials of Casals' **left graded pre-mutation** at `k` [C, §2.5, (2.2)–(2.4)]: for `i, j ≠ k` the
old arrows plus the composites `[ba] : i → j` (degree `d a + d b`), arrows `k → j` are the `a*` for `a : j → k`
(degree `1 - d a`), arrows `i → k` are the `b*` for `b : k → i` (degree `- d b`). -/
noncomputable def preMutL (k : Fin n) (A : LMat n) : LMat n :=
  Matrix.of fun i j =>
    if i = k then T 1 * invert (A j k)
    else if j = k then invert (A k i)
    else A i j + A i k * A k j

/-- Arrow polynomials of Casals' **right graded pre-mutation** [C, Rem. 2.14] (`a* ↦ - d a`, `b* ↦ 1 - d b`). -/
noncomputable def preMutR (k : Fin n) (A : LMat n) : LMat n :=
  Matrix.of fun i j =>
    if i = k then invert (A j k)
    else if j = k then T 1 * invert (A k i)
    else A i j + A i k * A k j

/-- The matrix equal to the identity except for row `k`, which is `v`. -/
noncomputable def rowMat (k : Fin n) (v : Fin n → Λ) : LMat n :=
  Matrix.of fun i j => if i = k then v j else if i = j then 1 else 0

lemma rowMat_apply (k : Fin n) (v : Fin n → Λ) (i j : Fin n) :
    rowMat k v i j = if i = k then v j else if i = j then 1 else 0 := rfl

lemma preMutL_apply (k : Fin n) (A : LMat n) (i j : Fin n) :
    preMutL k A i j = if i = k then T 1 * invert (A j k)
      else if j = k then invert (A k i) else A i j + A i k * A k j := rfl

lemma preMutR_apply (k : Fin n) (A : LMat n) (i j : Fin n) :
    preMutR k A i j = if i = k then invert (A j k)
      else if j = k then T 1 * invert (A k i) else A i j + A i k * A k j := rfl

/-- **The congruence matrix of a left graded mutation**: identity with row `k` replaced by
`(\bar{A k j})_{j ≠ k}` (`= Σ_{b : k → j} t^{- d b}`) and `-1` at `(k, k)`. At `t = 1` this is Tang's `Fmat`. -/
noncomputable def mutMat (k : Fin n) (A : LMat n) : LMat n :=
  rowMat k fun j => if j = k then -1 else invert (A k j)

/-- The congruence matrix of a right graded mutation: as `mutMat` but with `-t⁻¹` at `(k, k)`. -/
noncomputable def mutMatR (k : Fin n) (A : LMat n) : LMat n :=
  rowMat k fun j => if j = k then -T (-1) else invert (A k j)

/-- A matrix `T` is **balanced** if `T j i = t * \bar{T i j}` for all `i, j`: it is the arrow polynomial of a
family of pairs of opposite arrows `x : i → j`, `y : j → i` with `d x + d y = 1` (a trivial graded QP). -/
def IsBalanced (T' : LMat n) : Prop := ∀ i j, T' j i = T 1 * invert (T' i j)

/-! ### Products with `rowMat` -/

lemma mul_rowMat_apply (X : LMat n) (k : Fin n) (v : Fin n → Λ) (p j : Fin n) :
    (X * rowMat k v) p j = X p k * v j + if j = k then 0 else X p j := by
  rw [mul_apply]
  have : ∀ q, X p q * rowMat k v q j =
      (if q = k then X p k * v j else 0) + (if q = j then (if j = k then 0 else X p j) else 0) := by
    intro q
    by_cases hq : q = k
    · subst hq; by_cases hj : q = j
      · subst hj; simp [rowMat_apply]
      · simp [rowMat_apply, hj]
    · by_cases hqj : q = j
      · subst hqj; simp [rowMat_apply, hq]
      · simp [rowMat_apply, hq, hqj]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma dagger_rowMat_mul_apply (Y : LMat n) (k : Fin n) (v : Fin n → Λ) (i j : Fin n) :
    (dagger (rowMat k v) * Y) i j = invert (v i) * Y k j + if i = k then 0 else Y i j := by
  rw [mul_apply]
  have : ∀ p, dagger (rowMat k v) i p * Y p j =
      (if p = k then invert (v i) * Y k j else 0) + (if p = i then (if i = k then 0 else Y i j) else 0) := by
    intro p
    by_cases hp : p = k
    · subst hp; by_cases hi : p = i
      · subst hi; simp [rowMat_apply]
      · simp [rowMat_apply, hi]
    · by_cases hpi : p = i
      · subst hpi; simp [rowMat_apply, hp]
      · simp [rowMat_apply, hp, hpi]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The general formula `(R† X R) i j` for `R = rowMat k v`. -/
lemma dagger_rowMat_mul_mul_apply (X : LMat n) (k : Fin n) (v : Fin n → Λ) (i j : Fin n) :
    (dagger (rowMat k v) * X * rowMat k v) i j =
      invert (v i) * (X k k * v j + if j = k then 0 else X k j) +
        if i = k then 0 else (X i k * v j + if j = k then 0 else X i j) := by
  rw [Matrix.mul_assoc, dagger_rowMat_mul_apply, mul_rowMat_apply, mul_rowMat_apply]

/-! ### Theorem A -/

/-- **Theorem A** (EULER-NOTE §3, Theorem 3.1): the graded Euler matrix of the left graded pre-mutation at a
loop-free vertex `k` is the †-congruence of the old one by `mutMat k A`. -/
theorem eulerMat_preMutL {k : Fin n} {A : LMat n} (hk : A k k = 0) :
    eulerMat (preMutL k A) = dagger (mutMat k A) * eulerMat A * mutMat k A := by
  refine Matrix.ext fun i j => ?_
  rw [mutMat, dagger_rowMat_mul_mul_apply]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj
      simp [eulerMat_apply, preMutL_apply, hk]
    · simp only [eulerMat_apply, preMutL_apply, hj, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, map_neg, map_one, invert_invert, map_mul, invert_T]
      have hT := T_one_mul_T_neg_one
      simp only [Ne.symm hj, if_false]
      linear_combination (A j i) * hT
  · by_cases hj : j = k
    · subst hj
      simp only [eulerMat_apply, preMutL_apply, hi, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, invert_invert]
      ring
    · simp only [eulerMat_apply, preMutL_apply, hi, hj, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, map_add, map_mul, invert_invert, Ne.symm hj]
      by_cases hij : i = j
      · subst hij; simp only [if_true]; ring
      · simp only [hij, if_false]; ring

/-- The same for the right graded pre-mutation, with `mutMatR`. -/
theorem eulerMat_preMutR {k : Fin n} {A : LMat n} (hk : A k k = 0) :
    eulerMat (preMutR k A) = dagger (mutMatR k A) * eulerMat A * mutMatR k A := by
  refine Matrix.ext fun i j => ?_
  rw [mutMatR, dagger_rowMat_mul_mul_apply]
  have hT := T_one_mul_T_neg_one
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj
      simp only [eulerMat_apply, preMutR_apply, if_true, hk, map_zero, mul_zero, sub_zero, add_zero, map_neg,
        invert_T, neg_neg]
      linear_combination (T 1 - 1) * hT
    · simp only [eulerMat_apply, preMutR_apply, hj, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, map_neg, invert_T, neg_neg, invert_invert, Ne.symm hj]
      ring
  · by_cases hj : j = k
    · subst hj
      simp only [eulerMat_apply, preMutR_apply, hi, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, invert_invert, map_mul, invert_T]
      linear_combination (invert (A i j)) * hT
    · simp only [eulerMat_apply, preMutR_apply, hi, hj, if_true, if_false, hk, map_zero, mul_zero, sub_zero,
        add_zero, map_add, map_mul, invert_invert, Ne.symm hj]
      by_cases hij : i = j
      · subst hij; simp only [if_true]; ring
      · simp only [hij, if_false]; ring

/-- Balanced matrices are invisible to `eulerMat` ([C, Lemma 3.8]). -/
theorem eulerMat_add_balanced (A : LMat n) {T' : LMat n} (hT : IsBalanced T') :
    eulerMat (A + T') = eulerMat A := by
  refine Matrix.ext fun i j => ?_
  simp only [eulerMat_apply, Matrix.add_apply, map_add, hT i j]
  ring

theorem eulerMat_sub_balanced (A : LMat n) {T' : LMat n} (hT : IsBalanced T') :
    eulerMat (A - T') = eulerMat A := by
  conv_rhs => rw [← sub_add_cancel A T']
  rw [eulerMat_add_balanced _ hT]

lemma IsBalanced.add {T₁ T₂ : LMat n} (h₁ : IsBalanced T₁) (h₂ : IsBalanced T₂) :
    IsBalanced (T₁ + T₂) := by
  intro i j; simp only [Matrix.add_apply, map_add, h₁ i j, h₂ i j]; ring

lemma isBalanced_zero : IsBalanced (0 : LMat n) := by intro i j; simp

/-! ### The congruence matrices are invertible -/

lemma rowMat_eq_one_add (k : Fin n) (v : Fin n → Λ) :
    rowMat k v = 1 + replicateCol Unit (Pi.single k (1 : Λ)) * replicateRow Unit (v - Pi.single k 1) := by
  refine Matrix.ext fun i j => ?_
  simp only [rowMat_apply, Matrix.add_apply, one_apply, mul_apply, replicateCol_apply,
    replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
  by_cases hi : i = k
  · subst hi; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · simp [hi, Pi.single_apply]

theorem det_rowMat (k : Fin n) (v : Fin n → Λ) : (rowMat k v).det = v k := by
  rw [rowMat_eq_one_add, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply]

theorem det_mutMat (k : Fin n) (A : LMat n) : (mutMat k A).det = -1 := by
  rw [mutMat, det_rowMat]; simp

theorem det_mutMatR (k : Fin n) (A : LMat n) : (mutMatR k A).det = -T (-1) := by
  rw [mutMatR, det_rowMat]; simp

theorem mutMat_mul_self (k : Fin n) (A : LMat n) : mutMat k A * mutMat k A = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [mutMat, mul_rowMat_apply]
  by_cases hi : i = k
  · subst hi; by_cases hj : j = i
    · subst hj; simp [rowMat_apply]
    · simp [rowMat_apply, hj, Ne.symm hj]
  · by_cases hj : j = k
    · subst hj; simp [rowMat_apply, hi]
    · simp [rowMat_apply, hi, hj, one_apply]

lemma det_dagger (M : LMat n) : (dagger M).det = invert M.det := by
  rw [dagger, det_transpose, ← AlgEquiv.mapMatrix_apply, AlgEquiv.map_det]

theorem isUnit_det_mutMat (k : Fin n) (A : LMat n) : IsUnit (mutMat k A).det := by
  rw [det_mutMat]; exact isUnit_one.neg

theorem isUnit_det_mutMatR (k : Fin n) (A : LMat n) : IsUnit (mutMatR k A).det := by
  rw [det_mutMatR]; exact (isUnit_T _).neg

theorem isUnit_det_dagger {M : LMat n} (h : IsUnit M.det) : IsUnit (dagger M).det := by
  rw [det_dagger]; exact h.map _

/-! ### Cokernels -/

/-- The cokernel `Λⁿ ⧸ E Λⁿ` of a matrix over `Λ`. -/
abbrev Coker (E : LMat n) := (Fin n → Λ) ⧸ LinearMap.range (mulVecLin E)

/-- The linear automorphism `v ↦ P v` of `Λⁿ` for `det P` a unit. -/
noncomputable def mulVecEquiv {P : LMat n} (hP : IsUnit P.det) : (Fin n → Λ) ≃ₗ[Λ] (Fin n → Λ) :=
  LinearEquiv.ofLinear (mulVecLin P) (mulVecLin P⁻¹)
    (by rw [← mulVecLin_mul, mul_nonsing_inv _ hP, mulVecLin_one])
    (by rw [← mulVecLin_mul, nonsing_inv_mul _ hP, mulVecLin_one])

lemma range_mulVecLin_of_isUnit {Q : LMat n} (hQ : IsUnit Q.det) :
    LinearMap.range (mulVecLin Q) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro v
  exact ⟨Q⁻¹ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec]⟩

lemma map_range_of_mul {E E' P Q : LMat n} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : E' = P * E * Q) :
    Submodule.map ((mulVecEquiv hP : (Fin n → Λ) ≃ₗ[Λ] (Fin n → Λ)) : (Fin n → Λ) →ₗ[Λ] _)
      (LinearMap.range (mulVecLin E)) = LinearMap.range (mulVecLin E') := by
  have he : ((mulVecEquiv hP : (Fin n → Λ) ≃ₗ[Λ] (Fin n → Λ)) : (Fin n → Λ) →ₗ[Λ] _) =
      mulVecLin P := rfl
  rw [he, ← LinearMap.range_comp, ← mulVecLin_mul, h, mulVecLin_mul (P * E) Q,
    LinearMap.range_comp_of_range_eq_top _ (range_mulVecLin_of_isUnit hQ)]

/-- `E' = P E Q` with `P, Q ∈ GL_n(Λ)` induces an isomorphism of `Λ`-modules `coker E ≃ coker E'`
([C, Rem. 3.13]). -/
noncomputable def cokerEquivOfMul {E E' P Q : LMat n} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : E' = P * E * Q) : Coker E ≃ₗ[Λ] Coker E' :=
  Submodule.Quotient.equiv _ _ (mulVecEquiv hP) (map_range_of_mul hP hQ h)

/-- A †-congruence by `P ∈ GL_n(Λ)` induces an isomorphism of cokernels. -/
noncomputable def cokerEquivOfCongr {E E' P : LMat n} (hP : IsUnit P.det) (h : E' = dagger P * E * P) :
    Coker E ≃ₗ[Λ] Coker E' :=
  cokerEquivOfMul (isUnit_det_dagger hP) hP h

/-- **Corollary (Theorem A).** For `A k k = 0` and any balanced `T'`, the cokernels of the graded Euler matrices
before and after a left graded mutation (pre-mutation followed by deleting the balanced pairs `T'`) are
isomorphic `Λ`-modules. -/
noncomputable def cokerEquiv_preMutL {k : Fin n} {A T' : LMat n} (hk : A k k = 0) (hT : IsBalanced T') :
    Coker (eulerMat A) ≃ₗ[Λ] Coker (eulerMat (preMutL k A - T')) :=
  cokerEquivOfCongr (isUnit_det_mutMat k A) (by rw [eulerMat_sub_balanced _ hT, eulerMat_preMutL hk])

/-- The determinant is exactly invariant under left graded mutation. -/
theorem det_eulerMat_preMutL {k : Fin n} {A T' : LMat n} (hk : A k k = 0) (hT : IsBalanced T') :
    (eulerMat (preMutL k A - T')).det = (eulerMat A).det := by
  rw [eulerMat_sub_balanced _ hT, eulerMat_preMutL hk, det_mul, det_mul, det_dagger, det_mutMat]
  simp

/-- The determinant is exactly invariant under right graded mutation. -/
theorem det_eulerMat_preMutR {k : Fin n} {A T' : LMat n} (hk : A k k = 0) (hT : IsBalanced T') :
    (eulerMat (preMutR k A - T')).det = (eulerMat A).det := by
  rw [eulerMat_sub_balanced _ hT, eulerMat_preMutR hk, det_mul, det_mul, det_dagger, det_mutMatR]
  simp only [map_neg, invert_T, neg_neg]
  linear_combination (eulerMat A).det * T_one_mul_T_neg_one

end QuiverMutation.FPST
