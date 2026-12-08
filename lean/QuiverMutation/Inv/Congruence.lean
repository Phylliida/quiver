import QuiverMutation.Tang.GMat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix invariants of mutation equivalence (wiki A1, A2; survey §1.1)

For a skew-symmetric integer matrix `B`, mutation at `k` is the congruence `μ_k B = Fᵀ B F` with
`F² = 1` (`Tang.gmutate_eq_FT_mul_mul`, `Tang.Fmat_mul_self`), and relabelling is the congruence by a
permutation matrix. Hence:

* `mutEquiv_congruence`: if `MutEquiv B B'` then `B' = Mᵀ B M` for some `M` with `det M = ±1`
  (integral congruence, wiki A2);
* `mutEquiv_det`: `det B' = det B`;
* `mutEquiv_rank`: `B` and `B'` have the same rank over `ℚ` (wiki A1);
* `mutEquiv_coker`: the cokernels `ℤⁿ ⧸ B ℤⁿ` and `ℤⁿ ⧸ B' ℤⁿ` are isomorphic abelian groups (the
  Smith normal form, equivalently the skew normal form, is a mutation invariant).
-/

namespace QuiverMutation.Inv

open Matrix Tang

variable {n : ℕ}

/-! ### The congruence matrix of a mutation word -/

/-- The congruence matrix of the word `ks` starting at `B`: the product `F₁ F₂ ⋯` of Tang's matrices
`Fmat k B_t` along the word. -/
def wordMat : List (Fin n) → Mat n → Mat n
  | [], _ => 1
  | k :: ks, B => Fmat k B * wordMat ks (mutate k B)

theorem isUnit_det_Fmat (k : Fin n) (B : Mat n) : IsUnit (Fmat k B).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ (Fmat_mul_self k B))

theorem isUnit_det_wordMat (ks : List (Fin n)) (B : Mat n) : IsUnit (wordMat ks B).det := by
  induction ks generalizing B with
  | nil => simp [wordMat]
  | cons k ks ih => rw [wordMat, det_mul]; exact (isUnit_det_Fmat k B).mul (ih _)

/-- Mutation along a word is the congruence by `wordMat`. -/
theorem mutateSeq_eq_wordMat {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) :
    mutateSeq ks B = (wordMat ks B)ᵀ * B * wordMat ks B := by
  induction ks generalizing B with
  | nil => simp [wordMat]
  | cons k ks ih =>
    rw [mutateSeq_cons, ih (mutate_isSkew hB), wordMat, mutate_eq_gmutate,
      gmutate_eq_FT_mul_mul (B := B) hB k, transpose_mul]
    simp only [Matrix.mul_assoc]

/-! ### Relabelling as a congruence -/

/-- The permutation matrix with `P i a = 1` iff `i = σ a`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Mat n := fun i a => if i = σ a then 1 else 0

theorem permMat_mul_transpose (σ : Equiv.Perm (Fin n)) : permMat σ * (permMat σ)ᵀ = 1 := by
  ext i j
  simp only [mul_apply, transpose_apply, permMat, one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro b _ hb
      have : i ≠ σ b := fun h => hb (by rw [h]; simp)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : i = σ b
    · have : j ≠ σ b := fun h2 => hij (h1.trans h2.symm)
      simp [this]
    · simp [h1]

theorem isUnit_det_permMat (σ : Equiv.Perm (Fin n)) : IsUnit (permMat σ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ (permMat_mul_transpose σ))

theorem relabel_eq_permMat (σ : Equiv.Perm (Fin n)) (C : Mat n) :
    relabel σ C = (permMat σ)ᵀ * C * permMat σ := by
  ext a b
  simp only [relabel_apply, mul_apply, transpose_apply, permMat, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Integral congruence -/

/-- **Integral congruence (wiki A2).** Mutation equivalent skew-symmetric matrices are congruent over
`ℤ`: `B' = Mᵀ B M` with `det M = ±1`. -/
theorem mutEquiv_congruence {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    ∃ M : Mat n, IsUnit M.det ∧ B' = Mᵀ * B * M := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨wordMat ks B * permMat π.symm, ?_, ?_⟩
  · rw [det_mul]; exact (isUnit_det_wordMat ks B).mul (isUnit_det_permMat _)
  · have e1 : B' = relabel π.symm (relabel π B') := (relabel_symm π B').symm
    rw [e1, ← hks, relabel_eq_permMat, mutateSeq_eq_wordMat hB, transpose_mul]
    simp only [Matrix.mul_assoc]

/-! ### Consequences of a unimodular congruence -/

section Congr

variable {M B B' : Mat n}

theorem det_eq_of_congr (hM : IsUnit M.det) (h : B' = Mᵀ * B * M) : B'.det = B.det := by
  have hsq := Int.isUnit_sq hM
  rw [h, det_mul, det_mul, det_transpose]
  calc M.det * B.det * M.det = M.det ^ 2 * B.det := by ring
    _ = B.det := by rw [hsq, one_mul]

theorem rank_eq_of_congr (hM : IsUnit M.det) (h : B' = Mᵀ * B * M) :
    (B'.map (Int.cast : ℤ → ℚ)).rank = (B.map (Int.cast : ℤ → ℚ)).rank := by
  set f := Int.castRingHom ℚ
  have hf : (Int.cast : ℤ → ℚ) = f := rfl
  have hMq : IsUnit (M.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hM.map f
  have hMqt : IsUnit (M.map f)ᵀ.det := by rw [det_transpose]; exact hMq
  rw [hf, h, Matrix.map_mul, Matrix.map_mul, transpose_map,
    rank_mul_eq_left_of_isUnit_det _ _ hMq, rank_mul_eq_right_of_isUnit_det _ _ hMqt]

/-- The linear automorphism `v ↦ Mᵀ v` of `ℤⁿ`. -/
noncomputable def transposeEquiv (hM : IsUnit M.det) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  have hMt : IsUnit Mᵀ.det := by rw [det_transpose]; exact hM
  LinearEquiv.ofLinear (mulVecLin Mᵀ) (mulVecLin (Mᵀ)⁻¹)
    (by rw [← mulVecLin_mul, mul_nonsing_inv _ hMt, mulVecLin_one])
    (by rw [← mulVecLin_mul, nonsing_inv_mul _ hMt, mulVecLin_one])

theorem range_mulVecLin_of_isUnit (hM : IsUnit M.det) : LinearMap.range (mulVecLin M) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro v
  refine ⟨M⁻¹ *ᵥ v, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

theorem map_range_of_congr (hM : IsUnit M.det) (h : B' = Mᵀ * B * M) :
    Submodule.map ((transposeEquiv hM : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) : (Fin n → ℤ) →ₗ[ℤ] _)
      (LinearMap.range (mulVecLin B)) = LinearMap.range (mulVecLin B') := by
  have he : ((transposeEquiv hM : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) : (Fin n → ℤ) →ₗ[ℤ] _) =
      mulVecLin Mᵀ := rfl
  rw [he, ← LinearMap.range_comp, ← mulVecLin_mul, h, mulVecLin_mul (Mᵀ * B) M,
    LinearMap.range_comp_of_range_eq_top _ (range_mulVecLin_of_isUnit hM)]

/-- A unimodular congruence induces an isomorphism of cokernels. -/
noncomputable def cokerEquivOfCongr (hM : IsUnit M.det) (h : B' = Mᵀ * B * M) :
    (Fin n → ℤ) ⧸ LinearMap.range (mulVecLin B) ≃+
      (Fin n → ℤ) ⧸ LinearMap.range (mulVecLin B') :=
  (Submodule.Quotient.equiv _ _ (transposeEquiv hM) (map_range_of_congr hM h)).toAddEquiv

end Congr

/-! ### Headline invariants -/

/-- **Determinant invariance.** Mutation equivalent skew-symmetric matrices have the same
determinant. -/
theorem mutEquiv_det {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') : B'.det = B.det := by
  obtain ⟨M, hM, hB'⟩ := mutEquiv_congruence hB h
  exact det_eq_of_congr hM hB'

/-- **Rank invariance (wiki A1).** Mutation equivalent skew-symmetric matrices have the same rank
over `ℚ`. -/
theorem mutEquiv_rank {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    (B'.map (Int.cast : ℤ → ℚ)).rank = (B.map (Int.cast : ℤ → ℚ)).rank := by
  obtain ⟨M, hM, hB'⟩ := mutEquiv_congruence hB h
  exact rank_eq_of_congr hM hB'

/-- **Cokernel (Smith normal form) invariance.** Mutation equivalent skew-symmetric matrices have
isomorphic cokernels `ℤⁿ ⧸ B ℤⁿ ≃+ ℤⁿ ⧸ B' ℤⁿ`. -/
theorem mutEquiv_coker {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    Nonempty ((Fin n → ℤ) ⧸ LinearMap.range (mulVecLin B) ≃+
      (Fin n → ℤ) ⧸ LinearMap.range (mulVecLin B')) := by
  obtain ⟨M, hM, hB'⟩ := mutEquiv_congruence hB h
  exact ⟨cokerEquivOfCongr hM hB'⟩

end QuiverMutation.Inv
