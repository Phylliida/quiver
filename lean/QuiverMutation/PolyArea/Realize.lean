import QuiverMutation.PolyArea.Mutation

/-!
# Planar realizations of skew matrices of rank at most two

Source: `prover-logs/improved-gadget-3.txt` §1 ("Represent it using nonzero planar vectors `z_i`:
`P_ij = det(z_i, z_j)`"); wiki `INVARIANTS.md` row B4.

* `exists_rat_realization`: a skew-symmetric integer matrix of (real) rank `≤ 2` is
  `b_ij = x_i y_j − y_i x_j` with **rational** vectors `x, y` (explicitly `x_i = b_pi / b_pq`,
  `y_i = b_qi` for any `b_pq ≠ 0`; the key identity is the Plücker relation
  `b_pq b_ij = b_pi b_qj − b_qi b_pj`, from the vanishing of a `3 × 3` minor).
* `exists_realization`: the same as a realization `z : ι → ℂ`, `Realizes B z`.
* `rank_le_two_of_realizes`: conversely every realizable matrix has rank `≤ 2`.
-/

namespace QuiverMutation.PolyArea

open Complex Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Plücker relation for skew integer matrices of real rank `≤ 2`. -/
theorem plucker_of_rank_le_two (B : Matrix ι ι ℤ) (hB : ∀ i j, B j i = -B i j)
    (hrank : (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2) (p q i j : ι) :
    B p q * (B p q * B i j - B p i * B q j + B q i * B p j) = 0 := by
  set A := B.map (Int.cast : ℤ → ℝ)
  let N := A.submatrix ![p, q, i] ![p, q, j]
  have hN : N.det = 0 := by
    by_contra hd
    have h1 := Matrix.rank_of_isUnit N ((Matrix.isUnit_iff_isUnit_det N).mpr (Ne.isUnit hd))
    have h2 := Matrix.rank_submatrix_le A ![p, q, i] ![p, q, j]
    rw [h1] at h2
    simp at h2
    omega
  rw [Matrix.det_fin_three] at hN
  simp only [N, A, Matrix.submatrix_apply, Matrix.map_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hN
  have s1 : (B q p : ℝ) = -(B p q : ℝ) := by exact_mod_cast hB p q
  have s2 : (B i p : ℝ) = -(B p i : ℝ) := by exact_mod_cast hB p i
  have s3 : (B i q : ℝ) = -(B q i : ℝ) := by exact_mod_cast hB q i
  have s4 : (B p p : ℝ) = 0 := by have := hB p p; exact_mod_cast (by omega : B p p = 0)
  have s5 : (B q q : ℝ) = 0 := by have := hB q q; exact_mod_cast (by omega : B q q = 0)
  rw [s1, s2, s3, s4, s5] at hN
  have : ((B p q * (B p q * B i j - B p i * B q j + B q i * B p j) : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination hN
  exact_mod_cast this

/-- **Rational realization.** A skew-symmetric integer matrix of rank `≤ 2` is
`b_ij = x_i y_j − y_i x_j` with rational vectors `x, y`. -/
theorem exists_rat_realization (B : Matrix ι ι ℤ) (hB : ∀ i j, B j i = -B i j)
    (hrank : (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2) :
    ∃ x y : ι → ℚ, ∀ i j, (B i j : ℚ) = x i * y j - y i * x j := by
  by_cases h0 : ∀ i j, B i j = 0
  · exact ⟨0, 0, fun i j => by simp [h0]⟩
  push Not at h0
  obtain ⟨p, q, hpq⟩ := h0
  refine ⟨fun i => (B p i : ℚ) / B p q, fun i => (B q i : ℚ), fun i j => ?_⟩
  have h := plucker_of_rank_le_two B hB hrank p q i j
  have h' : B p q * B i j - B p i * B q j + B q i * B p j = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hpq
    · exact h
  have hq : (B p q : ℚ) ≠ 0 := by exact_mod_cast hpq
  have h'' : ((B p q * B i j - B p i * B q j + B q i * B p j : ℤ) : ℚ) = 0 := by rw [h']; simp
  push_cast at h''
  field_simp
  linear_combination h''

/-- **Planar realization** (`b_ij = det(z_i, z_j)`, rational coordinates). -/
theorem exists_realization (B : Matrix ι ι ℤ) (hB : ∀ i j, B j i = -B i j)
    (hrank : (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2) :
    ∃ z : ι → ℂ, Realizes B z ∧ ∀ i, ∃ a b : ℚ, z i = ⟨a, b⟩ := by
  obtain ⟨x, y, hxy⟩ := exists_rat_realization B hB hrank
  refine ⟨fun i => ⟨x i, y i⟩, fun i j => ?_, fun i => ⟨x i, y i, rfl⟩⟩
  simp only [pdet]
  have := congrArg (fun t : ℚ => (t : ℝ)) (hxy i j)
  push_cast at this
  rw [this]

/-- Conversely, a realizable matrix has rank at most two. -/
theorem rank_le_two_of_realizes (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) :
    (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2 := by
  set x : ι → ℝ := fun i => (z i).re
  set y : ι → ℝ := fun i => (z i).im
  have hle : LinearMap.range (B.map (Int.cast : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((({x, y} : Finset (ι → ℝ))) : Set (ι → ℝ)) := by
    rintro w ⟨v, rfl⟩
    have e : (B.map (Int.cast : ℤ → ℝ)).mulVecLin v = (y ⬝ᵥ v) • x - (x ⬝ᵥ v) • y := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1; ext j
      rw [← hz i j]; simp only [pdet, x, y]; ring
    rw [e]
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  calc (B.map (Int.cast : ℤ → ℝ)).rank
      = Module.finrank ℝ (LinearMap.range (B.map (Int.cast : ℤ → ℝ)).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ((({x, y} : Finset (ι → ℝ))) : Set (ι → ℝ))) :=
        Submodule.finrank_mono hle
    _ ≤ ({x, y} : Finset (ι → ℝ)).card := finrank_span_finset_le_card _
    _ ≤ 2 := Finset.card_le_two

/-- **Rank two ⟺ realizable**: a skew integer matrix has rank `≤ 2` iff it is the determinant
matrix of a planar configuration. -/
theorem rank_le_two_iff_realizable (B : Matrix ι ι ℤ) (hB : ∀ i j, B j i = -B i j) :
    (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2 ↔ ∃ z : ι → ℂ, Realizes B z :=
  ⟨fun h => (exists_realization B hB h).imp fun _ h => h.1,
    fun ⟨z, hz⟩ => rank_le_two_of_realizes B z hz⟩

end QuiverMutation.PolyArea
