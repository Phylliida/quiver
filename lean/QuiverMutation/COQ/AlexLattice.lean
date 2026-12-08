import QuiverMutation.COQ.Congruence

/-!
# Alexander lattices ([FN, §8])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* `paramComp U = t U - Uᵀ` (the parametrized companion) and `alexLattice U k`, the `ℤ`-span of all
  `k × k` minors of `paramComp U` ([FN, Def 8.1]).
* `minorSpan_mul_le`: the `ℤ`-span of the `k × k` minors of `G A H` (`G`, `H` integer matrices) is
  contained in that of `A` (expansion of the determinant by multilinearity in the rows, the
  Binet–Cauchy argument of [FN, Prop 8.6]).
* **`fn_prop_8_6`** ([FN, Prop 8.6]): conjugate cosquares give equal Alexander lattices.
* **`fn_cor_8_7`**, **`fn_cor_8_8`** ([FN, Cor 8.7, 8.8]): the Alexander lattices do not depend on
  the linear order compatible with the cyclic ordering, and are invariant under wiggles and proper
  mutations. (We derive them from the congruence `t U' - U'ᵀ = G (t U - Uᵀ) Gᵀ` of [FN, Thm 7.1].)
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation Polynomial

variable {n : ℕ}

/-- **[FN, Def 8.1]** The parametrized companion `P(t) = t U - Uᵀ`. -/
noncomputable def paramComp (U : Mat n) : Matrix (Fin n) (Fin n) ℤ[X] :=
  (X : ℤ[X]) • U.map (C : ℤ →+* ℤ[X]) - Uᵀ.map (C : ℤ →+* ℤ[X])

/-- The `ℤ`-span of the `k × k` minors (determinants of `k × k` submatrices, rows and columns
listed increasingly) of a matrix over `ℤ[t]`. -/
noncomputable def minorSpan (A : Matrix (Fin n) (Fin n) ℤ[X]) (k : ℕ) : Submodule ℤ ℤ[X] :=
  Submodule.span ℤ {p | ∃ f g : Fin k ↪o Fin n, p = (A.submatrix f g).det}

/-- **[FN, Def 8.1]** The Alexander lattice `𝐝_k(Q, t)`: the `ℤ`-span of all `k × k` minors of
`t U - Uᵀ`. -/
noncomputable def alexLattice (U : Mat n) (k : ℕ) : Submodule ℤ ℤ[X] := minorSpan (paramComp U) k

/-- An injective map `Fin k → Fin n` is an increasing map composed with a permutation. -/
lemma exists_orderEmb_perm {k : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f) :
    ∃ (e : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)), ∀ i, f i = e (σ i) := by
  classical
  set s := Finset.univ.image f
  have hs : s.card = k := by rw [Finset.card_image_of_injective _ hf]; simp
  set iso := s.orderIsoOfFin hs
  have hmem : ∀ i, f i ∈ s := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  let σ' : Fin k → Fin k := fun i => iso.symm ⟨f i, hmem i⟩
  have hσ' : ∀ i, s.orderEmbOfFin hs (σ' i) = f i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [σ', iso]
  have hinj : Function.Injective σ' := by
    intro a b h
    apply hf
    rw [← hσ' a, ← hσ' b, h]
  refine ⟨s.orderEmbOfFin hs, Equiv.ofBijective σ' (Finite.injective_iff_bijective.1 hinj),
    fun i => (hσ' i).symm⟩

lemma det_mem_minorSpan (A : Matrix (Fin n) (Fin n) ℤ[X]) {k : ℕ} (f g : Fin k → Fin n) :
    (A.submatrix f g).det ∈ minorSpan A k := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · obtain ⟨e1, σ, h1⟩ := exists_orderEmb_perm hf
      obtain ⟨e2, τ, h2⟩ := exists_orderEmb_perm hg
      have hsub : A.submatrix f g = ((A.submatrix e1 e2).submatrix σ id).submatrix id τ := by
        ext i j; simp [h1, h2]
      have hgen : (A.submatrix e1 e2).det ∈ minorSpan A k :=
        Submodule.subset_span ⟨e1, e2, rfl⟩
      rw [hsub, Matrix.det_permute', Matrix.det_permute]
      have e : ∀ (u : ℤˣ) (p : ℤ[X]), ((u : ℤ) : ℤ[X]) * p = (u : ℤ) • p := fun u p =>
        (zsmul_eq_mul p (u : ℤ)).symm
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
      rw [e]
      exact Submodule.smul_mem _ _ hgen
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
        by_contra h; push Not at h; exact hg fun a b hab => h a b hab
      rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hij])]
      exact Submodule.zero_mem _
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      by_contra h; push Not at h; exact hf fun a b hab => h a b hab
    rw [Matrix.det_zero_of_row_eq hne (by ext c; simp [hij])]
    exact Submodule.zero_mem _

/-- Expansion of `det(M N)` (`M` is `k × n`, `N` is `n × k`) by multilinearity in the rows. -/
lemma det_mul_expand {R : Type*} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin n) R)
    (N : Matrix (Fin n) (Fin k) R) :
    (M * N).det = ∑ r : Fin k → Fin n, (∏ i, M i (r i)) * (N.submatrix r id).det := by
  have hrows : (M * N) = fun i => ∑ j, M i j • N j := by
    ext i c; simp [Matrix.mul_apply, Finset.sum_apply]
  unfold Matrix.det
  rw [hrows]
  rw [show (Matrix.detRowAlternating (fun i => ∑ j, M i j • N j)) =
      (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
        (fun i => ∑ j, M i j • N j) from rfl, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

lemma minorSpan_transpose (A : Matrix (Fin n) (Fin n) ℤ[X]) (k : ℕ) :
    minorSpan Aᵀ k = minorSpan A k := by
  have key : ∀ (A : Matrix (Fin n) (Fin n) ℤ[X]), minorSpan Aᵀ k ≤ minorSpan A k := by
    intro A
    refine Submodule.span_le.2 ?_
    rintro p ⟨f, g, rfl⟩
    rw [show Aᵀ.submatrix f g = (A.submatrix g f)ᵀ from rfl, Matrix.det_transpose]
    exact Submodule.subset_span ⟨g, f, rfl⟩
  exact le_antisymm (key A) (by simpa using key Aᵀ)

lemma minorSpan_left_le (G : Mat n) (A : Matrix (Fin n) (Fin n) ℤ[X]) (k : ℕ) :
    minorSpan (G.map (C : ℤ →+* ℤ[X]) * A) k ≤ minorSpan A k := by
  refine Submodule.span_le.2 ?_
  rintro p ⟨f, g, rfl⟩
  show _ ∈ minorSpan A k
  rw [Matrix.submatrix_mul _ _ f id g Function.bijective_id, det_mul_expand]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hc : (∏ i, (G.map (C : ℤ →+* ℤ[X])).submatrix f id i (r i)) =
      C (∏ i, G (f i) (r i)) := by
    simp [map_prod]
  rw [hc, ← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [Matrix.submatrix_submatrix]
  exact det_mem_minorSpan A _ _

/-- **Binet–Cauchy** ([FN, proof of Prop 8.6]): the minors of `G A H` are integer combinations of
the minors of `A`. -/
lemma minorSpan_mul_le (G H : Mat n) (A : Matrix (Fin n) (Fin n) ℤ[X]) (k : ℕ) :
    minorSpan (G.map (C : ℤ →+* ℤ[X]) * A * H.map (C : ℤ →+* ℤ[X])) k ≤ minorSpan A k := by
  have e : (G.map (C : ℤ →+* ℤ[X]) * A * H.map (C : ℤ →+* ℤ[X]))ᵀ =
      (Hᵀ).map (C : ℤ →+* ℤ[X]) * (G.map (C : ℤ →+* ℤ[X]) * A)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.transpose_map]
  calc minorSpan (G.map C * A * H.map C) k = minorSpan (G.map C * A * H.map C)ᵀ k :=
        (minorSpan_transpose _ k).symm
    _ = minorSpan ((Hᵀ).map C * (G.map C * A)ᵀ) k := by rw [e]
    _ ≤ minorSpan (G.map C * A)ᵀ k := minorSpan_left_le _ _ k
    _ = minorSpan (G.map C * A) k := minorSpan_transpose _ k
    _ ≤ minorSpan A k := minorSpan_left_le _ _ k

lemma paramComp_congr (G : Mat n) (U : Mat n) :
    paramComp (G * U * Gᵀ) = G.map (C : ℤ →+* ℤ[X]) * paramComp U * (Gᵀ).map (C : ℤ →+* ℤ[X]) := by
  unfold paramComp
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  simp only [Matrix.map_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma alexLattice_congr {U U' : Mat n} (h : IntCongr U U') (k : ℕ) :
    alexLattice U' k = alexLattice U k := by
  have key : ∀ {V V' : Mat n}, IntCongr V V' → alexLattice V' k ≤ alexLattice V k := by
    intro V V' hV
    obtain ⟨G, rfl⟩ := hV
    unfold alexLattice
    rw [paramComp_congr]
    exact minorSpan_mul_le _ _ _ k
  exact le_antisymm (key h) (key h.symm)

lemma IntConj.symm {X Y : Mat n} (h : IntConj X Y) : IntConj Y X := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨H⁻¹, ?_⟩
  simp only [inv_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

lemma alexLattice_le_of_conj {U U' : Mat n} (hU : IsUnitri U) (hU' : IsUnitri U')
    (h : IntConj (cosquare U) (cosquare U')) (k : ℕ) : alexLattice U' k ≤ alexLattice U k := by
  obtain ⟨H, hH⟩ := h
  have hu : IsUnit U.det := by rw [ST.det_of_isUnitri hU]; exact isUnit_one
  have hu' : IsUnit U'.det := by rw [ST.det_of_isUnitri hU']; exact isUnit_one
  set A : Mat n := U'ᵀ * ↑H * (U⁻¹)ᵀ
  set K : Mat n := ↑H⁻¹
  have h1 : A * U * K = U' := by
    have e : U'ᵀ * cosquare U' = U' := by
      unfold cosquare
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu',
        Matrix.transpose_one, Matrix.one_mul]
    rw [← e, hH]
    simp only [A, K, cosquare, Matrix.mul_assoc]
  have h2 : A * Uᵀ * K = U'ᵀ := by
    simp only [A, K, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U⁻¹)ᵀ, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.transpose_one, Matrix.one_mul, Units.mul_inv, Matrix.mul_one]
  have hP : paramComp U' = A.map (C : ℤ →+* ℤ[X]) * paramComp U * K.map (C : ℤ →+* ℤ[X]) := by
    unfold paramComp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, h1, h2]
  unfold alexLattice
  rw [hP]
  exact minorSpan_mul_le _ _ _ k

/-- **[FN, Prop 8.6]** If the cosquares of the unipotent companions of two linearly ordered quivers
are conjugate in `GL(n, ℤ)`, then their Alexander lattices coincide: `𝐝_k(Q, t) = 𝐝_k(Q', t)` for
all `k`. -/
theorem fn_prop_8_6 {U U' : Mat n} (hU : IsUnitri U) (hU' : IsUnitri U')
    (h : IntConj (cosquare U) (cosquare U')) (k : ℕ) : alexLattice U' k = alexLattice U k :=
  le_antisymm (alexLattice_le_of_conj hU hU' h k) (alexLattice_le_of_conj hU' hU h.symm k)

/-- **[FN, Cor 8.7]** The Alexander lattices of a COQ do not depend on the choice of a compatible
linear order. -/
theorem fn_cor_8_7 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (k : ℕ) :
    alexLattice (companionAt B (rot o)) k = alexLattice (companionAt B o) k :=
  alexLattice_congr (fn_prop_4_4 hB o) k

/-- **[FN, Cor 8.8]** Alexander lattices of COQs are invariant under wiggles and proper mutations:
they are constant on the proper mutation class. -/
theorem fn_cor_8_8 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) (k : ℕ) :
    alexLattice (companionAt q.1 q.2) k = alexLattice (companionAt B o) k :=
  alexLattice_congr (fn_thm_7_1 hB h) k

/-! Old names (numbers counted with hidden environments of the source). The old name `fn_cor_8_8`
(formerly [FN, Cor 8.7]) now denotes [FN, Cor 8.8]; use `fn_cor_8_7` for Cor 8.7. -/

@[deprecated fn_prop_8_6 (since := "2026-12-08")] alias fn_prop_8_7 := fn_prop_8_6
@[deprecated fn_cor_8_8 (since := "2026-12-08")] alias fn_cor_8_9 := fn_cor_8_8

end QuiverMutation.COQ
