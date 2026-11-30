import QuiverMutation.UserImpl.RulesProgram

/-!
# Genericity at Sage's parameter `s = 2^{1/(2(n+1))}` (CAP-LEAN-BLUEPRINT M0)

* **M0.1** `eigvec_mem_adjoin`: an echelonized eigenvector of an integer matrix for a simple real eigenvalue `ρ` has
  entries in `ℚ⟮ρ⟯` (the determinant of `ρ − Nᵀ` vanishes over `ℚ⟮ρ⟯`, so there is a kernel vector over
  `ℚ⟮ρ⟯`; the real eigenline is spanned by it, and the echelon normalization divides by an entry).
* **M0.2** `finrank_adjoin_two_rpow`: `[ℚ⟮2^{1/(n+1)}⟯ : ℚ] = n + 1` (`X^{n+1} − 2` is Eisenstein at `2`);
  `finrank_adjoin_root_le`: `[ℚ⟮ρ⟯ : ℚ] ≤ n` for a root of the characteristic polynomial of an integer
  `n × n` matrix; hence `sageS_sq_not_mem`: `(sageS n)² = 2^{1/(n+1)} ∉ ℚ⟮ρ⟯`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial

variable {n : ℕ}

/-! ### M0.2: degrees -/

/-- `X^{m+1} − 2` is irreducible over `ℚ` (Eisenstein at `2`, Gauss's lemma). -/
theorem irreducible_X_pow_sub_two (m : ℕ) : Irreducible (X ^ (m + 1) - C (2 : ℚ)) := by
  set p : ℤ[X] := X ^ (m + 1) - C 2 with hp
  have hmon : p.Monic := monic_X_pow_sub_C 2 (Nat.succ_ne_zero m)
  have hdeg : p.natDegree = m + 1 := natDegree_X_pow_sub_C
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hcoeff : ∀ k, p.coeff k = (if k = m + 1 then 1 else 0) - (if k = 0 then 2 else 0) := by
    intro k; rw [hp, coeff_sub, coeff_X_pow, coeff_C]
  have hirr : Irreducible p := by
    refine irreducible_of_eisenstein_criterion hP ?_ (fun k hk => ?_) ?_ ?_ hmon.isPrimitive
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · rw [degree_eq_natDegree hmon.ne_zero, hdeg] at hk
      have hk' : k < m + 1 := by exact_mod_cast hk
      rw [hcoeff, if_neg (by omega), Ideal.mem_span_singleton]
      split_ifs <;> norm_num
    · rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast Nat.succ_pos m
    · rw [hcoeff, if_neg (by omega), if_pos rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
  have := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).1 hirr
  simpa [hp] using this

lemma two_rpow_pow (m : ℕ) : ((2 : ℝ) ^ ((1 : ℝ) / (m + 1))) ^ (m + 1) = 2 := by
  have h := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := m + 1) (by norm_num) (Nat.succ_ne_zero m)
  rw [one_div]; push_cast at h ⊢; exact h

/-- **`[ℚ⟮2^{1/(m+1)}⟯ : ℚ] = m + 1`.** -/
theorem finrank_adjoin_two_rpow (m : ℕ) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({(2 : ℝ) ^ ((1 : ℝ) / (m + 1))} : Set ℝ)) = m + 1 := by
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (m + 1))
  have hroot : aeval t (X ^ (m + 1) - C (2 : ℚ)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [two_rpow_pow]; simp
  have hmon : (X ^ (m + 1) - C (2 : ℚ)).Monic := monic_X_pow_sub_C 2 (Nat.succ_ne_zero m)
  have hint : IsIntegral ℚ t := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  have hmin : X ^ (m + 1) - C (2 : ℚ) = minpoly ℚ t :=
    minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two m) hroot hmon
  rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]

/-- **`[ℚ⟮ρ⟯ : ℚ] ≤ n`** for a root of the characteristic polynomial of an integer `n × n` matrix. -/
theorem finrank_adjoin_root_le (N : Mat n) {ρ : ℝ} (hρ : aeval ρ N.charpoly = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ρ} : Set ℝ)) ≤ n := by
  have hq : aeval ρ (N.charpoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact hρ
  set q : ℚ[X] := N.charpoly.map (Int.castRingHom ℚ)
  have hqmon : q.Monic := N.charpoly_monic.map _
  have hqdeg : q.natDegree = n := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hint : IsIntegral ℚ ρ := ⟨q, hqmon, by rw [← aeval_def]; exact hq⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly ℚ ρ).natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd ℚ ρ hq) hqmon.ne_zero
    _ = n := hqdeg

lemma sageS_sq (n : ℕ) : sageS n ^ 2 = (2 : ℝ) ^ ((1 : ℝ) / (n + 1)) := by
  unfold sageS
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; field_simp

/-- **Sage's `s²` is not in `ℚ⟮ρ⟯`.** -/
theorem sageS_sq_not_mem (N : Mat n) {ρ : ℝ} (hρ : aeval ρ N.charpoly = 0) :
    sageS n ^ 2 ∉ IntermediateField.adjoin ℚ ({ρ} : Set ℝ) := by
  intro h
  rw [sageS_sq] at h
  have hle := IntermediateField.adjoin_simple_le_iff.2 h
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ρ} : Set ℝ)) := by
    have hq : aeval ρ (N.charpoly.map (Int.castRingHom ℚ)) = 0 := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact hρ
    exact IntermediateField.adjoin.finiteDimensional ⟨_, N.charpoly_monic.map _, by rw [← aeval_def]; exact hq⟩
  have h1 := IntermediateField.finrank_le_of_le_right hle
  rw [finrank_adjoin_two_rpow] at h1
  have h2 := finrank_adjoin_root_le N hρ
  omega

/-! ### M0.1: echelonized eigenvectors have entries in `ℚ⟮ρ⟯` -/

/-- **M0.1.** An echelonized eigenvector of `(toReal N)ᵀ` for a simple real eigenvalue `ρ` has entries in `ℚ⟮ρ⟯`. -/
theorem eigvec_mem_adjoin (N : Mat n) {ρ : ℝ} (hs : ((toReal N)ᵀ).charpoly.rootMultiplicity ρ = 1)
    {v : Fin n → ℝ} (hv : (toReal N)ᵀ *ᵥ v = ρ • v) (hech : IsEchelon v) (k : Fin n) :
    v k ∈ IntermediateField.adjoin ℚ ({ρ} : Set ℝ) := by
  classical
  set K := IntermediateField.adjoin ℚ ({ρ} : Set ℝ)
  set ρK : K := ⟨ρ, IntermediateField.mem_adjoin_simple_self ℚ ρ⟩
  set ι : K →+* ℝ := algebraMap K ℝ
  set A : Matrix (Fin n) (Fin n) K := scalar (Fin n) ρK - (N.map (Int.castRingHom K))ᵀ
  have hAmap : A.map ι = scalar (Fin n) ρ - (toReal N)ᵀ := by
    ext i j
    simp only [A, map_apply, sub_apply, scalar_apply, diagonal_apply, transpose_apply, toReal,
      Int.coe_castRingHom]
    split_ifs <;> simp [ι, ρK]
  have hroot : ((toReal N)ᵀ).charpoly.IsRoot ρ := by
    by_contra h; rw [rootMultiplicity_eq_zero h] at hs; exact zero_ne_one hs
  have hdetR : (scalar (Fin n) ρ - (toReal N)ᵀ).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hroot
  have hdetK : A.det = 0 := by
    have : ι A.det = 0 := by rw [RingHom.map_det, RingHom.mapMatrix_apply, hAmap, hdetR]
    exact (map_eq_zero_iff ι ι.injective).1 this
  obtain ⟨w, hw0, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetK
  set wR : Fin n → ℝ := fun i => ι (w i)
  have hwR : (toReal N)ᵀ *ᵥ wR = ρ • wR := by
    have h1 : (A.map ι) *ᵥ wR = 0 := by
      ext i
      have := congrArg ι (congrFun hAw i)
      rw [RingHom.map_mulVec] at this
      simpa using this
    rw [hAmap, sub_mulVec] at h1
    have h2 : scalar (Fin n) ρ *ᵥ wR = ρ • wR := by
      ext i; simp [scalar_apply, mulVec_diagonal]
    rw [h2, sub_eq_zero] at h1
    exact h1.symm
  have hwR0 : wR ≠ 0 := by
    intro h; apply hw0; funext i
    have := congrFun h i
    exact (map_eq_zero_iff ι ι.injective).1 this
  obtain ⟨t, ht⟩ := eq_smul_of_eigvec hs hwR hwR0 hv
  obtain ⟨k0, hk1, -⟩ := hech
  have hvk0 : t * ι (w k0) = 1 := by rw [← hk1, ht]; rfl
  have hwk0 : w k0 ≠ 0 := by
    intro h; rw [h, map_zero, mul_zero] at hvk0; exact zero_ne_one hvk0
  have htv : t = ι (w k0)⁻¹ := by
    rw [map_inv₀]; field_simp [show ι (w k0) ≠ 0 from fun h => hwk0 ((map_eq_zero_iff ι ι.injective).1 h)]
    linarith
  have : v k = ι ((w k0)⁻¹ * w k) := by rw [ht, map_mul, ← htv]; rfl
  rw [this]
  exact ((w k0)⁻¹ * w k).2

end QuiverMutation.UserImpl
