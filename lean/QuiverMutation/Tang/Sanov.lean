import QuiverMutation.Tang.MembershipJ

/-!
# The Sanov matrices in `Γ(4)`

The two opposite elementary shears give a faithful representation of the rank-two
free group. This choice lowers the heights of the word matrices in the norm construction.
-/

namespace Tang

open Matrix

private def sanovMat (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i = 0 then !![1, 0; 4, 1] else !![1, -4; 0, 1]

private theorem sanovDet (i : Fin 2) : (sanovMat i).det = 1 := by
  fin_cases i <;> decide

private def sanovGen (i : Fin 2) : SpecialLinearGroup (Fin 2) ℤ := toSL (sanovMat i) (sanovDet i)

private def fixed (i : Fin 2) (v : Fin 2 → ℤ) : ℤ := if i = 0 then v 0 else -v 1
private def moving (i : Fin 2) (v : Fin 2 → ℤ) : ℤ := if i = 0 then v 1 else v 0

private theorem nonzero_coords (i : Fin 2) (v : NZ) : fixed i v.1 ≠ 0 ∨ moving i v.1 ≠ 0 := by
  by_contra hh
  push Not at hh
  apply v.2
  ext j
  fin_cases i <;> fin_cases j <;> simp_all [fixed, moving]

private theorem pos_fixed (i : Fin 2) (v : NZ) : fixed i (sanovGen i • v).1 = fixed i v.1 := by
  fin_cases i <;> simp [NZ.smul_val, sanovGen, sanovMat, fixed, mulVec, dotProduct, Fin.sum_univ_two]

private theorem pos_moving (i : Fin 2) (v : NZ) :
    moving i (sanovGen i • v).1 = moving i v.1 + 4 * fixed i v.1 := by
  fin_cases i <;> simp [NZ.smul_val, sanovGen, sanovMat, fixed, moving, mulVec, dotProduct, Fin.sum_univ_two,
    add_comm]

private theorem inv_sanovGen (i : Fin 2) :
    (((sanovGen i)⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = adj2 (sanovMat i) := by
  rw [adj2_eq_adjugate, Matrix.SpecialLinearGroup.coe_inv]
  rfl

private theorem neg_fixed (i : Fin 2) (v : NZ) : fixed i ((sanovGen i)⁻¹ • v).1 = fixed i v.1 := by
  rw [NZ.smul_val, inv_sanovGen]
  fin_cases i <;> simp [sanovMat, adj2, fixed, mulVec, dotProduct, Fin.sum_univ_two]

private theorem neg_moving (i : Fin 2) (v : NZ) :
    moving i ((sanovGen i)⁻¹ • v).1 = moving i v.1 - 4 * fixed i v.1 := by
  rw [NZ.smul_val, inv_sanovGen]
  fin_cases i
  · simp [sanovMat, adj2, fixed, moving, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [sanovMat, adj2, fixed, moving, mulVec, dotProduct, Fin.sum_univ_two]

private def domainPos (i : Fin 2) : Set NZ :=
  {v | moving i v.1 ≠ 0 ∧ 0 ≤ fixed i v.1 * moving i v.1 ∧ |fixed i v.1| < |moving i v.1|}

private def domainNeg (i : Fin 2) : Set NZ :=
  {v | fixed i v.1 * moving i v.1 < 0 ∧ |fixed i v.1| < |moving i v.1|}

private theorem dominates_unique {v : NZ} {i j : Fin 2} (hi : |fixed i v.1| < |moving i v.1|)
    (hj : |fixed j v.1| < |moving j v.1|) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [fixed, moving]
  all_goals omega

private theorem sanovInjective : Function.Injective (FreeGroup.lift sanovGen) := by
  apply FreeGroup.injective_lift_of_ping_pong sanovGen domainPos domainNeg
  · intro i
    fin_cases i
    · refine ⟨⟨![0, 1], fun h => by have := congrFun h 1; simp at this⟩, ?_⟩
      simp [domainPos, fixed, moving]
    · refine ⟨⟨![1, 0], fun h => by have := congrFun h 0; simp at this⟩, ?_⟩
      simp [domainPos, fixed, moving]
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (dominates_unique hi.2.2 hj.2.2)
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (dominates_unique hi.2 hj.2)
  · intro i j
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    have he := dominates_unique hi.2.2 hj.2
    subst j
    exact (not_lt_of_ge hi.2.1) hj.1
  · intro i
    rw [Set.smul_set_subset_iff]
    intro v hv
    change _ ∧ _ ∧ _
    rw [pos_fixed, pos_moving]
    exact arith_X _ _ (nonzero_coords i v) hv
  · intro i
    rw [Set.smul_set_subset_iff]
    intro v hv
    simp only [domainNeg, Set.mem_setOf_eq, Pi.inv_apply, neg_fixed, neg_moving]
    exact arith_Y _ _ (nonzero_coords i v) hv

/-- The faithful representation given by the lower shear and the negative upper shear of size four. -/
def repSanov : RepJ (Fin 2) where
  mat := sanovMat
  det := sanovDet
  inj := sanovInjective
  gamma4 i := by
    change sanovGen i ∈ CongruenceSubgroup.Gamma 4
    rw [CongruenceSubgroup.Gamma_mem]
    fin_cases i <;> decide

theorem repSanov_mat0 : repSanov.mat 0 = !![1, 0; 4, 1] := rfl

theorem repSanov_mat1 : repSanov.mat 1 = !![1, -4; 0, 1] := rfl

/-! ### Changing the second generator by a power of the first -/

private def shiftGenerator (n : ℤ) : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i => if i = 0 then FreeGroup.of i else (FreeGroup.of 0) ^ n * FreeGroup.of i

private theorem shiftGenerator_zero (n : ℤ) : shiftGenerator n (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [shiftGenerator]

private theorem shiftGenerator_one (n : ℤ) :
    shiftGenerator n (FreeGroup.of 1) = (FreeGroup.of 0 : FreeGroup (Fin 2)) ^ n * FreeGroup.of 1 := by
  simp [shiftGenerator]

private theorem shiftGenerator_leftInverse (n : ℤ) :
    (shiftGenerator (-n)).comp (shiftGenerator n) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [shiftGenerator_zero]
  · change shiftGenerator (-n) (shiftGenerator n (FreeGroup.of 1)) = FreeGroup.of 1
    rw [shiftGenerator_one n, map_mul, map_zpow, shiftGenerator_zero, shiftGenerator_one, _root_.zpow_neg]
    exact mul_inv_cancel_left _ _

private def shiftedHom (n : ℤ) : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
  repSanov.phi.comp (shiftGenerator n)

private theorem shiftedHom_injective (n : ℤ) : Function.Injective (shiftedHom n) := by
  intro u v huv
  have h := congrArg (shiftGenerator (-n)) (repSanov.inj huv)
  simpa only [← MonoidHom.comp_apply, shiftGenerator_leftInverse, MonoidHom.id_apply] using h

/-- The basis of the free subgroup with second generator `T^n G`. -/
def repSanovShift (n : ℤ) : RepJ (Fin 2) where
  mat i := shiftedHom n (FreeGroup.of i)
  det i := (shiftedHom n (FreeGroup.of i)).2
  inj := by
    have h : FreeGroup.lift (fun i : Fin 2 => toSL ((shiftedHom n (FreeGroup.of i) :
        SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) (shiftedHom n (FreeGroup.of i)).2) =
        shiftedHom n := FreeGroup.ext_hom _ _ (fun i => by rw [FreeGroup.lift_apply_of]; rfl)
    rw [h]
    exact shiftedHom_injective n
  gamma4 i := repSanov.phi_mem_gamma4 _

theorem repSanovShift_mat0 (n : ℤ) : (repSanovShift n).mat 0 = !![1, 0; 4, 1] := by
  simp only [repSanovShift, shiftedHom, MonoidHom.comp_apply, shiftGenerator_zero, RepJ.phi,
    FreeGroup.lift_apply_of]
  rfl

theorem repSanovShift_negTwo_mat1 : (repSanovShift (-2)).mat 1 = !![1, -4; -8, 33] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Tang
