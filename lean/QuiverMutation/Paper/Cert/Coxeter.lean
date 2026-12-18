import QuiverMutation.Paper.Cert.Defs

/-!
# Paper §2.1: Definition 2.1 and Lemma 2.2

* `def_2_1`: the unipotent companion of a skew `B` is the unique upper unitriangular `U` with
  `Uᵀ - U = B`, and `U_ij = -b_ij` for `i < j`; `companion_obtuse_iff` (obtuse ⇔ every arrow goes from an
  earlier vertex to a later one).
* `lemma_2_2`: `c_U = s_1 ⋯ s_n`, `χ_U(x, y) = -χ_U(y, c_U x)`, and `c_U` preserves `χ_U` and `(,)_U`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- **Definition 2.1** (`def:companion`). The unipotent companion `U = companion B` of a skew `B` is the
unique upper unitriangular matrix with `Uᵀ - U = B`; thus `U_ij = -b_ij` for `i < j`. -/
theorem def_2_1 {B : Mat n} (hB : IsSkew B) :
    IsUnitri (companion B) ∧ (companion B)ᵀ - companion B = B ∧
      (∀ U : Mat n, IsUnitri U → Uᵀ - U = B → U = companion B) ∧
      ∀ i j, i < j → companion B i j = -B i j := by
  refine ⟨companion_isUnitri B, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.sub_apply, transpose_apply, companion]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_lt h), if_pos h]; ring
    · simp only [if_true, sub_self]; have := hB a a; omega
    · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), hB]; ring
  · intro U hU hUB
    ext a b
    have hab := congrFun (congrFun hUB a) b
    simp only [Matrix.sub_apply, transpose_apply] at hab
    simp only [companion]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h, hU.lower b a h] at *; omega
    · simp [hU.diag]
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), hU.lower a b h]
  · intro i j h
    simp [companion, ne_of_lt h, h]

/-- After Definition 2.1: a companion is obtuse exactly when every arrow goes from an earlier vertex to a
later one. -/
theorem companion_obtuse_iff (B : Mat n) : IsObtuse (companion B) ↔ UpperLabelled B := by
  constructor
  · intro h i j hij
    have := h i j hij
    simp only [companion, if_neg (ne_of_lt hij), if_pos hij] at this
    omega
  · intro h i j hij
    simp only [companion, if_neg (ne_of_lt hij), if_pos hij]
    have := h i j hij
    omega

/-- An Euler matrix is the companion of the acyclic quiver `Eᵀ - E`, which is skew and upper labelled
(arrows `i → j` only for `i < j`). -/
theorem isEuler_iff {E : Mat n} :
    IsEuler E ↔ IsSkew (Eᵀ - E) ∧ UpperLabelled (Eᵀ - E) ∧ companion (Eᵀ - E) = E := by
  constructor
  · rintro ⟨hU, hO⟩
    have hskew : IsSkew (Eᵀ - E) := fun i j => by simp only [Matrix.sub_apply, transpose_apply]; ring
    have hcomp : companion (Eᵀ - E) = E := ((def_2_1 hskew).2.2.1 E hU rfl).symm
    refine ⟨hskew, ?_, hcomp⟩
    rw [← companion_obtuse_iff, hcomp]; exact hO
  · rintro ⟨-, hup, hcomp⟩
    rw [← hcomp]
    exact ⟨companion_isUnitri _, (companion_obtuse_iff _).2 hup⟩

lemma IsEuler.skew {E : Mat n} (hE : IsEuler E) : IsSkew (Eᵀ - E) := (isEuler_iff.1 hE).1

lemma IsEuler.upper {E : Mat n} (hE : IsEuler E) : UpperLabelled (Eᵀ - E) := (isEuler_iff.1 hE).2.1

lemma IsEuler.companion_eq {E : Mat n} (hE : IsEuler E) : companion (Eᵀ - E) = E :=
  (isEuler_iff.1 hE).2.2

/-- For an Euler matrix, `G_E = E + Eᵀ` is the symmetric generalized Cartan matrix of `Eᵀ - E`. -/
lemma IsEuler.cartan_eq {E : Mat n} (hE : IsEuler E) : cartan (Eᵀ - E) = E + Eᵀ := by
  rw [cartan_eq_companion_add hE.skew hE.upper, hE.companion_eq]

/-! ### Lemma 2.2 -/

lemma inv_mul_self_of_unitri {U : Mat n} (hU : IsUnitri U) : U⁻¹ * U = 1 :=
  nonsing_inv_mul U (by rw [det_eq_one_of_unitri hU]; exact isUnit_one)

lemma mul_inv_self_of_unitri {U : Mat n} (hU : IsUnitri U) : U * U⁻¹ = 1 :=
  mul_nonsing_inv U (by rw [det_eq_one_of_unitri hU]; exact isUnit_one)

/-- `c_U = s_1 s_2 ⋯ s_n`. -/
theorem cox_eq_reflProd {U : Mat n} (hU : IsUnitri U) : cox U = reflProd (U + Uᵀ) simple := by
  have h := mul_reflProd_simple hU
  have : reflProd (U + Uᵀ) simple = U⁻¹ * (U * reflProd (U + Uᵀ) simple) := by
    rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]
  rw [this, h, cox, Matrix.mul_neg]

lemma mul_cox {U : Mat n} (hU : IsUnitri U) : U * cox U = -Uᵀ := by
  rw [cox, Matrix.mul_neg, ← Matrix.mul_assoc, mul_inv_self_of_unitri hU, Matrix.one_mul]

/-- `χ_U(x, y) = -χ_U(y, c_U x)`. -/
theorem chi_cox {U : Mat n} (hU : IsUnitri U) (x y : Vec n) :
    chi U x y = -chi U y (cox U *ᵥ x) := by
  simp only [chi]
  rw [mulVec_mulVec, mul_cox hU, neg_mulVec, dotProduct_neg, neg_neg, mulVec_transpose]
  exact (dotProduct_mulVec x U y).trans (dotProduct_comm _ _)

theorem chi_cox_cox {U : Mat n} (hU : IsUnitri U) (x y : Vec n) :
    chi U (cox U *ᵥ x) (cox U *ᵥ y) = chi U x y := by
  rw [chi_cox hU x y, chi_cox hU y (cox U *ᵥ x), neg_neg]

theorem pair_cox_cox {U : Mat n} (hU : IsUnitri U) (x y : Vec n) :
    pair U (cox U *ᵥ x) (cox U *ᵥ y) = pair U x y := by
  rw [pair_eq_chi_add, pair_eq_chi_add, chi_cox_cox hU, chi_cox_cox hU]

/-- **Lemma 2.2** (`lem:coxeter`). For `U` upper unitriangular, `c_U = s_1 s_2 ⋯ s_n`, and
`χ_U(x, y) = -χ_U(y, c_U x)` for all `x, y`. In particular `c_U` preserves both `χ_U` and `(,)_U`. -/
theorem lemma_2_2 {U : Mat n} (hU : IsUnitri U) :
    cox U = reflProd (U + Uᵀ) simple ∧ (∀ x y, chi U x y = -chi U y (cox U *ᵥ x)) ∧
      (∀ x y, chi U (cox U *ᵥ x) (cox U *ᵥ y) = chi U x y) ∧
      (∀ x y, pair U (cox U *ᵥ x) (cox U *ᵥ y) = pair U x y) :=
  ⟨cox_eq_reflProd hU, chi_cox hU, chi_cox_cox hU, pair_cox_cox hU⟩

/-- For an Euler matrix `E`, the library Coxeter element of the acyclic quiver `Eᵀ - E` is `Φ = c_E`. -/
lemma IsEuler.coxeter_eq {E : Mat n} (hE : IsEuler E) : coxeter (Eᵀ - E) = cox E := by
  rw [cox_eq_reflProd hE.1, coxeter, hE.cartan_eq]

end QuiverMutation.Paper
