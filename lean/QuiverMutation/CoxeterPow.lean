import QuiverMutation.Coxeter
import QuiverMutation.Moves

/-!
# Powers of the Coxeter matrix

For an upper unitriangular `U`, `c_U = s_1 ⋯ s_n` (reflections of `U + Uᵀ`) is invertible with
inverse `s_n ⋯ s_1`. We package it as a unit and define `c_U^m` for `m ∈ ℤ`. Its powers lie in the
Weyl group, preserve `χ_U`, and commute with `c_U`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma isCartanLike_symm_of_unitri {U : Mat n} (hU : IsUnitri U) : IsCartanLike (U + Uᵀ) where
  symm i j := by simp [add_comm]
  diag i := by simp [hU.diag]

lemma list_prod_reverse_mul_prod {l : List (Mat n)} (h : ∀ x ∈ l, x * x = 1) :
    l.reverse.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      Matrix.mul_assoc, ← Matrix.mul_assoc x, h x (by simp), Matrix.one_mul]
    exact ih fun y hy => h y (by simp [hy])

lemma list_prod_mul_prod_reverse {l : List (Mat n)} (h : ∀ x ∈ l, x * x = 1) :
    l.prod * l.reverse.prod = 1 := by
  have := list_prod_reverse_mul_prod (l := l.reverse) (by simpa using h)
  simpa using this

/-- `s_n ⋯ s_1`. -/
def coxInv (S : Mat n) : Mat n :=
  ((List.finRange n).map fun a => reflMat S (simple a)).reverse.prod

lemma coxInv_mul_reflProd {S : Mat n} (hS : IsCartanLike S) :
    coxInv S * reflProd S simple = 1 :=
  list_prod_reverse_mul_prod (by simp [reflSimple_mul_self hS])

lemma reflProd_mul_coxInv {S : Mat n} (hS : IsCartanLike S) :
    reflProd S simple * coxInv S = 1 :=
  list_prod_mul_prod_reverse (by simp [reflSimple_mul_self hS])

lemma isW_list_prod {S : Mat n} {l : List (Fin n)} :
    IsW S ((l.map fun a => reflMat S (simple a)).prod) := by
  induction l with
  | nil => exact .one
  | cons a l ih => simpa using IsW.mul a ih

lemma isW_reflProd (S : Mat n) : IsW S (reflProd S simple) := isW_list_prod

lemma isW_coxInv (S : Mat n) : IsW S (coxInv S) := by
  unfold coxInv; rw [← List.map_reverse]; exact isW_list_prod

/-- The Coxeter matrix `c_U` as a unit. -/
def coxUnit {U : Mat n} (hU : IsUnitri U) : (Mat n)ˣ where
  val := reflProd (U + Uᵀ) simple
  inv := coxInv (U + Uᵀ)
  val_inv := reflProd_mul_coxInv (isCartanLike_symm_of_unitri hU)
  inv_val := coxInv_mul_reflProd (isCartanLike_symm_of_unitri hU)

/-- `c_U^m`, `m ∈ ℤ`. -/
def coxPow {U : Mat n} (hU : IsUnitri U) (m : ℤ) : Mat n := ((coxUnit hU) ^ m : (Mat n)ˣ).val

lemma isW_coxUnit_zpow {U : Mat n} (hU : IsUnitri U) (m : ℤ) :
    IsW (U + Uᵀ) (((coxUnit hU) ^ m : (Mat n)ˣ).val) ∧
    IsW (U + Uᵀ) (((coxUnit hU) ^ m)⁻¹ : (Mat n)ˣ).val := by
  have hc : IsW (U + Uᵀ) (coxUnit hU).val := isW_reflProd _
  have hci : IsW (U + Uᵀ) ((coxUnit hU)⁻¹ : (Mat n)ˣ).val := isW_coxInv _
  have hnat : ∀ k : ℕ, IsW (U + Uᵀ) (((coxUnit hU) ^ k : (Mat n)ˣ).val) ∧
      IsW (U + Uᵀ) ((((coxUnit hU)⁻¹) ^ k : (Mat n)ˣ).val) := by
    intro k; induction k with
    | zero => simp; exact IsW.one
    | succ k ih =>
      rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul]
      exact ⟨ih.1.comp hc, ih.2.comp hci⟩
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simp only [zpow_natCast, ← inv_pow]; exact hnat k
  · simp only [_root_.zpow_neg, zpow_natCast, inv_inv, ← inv_pow]; exact ⟨(hnat k).2, (hnat k).1⟩

lemma isW_coxPow {U : Mat n} (hU : IsUnitri U) (m : ℤ) : IsW (U + Uᵀ) (coxPow hU m) :=
  (isW_coxUnit_zpow hU m).1

/-- `c_U` preserves `χ_U`, hence so do all its powers. -/
lemma coxPow_preserves {U : Mat n} (hU : IsUnitri U) (m : ℤ) :
    (coxPow hU m)ᵀ * U * coxPow hU m = U := by
  have hc : ((coxUnit hU).val)ᵀ * U * (coxUnit hU).val = U :=
    coxeter_preserves (mul_reflProd_simple hU)
  have hci : (((coxUnit hU)⁻¹ : (Mat n)ˣ).val)ᵀ * U * ((coxUnit hU)⁻¹ : (Mat n)ˣ).val = U := by
    set c := (coxUnit hU).val
    set ci := ((coxUnit hU)⁻¹ : (Mat n)ˣ).val
    have h1 : c * ci = 1 := (coxUnit hU).val_inv
    calc ciᵀ * U * ci = ciᵀ * (cᵀ * U * c) * ci := by rw [hc]
      _ = (c * ci)ᵀ * U * (c * ci) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = U := by rw [h1]; simp
  have key : ∀ (u : (Mat n)ˣ), (u.val)ᵀ * U * u.val = U →
      ∀ k : ℕ, ((u ^ k).val)ᵀ * U * (u ^ k).val = U := by
    intro u hu k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, transpose_mul]
      calc (u.val)ᵀ * ((u ^ k).val)ᵀ * U * ((u ^ k).val * u.val)
          = (u.val)ᵀ * (((u ^ k).val)ᵀ * U * (u ^ k).val) * u.val := by
            simp only [Matrix.mul_assoc]
        _ = U := by rw [ih, hu]
  unfold coxPow
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact key _ hc k
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; exact key _ hci k

lemma coxPow_inv {U : Mat n} (hU : IsUnitri U) (m : ℤ) :
    coxPow hU (-m) * coxPow hU m = 1 ∧ coxPow hU m * coxPow hU (-m) = 1 := by
  unfold coxPow
  constructor
  · rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  · rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

lemma coxPow_commute {U : Mat n} (hU : IsUnitri U) (m : ℤ) :
    coxPow hU m * reflProd (U + Uᵀ) simple = reflProd (U + Uᵀ) simple * coxPow hU m := by
  have : reflProd (U + Uᵀ) simple = coxPow hU 1 := by simp [coxPow, coxUnit]
  rw [this]; unfold coxPow
  rw [← Units.val_mul, ← Units.val_mul, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]

end QuiverMutation
