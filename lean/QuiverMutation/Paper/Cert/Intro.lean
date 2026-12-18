import QuiverMutation.Paper.Cert.Coxeter
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Paper §1.2: the certificate in the example `Q_m`

For an integer `m` (the paper takes `m ≥ 1`; the identities hold for every integer `m`):
* `Qm m`: the exchange matrix of the oriented triangle `1 --(2m+2)--> 2 --2--> 3 --(2m)--> 1`;
* `Um m = companion (Qm m)` (eq. (1.2), left), `Wm m` (eq. (1.3)), `E3` (the Euler matrix of
  `1 --2--> 2 --2--> 3`);
* `sec_1_2_eq_1_2`: `W_mᵀ U_m W_m = E`; `sec_1_2_eq_1_3`: `det W_m = 1`;
* `sec_1_2_heights`: the heights (1.4) `w = (1, -(4m+5), 4m+1)` are the entries of `(1,1,1) W_m⁻¹`, and
  `w W_m = (1, 1, 1)`;
* `sec_1_2_charpoly`: the characteristic polynomial of `c_{U_m}` is `(t + 1)(t² - 6t + 1)`.
The three-step table of §1.2 is the run of Algorithm 5.2 in Example 5.3 (`Paper/Descent/Example.lean`).
-/

namespace QuiverMutation.Paper

open Matrix

/-- The exchange matrix of `Q_m`: `b₁₂ = 2m+2`, `b₂₃ = 2`, `b₃₁ = 2m`. -/
def Qm (m : ℤ) : Mat 3 := !![0, 2 * m + 2, -2 * m; -(2 * m + 2), 0, 2; 2 * m, -2, 0]

/-- `U_m` of (1.2). -/
def Um (m : ℤ) : Mat 3 := !![1, -2 * m - 2, 2 * m; 0, 1, -2; 0, 0, 1]

/-- `W_m` of (1.3). -/
def Wm (m : ℤ) : Mat 3 := !![0, -2, 1; m, -m - 1, 0; m + 1, -m - 2, 0]

/-- `E` of (1.2): the Euler matrix of `1 --2--> 2 --2--> 3`. -/
def E3 : Mat 3 := !![1, -2, 0; 0, 1, -2; 0, 0, 1]

/-- The acyclic quiver `1 --2--> 2 --2--> 3`. -/
def A3 : Mat 3 := !![0, 2, 0; -2, 0, 2; 0, -2, 0]

/-- The heights (1.4). -/
def wm (m : ℤ) : Vec 3 := ![1, -(4 * m + 5), 4 * m + 1]

lemma Qm_skew (m : ℤ) : IsSkew (Qm m) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Qm] <;> ring

/-- §1.2: `U_m` is the unipotent companion of `Q_m` in the order `1, 2, 3`, and `B = U_mᵀ - U_m`. -/
theorem sec_1_2_companion (m : ℤ) : companion (Qm m) = Um m ∧ (Um m)ᵀ - Um m = Qm m := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [companion, Qm, Um] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Qm, Um] <;> ring

/-- §1.2: `E` is the companion of the acyclic quiver `1 --2--> 2 --2--> 3`, the same for every `m`. -/
theorem sec_1_2_E : companion A3 = E3 ∧ E3ᵀ - E3 = A3 ∧ IsEuler E3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [companion, A3, E3]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A3, E3]
  · refine ⟨⟨fun a => ?_, fun a b h => ?_⟩, fun a b h => ?_⟩
    · fin_cases a <;> simp [E3]
    · fin_cases a <;> fin_cases b <;> simp_all [E3, Fin.lt_def]
    · fin_cases a <;> fin_cases b <;> simp_all [E3, Fin.lt_def]

lemma Um_isUnitri (m : ℤ) : IsUnitri (Um m) := by
  rw [← (sec_1_2_companion m).1]; exact companion_isUnitri _

/-- Equation (1.2): `W_mᵀ U_m W_m = E`. -/
theorem sec_1_2_eq_1_2 (m : ℤ) : (Wm m)ᵀ * Um m * Wm m = E3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Wm, Um, E3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Equation (1.3): `det W_m = 1`. -/
theorem sec_1_2_eq_1_3 (m : ℤ) : (Wm m).det = 1 := by
  rw [det_fin_three]; simp [Wm]; ring

/-- `W_m⁻¹` (the matrix `L` of Example 2.8). -/
def Lm (m : ℤ) : Mat 3 := !![0, -m - 2, m + 1; 0, -m - 1, m; 1, -2 * m - 2, 2 * m]

lemma Wm_mul_Lm (m : ℤ) : Wm m * Lm m = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Wm, Lm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

lemma Lm_mul_Wm (m : ℤ) : Lm m * Wm m = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Wm, Lm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

lemma Lm_eq_inv (m : ℤ) : Lm m = (Wm m)⁻¹ :=
  (Matrix.inv_eq_right_inv (Wm_mul_Lm m)).symm

/-- The heights (1.4) are the entries of the row `(1, 1, 1) W_m⁻¹`, which makes all three columns of `W_m`
of height `1`. -/
theorem sec_1_2_heights (m : ℤ) :
    wm m = (fun _ => (1 : ℤ)) ᵥ* (Wm m)⁻¹ ∧ wm m ᵥ* Wm m = fun _ => 1 := by
  rw [← Lm_eq_inv]
  constructor
  · ext j; fin_cases j <;> simp [wm, Lm, vecMul, dotProduct, Fin.sum_univ_three] <;> ring
  · ext j; fin_cases j <;> simp [wm, Wm, vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- The Coxeter transformation of `U_m`. -/
def coxUm (m : ℤ) : Mat 3 := !![3, 2 * m + 6, -2 * m - 4; 2 - 2 * m, 3, -2; -2 * m, 2, -1]

lemma cox_Um (m : ℤ) : cox (Um m) = coxUm m := by
  have hU := Um_isUnitri m
  have h : Um m * coxUm m = -(Um m)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Um, coxUm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  calc cox (Um m) = (Um m)⁻¹ * (Um m * cox (Um m)) := by
        rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]
    _ = (Um m)⁻¹ * (Um m * coxUm m) := by rw [mul_cox hU, h]
    _ = coxUm m := by rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]

open Polynomial in
/-- §1.2: for `Q_m` the characteristic polynomial of `c_{U_m}` is `(t + 1)(t² - 6t + 1)`
(its largest root is `ρ = 3 + 2√2`). -/
theorem sec_1_2_charpoly (m : ℤ) : (cox (Um m)).charpoly = (X + 1) * (X ^ 2 - 6 * X + 1) := by
  rw [cox_Um, Matrix.charpoly, Matrix.det_fin_three]
  simp [charmatrix, coxUm, Matrix.of_apply]
  ring

end QuiverMutation.Paper
