import QuiverMutation.TheoremA
import QuiverMutation.ReflClass

/-!
# Paper §2: definitions (companions, forms, Coxeter transformation, frames)

"Recognizing mutation-acyclic quivers in polynomial time" (draft 4), §2.1–§2.2.

* Definition 2.1 (`def:companion`): the unipotent companion is the library `companion`
  (`U_ij = -b_ij` for `i < j`); `IsObtuse`, `IsEuler`.
* the forms `χ_U(v, w) = vᵀ U w` (`chi`), `(v, w)_U = vᵀ (U + Uᵀ) w` (`pair`), the Coxeter
  transformation `c_U = -U⁻¹Uᵀ` (`cox`) and the reflection `s_v(w) = w - (v, w)_U v` (`sv`);
* Definition 2.5 (`def:frame`): `IsFrame U E L` and the sign condition `SignCond U L`;
* ordered families `F : Fin n → Vec n` (slot `a` holds `F a`), their χ-matrix `gram U F`, and the
  exchanges and sign changes of Proposition 2.3 (`Exch`, `Moves`).
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-! ### Definition 2.1 and the forms -/

/-- Definition 2.1: a companion (upper unitriangular matrix) is *obtuse* if all its entries above the
diagonal are `≤ 0`. -/
def IsObtuse (U : Mat n) : Prop := ∀ i j, i < j → U i j ≤ 0

/-- An *Euler matrix* `E = I - N`: an obtuse upper unitriangular matrix. -/
def IsEuler (E : Mat n) : Prop := IsUnitri E ∧ IsObtuse E

/-- `χ_U(v, w) = vᵀ U w`. -/
def chi (U : Mat n) (v w : Vec n) : ℤ := v ⬝ᵥ (U *ᵥ w)

/-- `(v, w)_U = vᵀ G_U w` with `G_U = U + Uᵀ`. -/
def pair (U : Mat n) (v w : Vec n) : ℤ := v ⬝ᵥ ((U + Uᵀ) *ᵥ w)

/-- The Coxeter transformation `c_U = -U⁻¹Uᵀ`. -/
noncomputable def cox (U : Mat n) : Mat n := -(U⁻¹ * Uᵀ)

/-- The reflection `s_v(w) = w - (v, w)_U v`. -/
def sv (U : Mat n) (v w : Vec n) : Vec n := w - pair U v w • v

/-- The `i`-th column of a matrix. -/
def col (L : Mat n) (i : Fin n) : Vec n := fun r => L r i

/-- The matrix of `χ_U` in an ordered family: `(χ_U(F a, F b))_{a,b}`. -/
def gram (U : Mat n) (F : Fin n → Vec n) : Mat n := Matrix.of fun a b => chi U (F a) (F b)

/-! ### Definition 2.5 -/

/-- Definition 2.5 (`def:frame`): `(E, L)` is a *frame* for `U`: `E` is an Euler matrix, `U = Lᵀ E L`,
and the columns of `L` are real roots of `E` (for the form `(,)_E`, i.e. `G_E = E + Eᵀ`). -/
def IsFrame (U E L : Mat n) : Prop :=
  IsEuler E ∧ U = Lᵀ * E * L ∧ ∀ i, IsRealRoot (E + Eᵀ) (col L i)

/-- The sign condition (2.5) of Definition 2.5, with `ε_i = +` for a nonnegative column and `ε_i = -`
for a nonpositive one (a real root is one or the other, not both): for `i < j`,
`ε_i = ε_j ⇒ U_ij ≤ 0` and `(ε_i, ε_j) = (-, +) ⇒ U_ij = 0`. -/
def SignCond (U L : Mat n) : Prop :=
  ∀ i j, i < j →
    (SameSign (col L i) (col L j) → U i j ≤ 0) ∧ (Nonpos (col L i) ∧ Nonneg (col L j) → U i j = 0)

/-! ### Ordered families, exchanges and sign changes (Proposition 2.3) -/

/-- An exchange (2.3) at the consecutive slots `a, b = a + 1` of an ordered family:
`(v, w) ↦ (s_v(w), v)` or `(v, w) ↦ (w, s_w(v))`. -/
inductive Exch (U : Mat n) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | left (F : Fin n → Vec n) (a b : Fin n) (hab : b.val = a.val + 1) :
      Exch U F (Function.update (Function.update F a (sv U (F a) (F b))) b (F a))
  | right (F : Fin n → Vec n) (a b : Fin n) (hab : b.val = a.val + 1) :
      Exch U F (Function.update (Function.update F a (F b)) b (sv U (F b) (F a)))

/-- `Moves U k F F'`: `F'` is obtained from `F` by `k` exchanges and some sign changes. -/
inductive Moves (U : Mat n) : ℕ → (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | refl (F : Fin n → Vec n) : Moves U 0 F F
  | exch {k : ℕ} {F G H : Fin n → Vec n} : Exch U F G → Moves U k G H → Moves U (k + 1) F H
  | neg {k : ℕ} {F H : Fin n → Vec n} (a : Fin n) :
      Moves U k (Function.update F a (-F a)) H → Moves U k F H

/-! ### Basic API -/

lemma chi_eq_bil (U : Mat n) (v w : Vec n) : chi U v w = bil U v w := rfl

lemma pair_eq_bil (U : Mat n) (v w : Vec n) : pair U v w = bil (U + Uᵀ) v w := rfl

lemma pair_eq_chi_add (U : Mat n) (v w : Vec n) : pair U v w = chi U v w + chi U w v := by
  simp only [pair, chi, add_mulVec, dotProduct_add]
  congr 1
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

lemma pair_comm (U : Mat n) (v w : Vec n) : pair U v w = pair U w v := by
  rw [pair_eq_chi_add, pair_eq_chi_add, add_comm]

lemma pair_self (U : Mat n) (v : Vec n) : pair U v v = 2 * chi U v v := by
  rw [pair_eq_chi_add]; ring

lemma sv_eq_reflMat (U : Mat n) (v w : Vec n) : sv U v w = reflMat (U + Uᵀ) v *ᵥ w := by
  rw [reflMat_mulVec]; rfl

lemma chi_add_left (U : Mat n) (u v w : Vec n) : chi U (u + v) w = chi U u w + chi U v w := by
  simp [chi, add_dotProduct]

lemma chi_add_right (U : Mat n) (u v w : Vec n) : chi U u (v + w) = chi U u v + chi U u w := by
  simp [chi, mulVec_add, dotProduct_add]

lemma chi_sub_left (U : Mat n) (u v w : Vec n) : chi U (u - v) w = chi U u w - chi U v w := by
  simp [chi, sub_dotProduct]

lemma chi_sub_right (U : Mat n) (u v w : Vec n) : chi U u (v - w) = chi U u v - chi U u w := by
  simp [chi, mulVec_sub, dotProduct_sub]

lemma chi_smul_left (U : Mat n) (c : ℤ) (v w : Vec n) : chi U (c • v) w = c * chi U v w := by
  simp only [chi, smul_dotProduct, smul_eq_mul]

lemma chi_smul_right (U : Mat n) (c : ℤ) (v w : Vec n) : chi U v (c • w) = c * chi U v w := by
  simp only [chi, mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma chi_neg_left (U : Mat n) (v w : Vec n) : chi U (-v) w = -chi U v w := by
  simp [chi, neg_dotProduct]

lemma chi_neg_right (U : Mat n) (v w : Vec n) : chi U v (-w) = -chi U v w := by
  simp [chi, mulVec_neg, dotProduct_neg]

lemma pair_add_left (U : Mat n) (u v w : Vec n) : pair U (u + v) w = pair U u w + pair U v w := by
  simp [pair_eq_chi_add, chi_add_left, chi_add_right]; ring

lemma pair_add_right (U : Mat n) (u v w : Vec n) : pair U u (v + w) = pair U u v + pair U u w := by
  rw [pair_comm, pair_add_left, pair_comm, pair_comm U w]

lemma pair_sub_left (U : Mat n) (u v w : Vec n) : pair U (u - v) w = pair U u w - pair U v w := by
  simp [pair_eq_chi_add, chi_sub_left, chi_sub_right]; ring

lemma pair_sub_right (U : Mat n) (u v w : Vec n) : pair U u (v - w) = pair U u v - pair U u w := by
  rw [pair_comm, pair_sub_left, pair_comm, pair_comm U w]

lemma pair_smul_left (U : Mat n) (c : ℤ) (v w : Vec n) : pair U (c • v) w = c * pair U v w := by
  rw [pair_eq_chi_add, pair_eq_chi_add, chi_smul_left, chi_smul_right]; ring

lemma pair_smul_right (U : Mat n) (c : ℤ) (v w : Vec n) : pair U v (c • w) = c * pair U v w := by
  rw [pair_comm, pair_smul_left, pair_comm]

lemma pair_neg_left (U : Mat n) (v w : Vec n) : pair U (-v) w = -pair U v w := by
  simp [pair_eq_chi_add, chi_neg_left, chi_neg_right]; ring

lemma pair_neg_right (U : Mat n) (v w : Vec n) : pair U v (-w) = -pair U v w := by
  rw [pair_comm, pair_neg_left, pair_comm]

lemma chi_simple (U : Mat n) (i j : Fin n) : chi U (simple i) (simple j) = U i j := by
  simp [chi, simple, mulVec, dotProduct, Pi.single_apply]

lemma gram_simple (U : Mat n) : gram U simple = U := by
  ext i j; simp [gram, chi_simple]

lemma gram_eq_mul (U : Mat n) (F : Fin n → Vec n) : gram U F = (colMat F)ᵀ * U * colMat F := by
  ext a b
  rw [transpose_colMat_mul_mul_apply]; rfl

lemma col_eq_mulVec (L : Mat n) (i : Fin n) : col L i = L *ᵥ simple i := by
  ext r; simp [col, simple, mulVec, dotProduct, Pi.single_apply]

lemma colMat_col (L : Mat n) : colMat (col L) = L := by
  ext i a; rfl

lemma col_colMat (F : Fin n → Vec n) : col (colMat F) = F := by
  funext a; ext i; rfl

/-- `G_U = U + Uᵀ` is symmetric with `2` on the diagonal for `U` unitriangular. -/
lemma isCartanLike_G {U : Mat n} (hU : IsUnitri U) : IsCartanLike (U + Uᵀ) :=
  isCartanLike_symm_of_unitri hU

end QuiverMutation.Paper
