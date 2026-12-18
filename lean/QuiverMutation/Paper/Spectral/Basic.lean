import QuiverMutation.GenSection
import QuiverMutation.SpectralExists
import QuiverMutation.WildPSD
import QuiverMutation.Frames.Defs
import QuiverMutation.TheoremA

/-!
# Paper §3, basic objects: `f_U`, `c_U`, the pencil `U + tUᵀ`, indefiniteness

"Recognizing mutation-acyclic quivers in polynomial time" (draft 4), §3.1, display (3.1) and the
paragraph after it.

* `Paper.fU U = det(U + tUᵀ)` (an integer polynomial), `Paper.cU U = -U⁻¹Uᵀ` (Paper §2, the Coxeter
  transformation of `U`), `Paper.pen U t = U + tUᵀ` (real matrix).
* `Paper.eq_3_1_charpoly`: `f_U` is the characteristic polynomial of `c_U`.
* `Paper.eq_3_1_frame`: `f_U = f_E` for a frame `(E, L)` of `U` (`Frames.IsFrame`, Paper Def 2.5).

The Euler matrix `E` of an acyclic quiver with a topological order is `companion Q` for a skew
`UpperLabelled Q`; then `G_E = E + Eᵀ = cartan Q` and `Φ = c_E = coxeter Q`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-- **Paper (3.1)**: `f_U(t) = det(U + tUᵀ)`, as a polynomial with integer coefficients. -/
noncomputable def fU (U : Mat n) : ℤ[X] :=
  ((Polynomial.C : ℤ →+* ℤ[X]).mapMatrix U + (X : ℤ[X]) • (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix Uᵀ).det

/-- The Coxeter transformation `c_U = -U⁻¹Uᵀ` (Paper §2.1). For unitriangular `U` the inverse is
integral. -/
noncomputable def cU (U : Mat n) : Mat n := -(U⁻¹ * Uᵀ)

/-- The real matrix `U + tUᵀ`. -/
noncomputable def pen (U : Mat n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := toReal U + t • (toReal U)ᵀ

/-- The integer polynomial `f` viewed over `ℝ`. -/
noncomputable def realP (f : ℤ[X]) : ℝ[X] := f.map (Int.castRingHom ℝ)

/-- `ρ` is the largest real root of `f`. -/
def IsLargestRealRoot (f : ℤ[X]) (ρ : ℝ) : Prop :=
  (realP f).IsRoot ρ ∧ ∀ t : ℝ, (realP f).IsRoot t → t ≤ ρ

/-- A symmetric integer matrix is *indefinite* if its real quadratic form takes both signs. -/
def Indefinite (S : Mat n) : Prop :=
  (∃ x : Fin n → ℝ, x ⬝ᵥ (toReal S *ᵥ x) < 0) ∧ ∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (toReal S *ᵥ x)

lemma det_unitri {U : Mat n} (hU : IsUnitri U) : U.det = 1 := det_eq_one_of_unitri hU

lemma mul_inv_unitri {U : Mat n} (hU : IsUnitri U) : U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U (by rw [det_unitri hU]; exact isUnit_one)

lemma inv_mul_unitri {U : Mat n} (hU : IsUnitri U) : U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U (by rw [det_unitri hU]; exact isUnit_one)

/-- `U c_U = -Uᵀ`. -/
lemma mul_cU {U : Mat n} (hU : IsUnitri U) : U * cU U = -Uᵀ := by
  rw [cU, Matrix.mul_neg, ← Matrix.mul_assoc, mul_inv_unitri hU, Matrix.one_mul]

/-- `c_U` is the product of the reflections `s_1 ⋯ s_n` of `(,)_U` (Paper Lemma 2.2). -/
lemma cU_eq_reflProd {U : Mat n} (hU : IsUnitri U) : cU U = reflProd (U + Uᵀ) simple := by
  have h := mul_reflProd_simple hU
  have : U⁻¹ * (U * reflProd (U + Uᵀ) simple) = U⁻¹ * (-Uᵀ) := by rw [h]
  rw [← Matrix.mul_assoc, inv_mul_unitri hU, Matrix.one_mul] at this
  rw [this, cU, Matrix.mul_neg]

/-- For the Euler matrix `E = companion Q`, `c_E = Φ = coxeter Q`. -/
lemma cU_companion {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) :
    cU (companion Q) = coxeter Q := by
  rw [cU_eq_reflProd (companion_isUnitri Q), coxeter, cartan_eq_companion_add hskew hup]

lemma mapMatrix_C_det {U : Mat n} (hU : IsUnitri U) :
    ((Polynomial.C : ℤ →+* ℤ[X]).mapMatrix U).det = 1 := by
  rw [← RingHom.map_det, det_unitri hU, map_one]

/-- **Paper (3.1), first claim**: `f_U` is the characteristic polynomial of `c_U`. -/
theorem eq_3_1_charpoly {U : Mat n} (hU : IsUnitri U) : fU U = (cU U).charpoly := by
  set φ : ℤ →+* ℤ[X] := Polynomial.C
  have key : φ.mapMatrix U * charmatrix (cU U) = (X : ℤ[X]) • φ.mapMatrix U + φ.mapMatrix Uᵀ := by
    rw [charmatrix, cU, map_neg, sub_neg_eq_add, Matrix.mul_add, map_mul, ← Matrix.mul_assoc,
      ← map_mul, mul_inv_unitri hU, map_one, Matrix.one_mul, Matrix.scalar_apply]
    congr 1
    ext i j
    simp [mul_diagonal, mul_comm]
  have h1 : (charmatrix (cU U)).det = (φ.mapMatrix U * charmatrix (cU U)).det := by
    rw [det_mul, mapMatrix_C_det hU, one_mul]
  rw [Matrix.charpoly, h1, key, fU, ← det_transpose]
  congr 1
  rw [transpose_add, transpose_smul, add_comm]
  simp [φ, RingHom.mapMatrix_apply, transpose_map]

/-- **Paper (3.1), second claim**: if `(E, L)` is a frame for `U` (`U = LᵀEL`), then `f_U = f_E`
(`U + tUᵀ = Lᵀ(E + tEᵀ)L` and `det L = ±1`). -/
theorem eq_3_1_frame {U Q L : Mat n} (hU : IsUnitri U) (hL : Frames.IsFrame U Q L) :
    fU U = fU (companion Q) := by
  set φ : ℤ →+* ℤ[X] := Polynomial.C
  set E := companion Q
  have hgram : Lᵀ * E * L = U := hL.1
  have hdetL : L.det * L.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, det_unitri (companion_isUnitri Q), det_unitri hU] at this
    linarith
  have hpen : φ.mapMatrix U + (X : ℤ[X]) • φ.mapMatrix Uᵀ =
      (φ.mapMatrix L)ᵀ * (φ.mapMatrix E + (X : ℤ[X]) • φ.mapMatrix Eᵀ) * φ.mapMatrix L := by
    have hT : (φ.mapMatrix L)ᵀ = φ.mapMatrix Lᵀ := by
      simp [RingHom.mapMatrix_apply, transpose_map]
    rw [← hgram, hT]
    simp only [map_mul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [fU, hpen, det_mul, det_mul, det_transpose, ← fU]
  have : (φ.mapMatrix L).det * (φ.mapMatrix L).det = 1 := by
    rw [← RingHom.map_det, ← map_mul, hdetL, map_one]
  calc (φ.mapMatrix L).det * fU E * (φ.mapMatrix L).det
      = ((φ.mapMatrix L).det * (φ.mapMatrix L).det) * fU E := by ring
    _ = fU E := by rw [this, one_mul]

end QuiverMutation.Paper
