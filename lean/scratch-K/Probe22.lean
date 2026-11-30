import QuiverMutation.Tang.GMat
import Mathlib.LinearAlgebra.Matrix.Adjugate
open QuiverMutation Matrix Tang
namespace KDesc
variable {n : ℕ}

theorem mulVec_updateRow_single {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n)
    (x : Fin n → R) (r : Fin n) :
    (A.updateRow i (Pi.single j 1) *ᵥ x) r = if r = i then x j else (A *ᵥ x) r := by
  by_cases h : r = i
  · subst h; simp [mulVec, updateRow_self]
  · simp [mulVec, h]

/-- A nonzero cofactor makes `x ↦ x j` injective on `ker A`. -/
theorem eq_zero_of_adjugate_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (h : adjugate A j i ≠ 0)
    {x : Fin n → R} (hx : A *ᵥ x = 0) (hxj : x j = 0) : x = 0 := by
  set M := A.updateRow i (Pi.single j 1) with hM
  have hdet : M.det ≠ 0 := by rwa [adjugate_apply] at h
  have hMx : M *ᵥ x = 0 := by
    funext r; rw [hM, mulVec_updateRow_single]; split_ifs
    · exact hxj
    · rw [hx]
  have : M.det • x = 0 := by
    rw [← one_smul R x, ← smul_assoc, smul_eq_mul, mul_one, ← one_mulVec x, ← smul_mulVec,
      ← adjugate_mul, ← mulVec_mulVec, hMx, mulVec_zero]
  exact (smul_eq_zero.mp this).resolve_left hdet

/-- Kernel line: `c_j • u = u_j • c` for `c` the `i`-th column of `adj A` (when `det A = 0`). -/
theorem ker_line {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} (hdet : A.det = 0) {i j : Fin n} (h : adjugate A j i ≠ 0)
    {u : Fin n → R} (hu : A *ᵥ u = 0) :
    adjugate A j i • u = u j • (fun r => adjugate A r i) := by
  have hc : A *ᵥ (fun r => adjugate A r i) = 0 := by
    have := congrArg (fun M => M *ᵥ Pi.single i 1) (mul_adjugate A)
    simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
    convert this using 2; funext r; simp [mulVec, dotProduct, Pi.single_apply]
  have := eq_zero_of_adjugate_ne_zero h (x := adjugate A j i • u - u j • (fun r => adjugate A r i))
    (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hc]; simp) (by simp [mul_comm])
  exact sub_eq_zero.mp this

/-- `adj F = det F • F` when `F * F = 1`. -/
theorem adjugate_of_involutive {R : Type*} [CommRing R] {F : Matrix (Fin n) (Fin n) R} (hF : F * F = 1) :
    adjugate F = F.det • F := by
  calc adjugate F = adjugate F * (F * F) := by rw [hF, Matrix.mul_one]
    _ = (adjugate F * F) * F := by rw [Matrix.mul_assoc]
    _ = F.det • F := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

theorem adjugate_gmutate {B : Mat n} (hB : GIsSkew B) (k : Fin n) :
    adjugate (gmutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ := by
  have hF := Fmat_mul_self k B
  have hd : (Fmat k B).det * (Fmat k B).det = 1 := by rw [← det_mul, hF, det_one]
  rw [gmutate_eq_FT_mul_mul hB, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_involutive hF,
    ← adjugate_transpose, adjugate_of_involutive hF, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  rw [hd, one_smul]
end KDesc
#print axioms KDesc.ker_line
#print axioms KDesc.adjugate_gmutate
