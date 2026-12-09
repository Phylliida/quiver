import QuiverMutation.Skew.STStmtS
import QuiverMutation.ST.Prelim

/-!
# Rep-free preliminaries for the species port of Speyer–Thomas (SKEW, M1)

* `reflMatS_mulVec_of_dvd`: the coroot formula `s_v x = x - ((v, x)/d(v)) v` whenever `d(v) ≠ 0` divides
  every `(v, e_j)` (no real-root hypothesis).
* `GramTri d B0 v`: the Euler Gram matrix `(⟨v_a, v_b⟩)` (`⟨,⟩ = companionS d B0`) is upper triangular with
  diagonal `d(v_a) = (v_a, v_a)/2`, and `d(v_a) ≠ 0` divides `(v_a, e_j)`.
* **`reflProdS_eq_coxeter_of_gram`** (species Gram lemma, cf. `ST.reflProd_eq_coxeter_of_gram`):
  `GramTri d B0 v ⇒ s_{v_1} ⋯ s_{v_n} = coxeter B0` (reflections with coroots).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.ST QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-- `s_v x = x - ((v, x)/d(v)) v` whenever `d(v) ≠ 0` divides every `(v, e_j)`. -/
lemma reflMatS_mulVec_of_dvd {v : Vec n} (hpos : rootLen d B0 v ≠ 0)
    (hdv : ∀ j, rootLen d B0 v ∣ (v ᵥ* symz d B0) j) (x : Vec n) :
    reflMatS d B0 v *ᵥ x = x - (bil (symz d B0) v x / rootLen d B0 v) • v := by
  have key : bil (symz d B0) v x = rootLen d B0 v * (corow d B0 v ⬝ᵥ x) := by
    rw [bil, dotProduct_mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [corow]
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdv j)]
  rw [reflMatS, sub_mulVec, one_mulVec, vecMulVec_mulVec, key, Int.mul_ediv_cancel_left _ hpos]
  ext i; simp [mul_comm]

lemma dvd_bil_of_dvd {v : Vec n} {c : ℤ} (hdv : ∀ j, c ∣ (v ᵥ* symz d B0) j) (x : Vec n) :
    c ∣ bil (symz d B0) v x := by
  rw [bil, dotProduct_mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (hdv j) _

/-- Triangular Gram data of a family `v` (the species analogue of a unitriangular Gram matrix). -/
structure GramTri (d : Fin n → ℤ) (B0 : Mat n) (v : Fin n → Vec n) : Prop where
  lower : ∀ a b, b < a → ((colMat v)ᵀ * companionS d B0 * colMat v) a b = 0
  diag : ∀ a, ((colMat v)ᵀ * companionS d B0 * colMat v) a a = rootLen d B0 (v a)
  pos : ∀ a, rootLen d B0 (v a) ≠ 0
  dvd : ∀ a j, rootLen d B0 (v a) ∣ (v a ᵥ* symz d B0) j

lemma bil_simple_simple (M : Mat n) (a j : Fin n) : bil M (simple a) (simple j) = M a j := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- The normalized Gram matrix `S'_{aj} = (v_a, v_j)/d(v_a)` (a generalized Cartan matrix in the basis `v`). -/
def gramCartan (d : Fin n → ℤ) (B0 : Mat n) (v : Fin n → Vec n) : Mat n := fun a j =>
  ((colMat v)ᵀ * symz d B0 * colMat v) a j / rootLen d B0 (v a)

/-- Transport of a coroot reflection to the basis `v`. -/
lemma reflMatS_mul_colMat {v : Fin n → Vec n} (hT : GramTri d B0 v) (a : Fin n) :
    reflMatS d B0 (v a) * colMat v = colMat v * reflMat (gramCartan d B0 v) (simple a) := by
  ext i j
  have hcol : ∀ M : Mat n, (M *ᵥ simple j) i = M i j := fun M => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  rw [← hcol (reflMatS d B0 (v a) * colMat v), ← hcol (colMat v * reflMat (gramCartan d B0 v) (simple a)),
    ← mulVec_mulVec, ← mulVec_mulVec, colMat_mulVec_simple, reflMatS_mulVec_of_dvd (hT.pos a) (hT.dvd a),
    reflMat_mulVec, mulVec_sub, mulVec_smul, colMat_mulVec_simple, colMat_mulVec_simple,
    bil_simple_simple, gramCartan, transpose_colMat_mul_mul_apply]

/-- `s_{v_1} ⋯ s_{v_n} V = V c'` with `c'` the product of the simple reflections of `gramCartan`. -/
lemma reflProdS_mul_colMat {v : Fin n → Vec n} (hT : GramTri d B0 v) :
    reflProdS d B0 v * colMat v = colMat v * reflProd (gramCartan d B0 v) simple := by
  unfold reflProdS reflProd
  exact list_prod_mul_comm (fun a => reflMatS_mul_colMat hT a) _

lemma det_companionS_ne_zero (h : IsSymz d B0) : (companionS d B0).det ≠ 0 := by
  rw [Matrix.det_of_upperTriangular (fun i j (hji : j < i) => companionS_lower d B0 i j hji)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => by rw [companionS_diag]; exact (h.pos a).ne'

/-- **Species Gram lemma**: if the Euler Gram matrix of `v` is upper triangular with diagonal `d(v_a)` (and
`d(v_a)` divides `(v_a, e_j)`), then `s_{v_1} ⋯ s_{v_n} = s_1 ⋯ s_n` (reflections with coroots). -/
theorem reflProdS_eq_coxeter_of_gram (h : IsSymz d B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (hT : GramTri d B0 v) : reflProdS d B0 v = coxeter B0 := by
  set U := companionS d B0
  set V := colMat v
  set W := Vᵀ * U * V with hWdef
  have hS : symz d B0 = U + Uᵀ := symz_eq_companionS_add h hup
  have hG : Vᵀ * symz d B0 * V = W + Wᵀ := by
    rw [hS, hWdef, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hWS : ∀ a j, W a a * gramCartan d B0 v a j = W a j + W j a := by
    intro a j
    have hdj : rootLen d B0 (v a) ∣ (Vᵀ * symz d B0 * V) a j := by
      rw [transpose_colMat_mul_mul_apply]; exact dvd_bil_of_dvd (hT.dvd a) _
    have hd : W a a = rootLen d B0 (v a) := hT.diag a
    rw [hd, gramCartan, Int.mul_ediv_cancel' hdj, hG]
    rfl
  have hWc : W * reflProd (gramCartan d B0 v) simple = -Wᵀ :=
    mul_reflProd_simple_gen (fun a b hba => hT.lower a b hba) hWS
  have hRV := reflProdS_mul_colMat hT
  have hUc : U * coxeter B0 = -Uᵀ := companionS_mul_coxeter h hup
  have key : Vᵀ * U * (reflProdS d B0 v - coxeter B0) * V = 0 := by
    have h1 : Vᵀ * U * reflProdS d B0 v * V = -Wᵀ := by
      rw [Matrix.mul_assoc, hRV, ← Matrix.mul_assoc, hWc]
    have h2 : Vᵀ * U * coxeter B0 * V = -Wᵀ := by
      rw [Matrix.mul_assoc Vᵀ, hUc, hWdef, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_self]
  have hdetW : W.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (fun i j (hji : j < i) => hT.lower i j hji)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by rw [hT.diag a]; exact hT.pos a
  have hdetU : U.det ≠ 0 := det_companionS_ne_zero h
  have hdetV : V.det ≠ 0 := by
    intro h0; rw [hWdef, det_mul, det_mul, h0, mul_zero] at hdetW; exact hdetW rfl
  have hA : (Vᵀ * U).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero hdetV hdetU
  have hY : (reflProdS d B0 v - coxeter B0) * V = 0 :=
    eq_zero_of_det_mul hA (by rw [← Matrix.mul_assoc]; exact key)
  have hY' : Vᵀ * (reflProdS d B0 v - coxeter B0)ᵀ = 0 := by
    rw [← transpose_mul, hY, transpose_zero]
  have := eq_zero_of_det_mul (by rwa [det_transpose]) hY'
  rw [transpose_eq_zero, sub_eq_zero] at this
  exact this

/-- Triangular Gram data forces a nonzero determinant of the class matrix. -/
theorem GramTri.det_ne_zero (h : IsSymz d B0) {v : Fin n → Vec n} (hT : GramTri d B0 v) :
    (colMat v).det ≠ 0 := by
  have hdetW : ((colMat v)ᵀ * companionS d B0 * colMat v).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (fun i j (hji : j < i) => hT.lower i j hji)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by rw [hT.diag a]; exact hT.pos a
  intro h0; rw [det_mul, det_mul, h0, mul_zero] at hdetW; exact hdetW rfl

end QuiverMutation.Skew
