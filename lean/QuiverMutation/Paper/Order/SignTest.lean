import QuiverMutation.Paper.Order.Pencil
import QuiverMutation.Frames.TwoTest
import QuiverMutation.SelectStage
import QuiverMutation.DominantLimit

/-!
# Paper §4.3: the sign test (Definition 4.5, Proposition 4.6)

* `PerronRoot U ρ`: `ρ` is the largest real root of `f_U`, simple and `> 1`.
* `PassesSignTest U` (Definition 4.5): with `ρ` as above, a left eigenvector `λ` of `c_U` for `ρ`
  has no zero entry and, after possibly replacing `λ` by `-λ`, its signs satisfy the sign condition
  (2.4) (`StOk`). `def_4_5_any`: then EVERY nonzero left eigenvector has these properties.
* `prop_4_6`: sign test + a frame `(E, L)` with `E` connected and `G_E` indefinite ⇒ mutation-acyclic.
* Kernel facts: the kernel of `U + ρUᵀ` is a line (`pen_ker_line`).
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- `ρ` is the largest real root of `f_U`, and it is simple and greater than `1`. -/
def PerronRoot (U : Mat n) (ρ : ℝ) : Prop :=
  IsLargestRealRoot (fU U) ρ ∧ 1 < ρ ∧ (realP (fU U)).rootMultiplicity ρ = 1

/-- **Definition 4.5 (def:signtest).** Let `U` be the companion in some order, and let the largest
real root `ρ` of `f_U` be simple and greater than `1`. The order *passes the sign test* if a left
eigenvector `λ` of `c_U` for `ρ` has no zero entry and, after possibly replacing `λ` by `-λ`
(the sign `η = ±1`), its signs `ε_i = sgn λ_i` satisfy the sign condition (2.4). -/
def PassesSignTest (U : Mat n) : Prop :=
  ∃ ρ : ℝ, PerronRoot U ρ ∧ ∃ lam : Fin n → ℝ, lam ≠ 0 ∧ lam ᵥ* toReal (cU U) = ρ • lam ∧
    (∀ i, lam i ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk U (fun i => η * sgnZ (lam i))

lemma PerronRoot.unique {U : Mat n} {ρ ρ' : ℝ} (h : PerronRoot U ρ) (h' : PerronRoot U ρ') :
    ρ = ρ' := le_antisymm (h'.1.2 ρ h.1.1) (h.1.2 ρ' h'.1.1)

/-! ### Eigenlines -/

/-- `c_U⁻¹ = -U⁻ᵀU`. -/
noncomputable def cUinv (U : Mat n) : Mat n := -((Uᵀ)⁻¹ * U)

lemma transpose_unitri_inv {U : Mat n} (hU : IsUnitri U) : Uᵀ * (Uᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [det_transpose, det_unitri hU]; exact isUnit_one)

lemma transpose_unitri_inv' {U : Mat n} (hU : IsUnitri U) : (Uᵀ)⁻¹ * Uᵀ = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [det_transpose, det_unitri hU]; exact isUnit_one)

lemma cUinv_mul_cU {U : Mat n} (hU : IsUnitri U) : cUinv U * cU U = 1 := by
  rw [cUinv, cU, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_inv_unitri hU,
    Matrix.one_mul, transpose_unitri_inv' hU]

lemma charpoly_cUinv (U : Mat n) : (cUinv U).charpoly = (cU U).charpoly := by
  rw [cUinv, ← Matrix.neg_mul, Matrix.charpoly_mul_comm, ← charpoly_transpose (cU U), cU,
    transpose_neg, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_neg]

lemma realP_charpoly (M : Mat n) : realP M.charpoly = (toReal M).charpoly := by
  rw [realP, ← charpoly_map]; rfl

/-- The kernel of `U + ρUᵀ` is a line, when `ρ` is a simple root of `f_U`. -/
lemma pen_ker_line {U : Mat n} (hU : IsUnitri U) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hs : (realP (fU U)).rootMultiplicity ρ = 1) {y x : Fin n → ℝ} (hy : pen U ρ *ᵥ y = 0)
    (hy0 : y ≠ 0) (hx : pen U ρ *ᵥ x = 0) : ∃ c : ℝ, x = c • y := by
  have hΦ : toReal U * toReal (cU U) = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_cU hU, toReal_neg, toReal_transpose]
  have hV : toReal U⁻¹ * toReal U = 1 := by rw [← toReal_mul, inv_mul_unitri hU, toReal_one]
  have hinv : toReal (cUinv U) * toReal (cU U) = 1 := by
    rw [← toReal_mul, cUinv_mul_cU hU, toReal_one]
  have key : ∀ v, pen U ρ *ᵥ v = 0 → toReal (cUinv U) *ᵥ v = ρ • v := by
    intro v hv
    have h1 := (pen_mulVec_eq_zero_iff hΦ hV hρ v).1 hv
    have h2 := congrArg (toReal (cUinv U) *ᵥ ·) h1
    simp only [mulVec_mulVec, hinv, one_mulVec, mulVec_smul] at h2
    calc toReal (cUinv U) *ᵥ v = ρ • (ρ⁻¹ • toReal (cUinv U) *ᵥ v) := by
          rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
      _ = ρ • v := by rw [← h2]
  have hsimple : (toReal (cUinv U)).charpoly.rootMultiplicity ρ = 1 := by
    rw [← realP_charpoly, charpoly_cUinv U, ← eq_3_1_charpoly hU]; exact hs
  exact eq_smul_of_eigvec hsimple (key y hy) hy0 (key x hx)

/-- Left eigenvectors of `c_U` for a simple root `ρ` of `f_U` form a line. -/
lemma left_eig_line {U : Mat n} (hU : IsUnitri U) {ρ : ℝ}
    (hs : (realP (fU U)).rootMultiplicity ρ = 1) {y x : Fin n → ℝ}
    (hy : y ᵥ* toReal (cU U) = ρ • y) (hy0 : y ≠ 0) (hx : x ᵥ* toReal (cU U) = ρ • x) :
    ∃ c : ℝ, x = c • y := by
  have hsimple : (toReal (cU U))ᵀ.charpoly.rootMultiplicity ρ = 1 := by
    rw [charpoly_transpose, ← realP_charpoly, ← eq_3_1_charpoly hU]; exact hs
  refine eq_smul_of_eigvec hsimple ?_ hy0 ?_
  · rw [mulVec_transpose]; exact hy
  · rw [mulVec_transpose]; exact hx

lemma sgnZ_smul_ne {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) : sgnZ (c * x) = sgnZ c * sgnZ x :=
  sgnZ_mul hc hx

/-- **Definition 4.5 does not depend on the choice of `λ`**: if the order passes the sign test, every
nonzero left eigenvector of `c_U` for `ρ` has no zero entry and satisfies the sign condition after a
global sign change. -/
theorem def_4_5_any {U : Mat n} (hU : IsUnitri U) (h : PassesSignTest U) {ρ : ℝ}
    (hρ : PerronRoot U ρ) {lam' : Fin n → ℝ} (h0 : lam' ≠ 0)
    (hE : lam' ᵥ* toReal (cU U) = ρ • lam') :
    (∀ i, lam' i ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk U (fun i => η * sgnZ (lam' i)) := by
  obtain ⟨ρ', hρ', lam, hlam0, hlamE, hnz, η, hη, hst⟩ := h
  have e := hρ.unique hρ'
  subst e
  obtain ⟨c, rfl⟩ := left_eig_line hU hρ.2.2 hlamE hlam0 hE
  have hc : c ≠ 0 := by rintro rfl; exact h0 (by simp)
  have hnz' : ∀ i, (c • lam) i ≠ 0 := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc (hnz i)
  refine ⟨hnz', η * sgnZ c, ?_, ?_⟩
  · rcases hη with rfl | rfl <;> rcases sgnZ_pm c with h | h <;> rw [h] <;> norm_num
  · convert hst using 2 with i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sgnZ_mul hc (hnz i)]
    have : sgnZ c * sgnZ c = 1 := by rcases sgnZ_pm c with h | h <;> rw [h] <;> norm_num
    calc η * sgnZ c * (sgnZ c * sgnZ (lam i)) = η * (sgnZ c * sgnZ c) * sgnZ (lam i) := by ring
      _ = η * sgnZ (lam i) := by rw [this, mul_one]

/-! ### Proposition 4.6 -/

/-- **Proposition 4.6 (prop:pass).** Suppose an order passes the sign test, and its companion `U` has
a frame `(E, L)` in which `E` is connected and `G_E` is indefinite. Then the quiver is
mutation-acyclic. -/
theorem prop_4_6 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hpass : PassesSignTest (companionAt B o)) {Q L : Mat n} (hQ : Standing Q)
    (hL : Frames.IsFrame (companionAt B o) Q L) : MutationAcyclic B := by
  obtain ⟨ρ, hρ, lam, hlam0, hlamE, hnz, η, hη, hst⟩ := hpass
  obtain ⟨sd⟩ := spectralData_nonempty hQ.skew hQ.up hQ.conn hQ.wild
  have hfU := eq_3_1_frame (companionAt_isUnitri B o) hL
  have hρsd : ρ = sd.ρ := by
    have := hρ.1; rw [hfU] at this; exact eq_sd_of_largest hQ.skew hQ.up sd this
  have hlp : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B o + (companionAt B o)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lam ⬝ᵥ x) := by
    intro x
    rw [← cU_eq_reflProd (companionAt_isUnitri B o), dotProduct_mulVec, hlamE, smul_dotProduct,
      smul_eq_mul, hρsd]
  obtain ⟨-, η', hη', hst'⟩ :=
    (Frames.signTest_iff hQ.skew hQ.up sd hL hlam0 hlp).2 ⟨hnz, η, hη, hst⟩
  exact Frames.two_test_mutationAcyclic hQ.skew hQ.up hQ.conn hQ.wild sd hB hL hη' hst'

/-! ### Invariance under reorderings with the same orientation -/

/-- If `U' = PᵀUP` with `det P = ±1`, then `f_{U'} = f_U`. -/
lemma fU_congr {U U' P : Mat n} (h : Pᵀ * U * P = U') (hdet : P.det * P.det = 1) :
    fU U' = fU U := by
  set φ : ℤ →+* Polynomial ℤ := Polynomial.C
  have hT : (φ.mapMatrix P)ᵀ = φ.mapMatrix Pᵀ := by
    simp [RingHom.mapMatrix_apply, transpose_map]
  have hpen : φ.mapMatrix U' + (Polynomial.X : Polynomial ℤ) • φ.mapMatrix U'ᵀ =
      (φ.mapMatrix P)ᵀ * (φ.mapMatrix U + (Polynomial.X : Polynomial ℤ) • φ.mapMatrix Uᵀ) *
        φ.mapMatrix P := by
    rw [← h, hT]
    simp only [map_mul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [fU, hpen, det_mul, det_mul, det_transpose, ← fU]
  have : (φ.mapMatrix P).det * (φ.mapMatrix P).det = 1 := by
    rw [← RingHom.map_det, ← map_mul, hdet, map_one]
  calc (φ.mapMatrix P).det * fU U * (φ.mapMatrix P).det
      = ((φ.mapMatrix P).det * (φ.mapMatrix P).det) * fU U := by ring
    _ = fU U := by rw [this, one_mul]

/-- The permutation matrix of `relOrd o σ`. -/
def permP (o σ : Equiv.Perm (Fin n)) : Mat n := colMat fun a => simple (relOrd o σ a)

lemma permP_apply (o σ : Equiv.Perm (Fin n)) (i a : Fin n) :
    permP o σ i a = if i = relOrd o σ a then 1 else 0 := by
  simp [permP, colMat, simple, Pi.single_apply]

lemma permP_mul_transpose (o σ : Equiv.Perm (Fin n)) : permP o σ * (permP o σ)ᵀ = 1 := by
  ext i j
  simp only [mul_apply, transpose_apply, permP_apply, one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((relOrd o σ).symm i)]
  · simp [eq_comm]
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h]; simp
  · simp

lemma transpose_mul_permP (o σ : Equiv.Perm (Fin n)) : (permP o σ)ᵀ * permP o σ = 1 :=
  mul_eq_one_comm.1 (permP_mul_transpose o σ)

lemma companionAt_sameOr_mat {B : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) :
    (permP o σ)ᵀ * companionAt B o * permP o σ = companionAt B σ := by
  ext a b
  rw [companionAt_sameOr h]
  show ((colMat fun c => simple (relOrd o σ c))ᵀ * companionAt B o *
    colMat fun c => simple (relOrd o σ c)) a b = _
  rw [transpose_colMat_mul_mul_apply]
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

lemma cU_conj {U P : Mat n} (hU : IsUnitri U) (hP : P * Pᵀ = 1) :
    cU (Pᵀ * U * P) = Pᵀ * cU U * P := by
  have hP' : Pᵀ * P = 1 := mul_eq_one_comm.1 hP
  have hinv : (Pᵀ * U * P)⁻¹ = Pᵀ * U⁻¹ * P := by
    refine Matrix.inv_eq_left_inv ?_
    calc Pᵀ * U⁻¹ * P * (Pᵀ * U * P) = Pᵀ * U⁻¹ * (P * Pᵀ) * U * P := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, Matrix.mul_assoc Pᵀ, inv_mul_unitri hU, Matrix.mul_one, hP']
  rw [cU, cU, hinv]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  rw [← Matrix.mul_assoc P Pᵀ, hP, Matrix.one_mul]

/-- **The sign test only depends on the orientation of the joined pairs.** -/
theorem passes_sameOr {B : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ)
    (hp : PassesSignTest (companionAt B o)) : PassesSignTest (companionAt B σ) := by
  obtain ⟨ρ, hρ, lam, hlam0, hlamE, hnz, η, hη, hst⟩ := hp
  set P := permP o σ
  have hPP := permP_mul_transpose o σ
  have hconj := companionAt_sameOr_mat h
  have hdet : P.det * P.det = 1 := by
    have := congrArg Matrix.det hPP; rwa [det_mul, det_transpose, det_one] at this
  have hf : fU (companionAt B σ) = fU (companionAt B o) := fU_congr hconj hdet
  have hc : cU (companionAt B σ) = Pᵀ * cU (companionAt B o) * P := by
    rw [← hconj]; exact cU_conj (companionAt_isUnitri B o) hPP
  set lam' := lam ᵥ* toReal P
  have hlam' : ∀ a, lam' a = lam (relOrd o σ a) := fun a => by
    simp only [lam', vecMul, dotProduct, toReal, map_apply, permP_apply, P, Int.coe_castRingHom]
    rw [Finset.sum_eq_single (relOrd o σ a)] <;> simp_all
  refine ⟨ρ, ⟨by rw [hf]; exact hρ.1, hρ.2.1, by rw [hf]; exact hρ.2.2⟩, lam', ?_, ?_,
    fun a => by rw [hlam']; exact hnz _, η, hη, ?_⟩
  · intro h0
    apply hlam0; funext i
    have := congrFun h0 ((relOrd o σ).symm i)
    rwa [hlam', Equiv.apply_symm_apply] at this
  · have hPPR : toReal P * toReal Pᵀ = 1 := by rw [← toReal_mul, hPP, toReal_one]
    calc lam' ᵥ* toReal (cU (companionAt B σ))
        = lam ᵥ* (toReal P * toReal Pᵀ * (toReal (cU (companionAt B o)) * toReal P)) := by
          rw [hc, toReal_mul, toReal_mul]; simp only [lam', vecMul_vecMul, Matrix.mul_assoc]
      _ = (lam ᵥ* toReal (cU (companionAt B o))) ᵥ* toReal P := by
          rw [hPPR, Matrix.one_mul, vecMul_vecMul]
      _ = ρ • lam' := by rw [hlamE, smul_vecMul]
  · have := stOk_sameOr h hst
    simpa only [hlam'] using this

/-- Frames transfer to an order with the same orientation (permute the columns). -/
theorem frame_sameOr {B : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) {Q L : Mat n}
    (hL : Frames.IsFrame (companionAt B o) Q L) :
    Frames.IsFrame (companionAt B σ) Q (L * permP o σ) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [← companionAt_sameOr_mat h, ← hL.1]; simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← mulVec_mulVec, permP, colMat_mulVec_simple]; exact hL.2 _

lemma SameOr.symm' {B : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) : SameOr B σ o :=
  fun v w hvw => (h v w hvw).symm

end QuiverMutation.Paper
