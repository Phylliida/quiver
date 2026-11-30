import QuiverMutation.UserImpl.InfRun

/-!
# The invariants `J` and `b` of a lattice (WP6 of `TERMINATION-LEAN-BLUEPRINT.md`)

For a family `v : Fin k → Vec n`, with Euler form `U` and functional `ψ`, put (as real matrices)
`E = Vᵀ U V` (the `χ`-Gram matrix), `h = Vᵀ ψ` (the heights),
`J = h ⬝ E⁻¹ h` and `b = k − tr(E⁻¹ Eᵀ)`.
These are the quantities of the J and path-shadow rules (`PROVER-INSIGHTS.md` R4.1, R5.1).

* `jval_change`, `bval_change`: both are invariant under a change of basis `w = P v` with `P` invertible.
* `exists_change_of_span_eq`: two families spanning the same `ℤ`-lattice, the first linearly independent, are
  related by an integer matrix `P` with `det P = ±1`.
* `jval_eq_of_span_eq`, `bval_eq_of_span_eq`: so `J` and `b` depend only on the lattice.
-/

namespace QuiverMutation.InfRun

open Matrix

variable {n k : ℕ}

/-- The vectors of a family as the columns of a real matrix. -/
def vmat (v : Fin k → Vec n) : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => ((v a i : ℤ) : ℝ)

/-- The real `χ`-Gram matrix `E = Vᵀ U V`. -/
def gramR (U : Mat n) (v : Fin k → Vec n) : Matrix (Fin k) (Fin k) ℝ :=
  (vmat v)ᵀ * U.map (Int.cast : ℤ → ℝ) * vmat v

/-- The heights `h = Vᵀ ψ`. -/
def hts (ψ : Fin n → ℝ) (v : Fin k → Vec n) : Fin k → ℝ := (vmat v)ᵀ *ᵥ ψ

/-- `J = h ⬝ E⁻¹ h`. -/
noncomputable def jval (U : Mat n) (ψ : Fin n → ℝ) (v : Fin k → Vec n) : ℝ :=
  hts ψ v ⬝ᵥ ((gramR U v)⁻¹ *ᵥ hts ψ v)

/-- `b = k − tr(E⁻¹ Eᵀ)`. -/
noncomputable def bval (U : Mat n) (v : Fin k → Vec n) : ℝ :=
  (k : ℝ) - trace ((gramR U v)⁻¹ * (gramR U v)ᵀ)

lemma gramR_apply (U : Mat n) (v : Fin k → Vec n) (a b : Fin k) :
    gramR U v a b = (bil U (v a) (v b) : ℝ) := by
  simp only [gramR, vmat, bil, Matrix.mul_apply, transpose_apply, of_apply, map_apply, dotProduct,
    mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hts_apply (ψ : Fin n → ℝ) (v : Fin k → Vec n) (a : Fin k) : hts ψ v a = ev ψ (v a) := by
  simp only [hts, vmat, mulVec, dotProduct, transpose_apply, of_apply, ev]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A change of basis `w a = Σ_b P a b • v b` multiplies the columns: `W = V Pᵀ`. -/
lemma vmat_change (v : Fin k → Vec n) (P : Matrix (Fin k) (Fin k) ℤ) :
    vmat (fun a => ∑ b, P a b • v b) = vmat v * (P.map (Int.cast : ℤ → ℝ))ᵀ := by
  ext i a
  simp only [vmat, of_apply, Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma gramR_change (U : Mat n) (v : Fin k → Vec n) (P : Matrix (Fin k) (Fin k) ℤ) :
    gramR U (fun a => ∑ b, P a b • v b) =
      P.map (Int.cast : ℤ → ℝ) * gramR U v * (P.map (Int.cast : ℤ → ℝ))ᵀ := by
  simp only [gramR, vmat_change, transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma hts_change (ψ : Fin n → ℝ) (v : Fin k → Vec n) (P : Matrix (Fin k) (Fin k) ℤ) :
    hts ψ (fun a => ∑ b, P a b • v b) = P.map (Int.cast : ℤ → ℝ) *ᵥ hts ψ v := by
  simp only [hts, vmat_change, transpose_mul, transpose_transpose, mulVec_mulVec]

/-- **`J` is invariant under an invertible change of basis.** -/
lemma jval_change (U : Mat n) (ψ : Fin n → ℝ) (v : Fin k → Vec n) (P : Matrix (Fin k) (Fin k) ℤ)
    (hP : IsUnit (P.map (Int.cast : ℤ → ℝ)).det) :
    jval U ψ (fun a => ∑ b, P a b • v b) = jval U ψ v := by
  set R := P.map (Int.cast : ℤ → ℝ)
  have hRT : IsUnit Rᵀ.det := by rwa [det_transpose]
  have hRinv : ∀ x, R⁻¹ *ᵥ (R *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul R hP, one_mulVec]
  have key : ∀ x y, (R *ᵥ x) ⬝ᵥ (Rᵀ⁻¹ *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, mul_nonsing_inv _ hRT, vecMul_one]
  unfold jval
  rw [gramR_change, hts_change, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec,
    ← mulVec_mulVec, hRinv, key]

/-- **`b` is invariant under an invertible change of basis.** -/
lemma bval_change (U : Mat n) (v : Fin k → Vec n) (P : Matrix (Fin k) (Fin k) ℤ)
    (hP : IsUnit (P.map (Int.cast : ℤ → ℝ)).det) :
    bval U (fun a => ∑ b, P a b • v b) = bval U v := by
  set R := P.map (Int.cast : ℤ → ℝ)
  have hRT : IsUnit Rᵀ.det := by rwa [det_transpose]
  unfold bval
  congr 1
  rw [gramR_change, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul, transpose_mul,
    transpose_transpose]
  have : Rᵀ⁻¹ * ((gramR U v)⁻¹ * R⁻¹) * (R * ((gramR U v)ᵀ * Rᵀ)) =
      Rᵀ⁻¹ * ((gramR U v)⁻¹ * (gramR U v)ᵀ * Rᵀ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R⁻¹ R, nonsing_inv_mul R hP, Matrix.one_mul]
  rw [this, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hRT, Matrix.mul_one]

/-- **Same lattice ⇒ unimodular change of basis.** -/
lemma exists_change_of_span_eq {v w : Fin k → Vec n} (hv : LinearIndependent ℤ v)
    (hspan : Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v)) :
    ∃ P : Matrix (Fin k) (Fin k) ℤ, IsUnit (P.map (Int.cast : ℤ → ℝ)).det ∧
      w = fun a => ∑ b, P a b • v b := by
  have hw : ∀ a, ∃ c : Fin k → ℤ, ∑ b, c b • v b = w a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hspan ▸ Submodule.subset_span ⟨a, rfl⟩)
  have hv' : ∀ a, ∃ c : Fin k → ℤ, ∑ b, c b • w b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hspan.symm ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose P hP using hw
  choose Q hQ using hv'
  set PM : Matrix (Fin k) (Fin k) ℤ := Matrix.of P
  set QM : Matrix (Fin k) (Fin k) ℤ := Matrix.of Q
  have hwP : w = fun a => ∑ b, PM a b • v b := funext fun a => (hP a).symm
  have hQP : QM * PM = 1 := by
    have hlin := Fintype.linearIndependent_iff.1 hv
    ext a c
    have h1 : v a = ∑ b, (QM * PM) a b • v b := by
      conv_lhs => rw [← hQ a]
      simp only [hwP, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.sum_smul, PM, QM, of_apply]
    have key : ∑ b, ((QM * PM) a b - if a = b then 1 else 0) • v b = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    have := hlin _ key c
    rw [one_apply]; linarith
  refine ⟨PM, ?_, hwP⟩
  have hdet : QM.det * PM.det = 1 := by rw [← det_mul, hQP, det_one]
  have hcast : (PM.map (Int.cast : ℤ → ℝ)).det = (PM.det : ℝ) := by
    rw [show PM.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix PM from rfl,
      ← RingHom.map_det]; rfl
  rw [hcast]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]

/-- **`J` and `b` depend only on the lattice.** -/
lemma jval_bval_eq_of_span_eq (U : Mat n) (ψ : Fin n → ℝ) {v w : Fin k → Vec n}
    (hv : LinearIndependent ℤ v)
    (hspan : Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v)) :
    jval U ψ w = jval U ψ v ∧ bval U w = bval U v := by
  obtain ⟨P, hP, rfl⟩ := exists_change_of_span_eq hv hspan
  exact ⟨jval_change U ψ v P hP, bval_change U v P hP⟩

end QuiverMutation.InfRun
