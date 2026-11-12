import QuiverMutation.Reflections
import QuiverMutation.Axioms.Literature

/-!
# The Weyl group and reflections in real roots

`IsW S M`: `M` is a product of simple reflections of `S`. For `S` symmetric with `2` on the
diagonal, elements of `W` are invertible isometries, real roots are the `W`-images of simple
vectors, the reflection in a real root lies in `W`, and `s_{w v} = w s_v w⁻¹`.

For `S = cartan B` (a symmetric generalized Cartan matrix) we add the positivity facts that depend
on `realRoot_nonneg_or_nonpos` (Kac): `s_i` permutes the positive roots other than `e_i`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `M` is a product of simple reflections of `S` (an element of the Weyl group `W`). -/
inductive IsW (S : Mat n) : Mat n → Prop
  | one : IsW S 1
  | mul (i : Fin n) {M : Mat n} : IsW S M → IsW S (reflMat S (simple i) * M)

section CartanLike

variable {S : Mat n} (hS : IsCartanLike S)
include hS

lemma reflSimple_mul_self (i : Fin n) : reflMat S (simple i) * reflMat S (simple i) = 1 := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, reflSimple_reflSimple hS, one_mulVec]

omit hS in
lemma IsW.comp {M N : Mat n} (hM : IsW S M) (hN : IsW S N) : IsW S (M * N) := by
  induction hM with
  | one => simpa using hN
  | mul i _ ih => rw [Matrix.mul_assoc]; exact .mul i ih

omit hS in
lemma isW_simple (i : Fin n) : IsW S (reflMat S (simple i)) := by
  simpa using IsW.mul i IsW.one

/-- Elements of `W` are invertible, with inverse in `W`. -/
lemma IsW.exists_inv {M : Mat n} (hM : IsW S M) : ∃ N, IsW S N ∧ N * M = 1 ∧ M * N = 1 := by
  induction hM with
  | one => exact ⟨1, .one, by simp, by simp⟩
  | @mul i M _ ih =>
    obtain ⟨N, hN, h1, h2⟩ := ih
    refine ⟨N * reflMat S (simple i), hN.comp (isW_simple i), ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat S (simple i)), reflSimple_mul_self hS,
        Matrix.one_mul, h1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.one_mul, reflSimple_mul_self hS]

/-- Elements of `W` preserve the form. -/
lemma IsW.bil_mulVec {M : Mat n} (hM : IsW S M) (x y : Vec n) :
    bil S (M *ᵥ x) (M *ᵥ y) = bil S x y := by
  induction hM with
  | one => simp
  | mul i _ ih => rw [← mulVec_mulVec, ← mulVec_mulVec, bil_reflSimple hS, ih]

omit hS in
lemma IsW.isRealRoot {M : Mat n} (hM : IsW S M) {v : Vec n} (hv : IsRealRoot S v) :
    IsRealRoot S (M *ᵥ v) := by
  induction hM with
  | one => simpa using hv
  | mul i _ ih => rw [← mulVec_mulVec]; exact .reflect i ih

omit hS in
/-- Real roots are the `W`-images of the simple vectors. -/
lemma isRealRoot_iff_exists {v : Vec n} :
    IsRealRoot S v ↔ ∃ M i, IsW S M ∧ v = M *ᵥ simple i := by
  constructor
  · intro h
    induction h with
    | simple i => exact ⟨1, i, .one, by simp⟩
    | reflect j _ ih =>
      obtain ⟨M, i, hM, rfl⟩ := ih
      exact ⟨_, i, .mul j hM, by rw [mulVec_mulVec]⟩
  · rintro ⟨M, i, hM, rfl⟩; exact hM.isRealRoot (.simple i)

lemma bil_mulVec_of_inv {M N : Mat n} (hM : IsW S M) (hMN : M * N = 1)
    (v x : Vec n) : bil S (M *ᵥ v) x = bil S v (N *ᵥ x) := by
  conv_lhs => rw [← one_mulVec x, ← hMN, ← mulVec_mulVec]
  exact hM.bil_mulVec hS v (N *ᵥ x)

/-- Conjugation: `s_{M v} = M s_v M⁻¹`. -/
lemma reflMat_mulVec_conj {M N : Mat n} (hM : IsW S M) (hNM : N * M = 1) (hMN : M * N = 1)
    (v : Vec n) : reflMat S (M *ᵥ v) = M * reflMat S v * N := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, mulVec_sub,
      mulVec_smul, mulVec_mulVec, hMN, one_mulVec, bil_mulVec_of_inv hS hM hMN]

omit hS in
lemma reflMat_neg (v : Vec n) : reflMat S (-v) = reflMat S v := by
  simp [reflMat, neg_vecMul, vecMulVec_neg, neg_vecMulVec]

omit hS in
lemma reflMat_mulVec_self {v : Vec n} (hv : bil S v v = 2) : reflMat S v *ᵥ v = -v := by
  rw [reflMat_mulVec, hv]; ext; simp; ring

omit hS in
lemma reflMat_mul_self {v : Vec n} (hv : bil S v v = 2) : reflMat S v * reflMat S v = 1 := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, bil_sub_smul_right, hv, one_mulVec]
  ext; simp; ring

/-- The reflection in a real root lies in `W`. -/
lemma IsRealRoot.reflMat_isW {v : Vec n} (hv : IsRealRoot S v) : IsW S (reflMat S v) := by
  obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
  obtain ⟨N, hN, hNM, hMN⟩ := hM.exists_inv hS
  rw [reflMat_mulVec_conj hS hM hNM hMN]
  exact (hM.comp (isW_simple i)).comp hN

end CartanLike

/-! ### Positivity (uses `realRoot_nonneg_or_nonpos`) -/

section Positivity

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- A positive real root other than `e_i` stays positive under `s_i`. -/
lemma reflSimple_nonneg_of_ne {i : Fin n} {v : Vec n} (hr : IsRealRoot (cartan B) v)
    (hv : Nonneg v) (hne : v ≠ simple i) : Nonneg (reflMat (cartan B) (simple i) *ᵥ v) := by
  have hS := isCartanLike_cartan hB
  have hcoord : ∀ j, (reflMat (cartan B) (simple i) *ᵥ v) j =
      v j - bil (cartan B) (simple i) v * simple i j := by
    intro j; rw [reflMat_mulVec]; simp
  rcases realRoot_nonneg_or_nonpos B hB (hr.reflect i) with h | h
  · exact h
  · exfalso
    have hz : ∀ j, j ≠ i → v j = 0 := fun j hj => by
      have := h j; rw [hcoord j] at this; simp [simple, hj] at this
      exact le_antisymm this (hv j)
    have hvi : v = v i • simple i := by
      ext j; by_cases hj : j = i
      · subst hj; simp [simple]
      · simp [simple, hj, hz j hj]
    have h2 := hr.bil_self hS
    rw [hvi] at h2
    simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
    have h22 := bil_simple_simple hS i
    unfold bil at h22
    rw [h22] at h2
    have h1 : v i = 1 := by nlinarith [hv i]
    exact hne (by rw [hvi, h1, one_smul])

/-- Every real root is positive or negative, and not both. -/
lemma realRoot_nonneg_xor {v : Vec n} (hr : IsRealRoot (cartan B) v) :
    (Nonneg v ∨ Nonpos v) ∧ ¬ (Nonneg v ∧ Nonpos v) := by
  refine ⟨realRoot_nonneg_or_nonpos B hB hr, fun ⟨h1, h2⟩ => ?_⟩
  have h0 : v = 0 := funext fun i => le_antisymm (h2 i) (h1 i)
  have := hr.bil_self (isCartanLike_cartan hB)
  simp [h0, bil] at this

end Positivity

end QuiverMutation
