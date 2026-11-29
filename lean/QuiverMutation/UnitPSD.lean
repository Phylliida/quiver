import QuiverMutation.UnitAdmissible

/-!
# The guard of the one-vertex extension algorithm

If the Cartan matrix of the acyclic seed `Q₀` is positive semidefinite (finite or affine type), then every
c-vector companion `cGram Q₀ ks` is positive semidefinite (`cGram_psd`), so every seed of the mutation class has
`|b_ij| ≤ 2` (`abs_B_le_two`): the algorithm may abandon on a multiplicity `> 2`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma bil_sum_left (S : Mat n) (c : Fin n → Vec n) (x : Vec n) (y : Vec n) :
    bil S (∑ i, x i • c i) y = ∑ i, x i * bil S (c i) y := by
  simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_sum_right (S : Mat n) (c : Fin n → Vec n) (x : Vec n) (v : Vec n) :
    bil S v (∑ i, x i • c i) = ∑ i, x i * bil S v (c i) := by
  simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

lemma bil_eq_sum (S : Mat n) (x y : Vec n) : bil S x y = ∑ i, ∑ j, x i * S i j * y j := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The c-vector companion is positive semidefinite** when the seed's Cartan matrix is. -/
theorem cGram_psd {Q0 : Mat n} (ks : List (Fin n)) (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q0) x x) :
    ∀ x : Vec n, 0 ≤ bil (cGram Q0 ks) x x := by
  intro x
  set c := (seedOf Q0 ks).cvec
  have h := hpsd (∑ i, x i • c i)
  rw [bil_sum_left] at h
  simp only [bil_sum_right] at h
  rw [bil_eq_sum]
  calc (0 : ℤ) ≤ ∑ i, x i * ∑ j, x j * bil (cartan Q0) (c i) (c j) := h
    _ = ∑ i, ∑ j, x i * cGram Q0 ks i j * x j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [cGram, c]; ring

/-- On a positive semidefinite companion with `2` on the diagonal, off-diagonal entries are at most `2`. -/
lemma abs_le_two_of_psd {S : Mat n} (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 2)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) (i j : Fin n) (_hij : i ≠ j) : |S i j| ≤ 2 := by
  have hs : ∀ p q, simple p ⬝ᵥ (S *ᵥ simple q) = S p q := fun p q => by
    simp [simple, mulVec, dotProduct, Pi.single_apply]
  have key : ∀ e : ℤ, e * e = 1 → 0 ≤ 4 + 2 * e * S i j := fun e he => by
    have h := hpsd (simple i + e • simple j)
    unfold bil at h
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, hs, hs, hs, hs, hdiag, hdiag, hsym j i] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- **The guard**: at every seed of the mutation class of a finite or affine acyclic quiver, `|b_ij| ≤ 2`. -/
theorem abs_B_le_two {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q0) x x) (i j : Fin n) : |(seedOf Q0 ks).B i j| ≤ 2 := by
  obtain ⟨hdiag, habs, -⟩ := cGram_admissible hskew hup ks
  by_cases hij : i = j
  · subst hij
    have hB : IsSkew (seedOf Q0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
    have := hB i i; rw [show (seedOf Q0 ks).B i i = 0 by omega]; norm_num
  · have hsym : ∀ a b, cGram Q0 ks a b = cGram Q0 ks b a := fun a b => by
      simp only [cGram]; exact bil_comm (isCartanLike_cartan hskew) _ _
    rw [← habs i j hij]
    exact abs_le_two_of_psd hsym hdiag (cGram_psd ks hpsd) i j hij

end QuiverMutation
