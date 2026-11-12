import QuiverMutation.Roots

/-!
# Reflections of a symmetric form with `2` on the diagonal

Generic facts about `reflMat S v` when `S` is symmetric with `S i i = 2` (`IsCartanLike`): simple
reflections are involutive isometries, real roots have norm `2` and are closed under negation.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Reflections for a symmetric form with `2` on the diagonal -/

/-- Symmetric with `2` on the diagonal (true for `cartan B` when `B` is skew). -/
structure IsCartanLike (S : Mat n) : Prop where
  symm : ∀ i j, S j i = S i j
  diag : ∀ i, S i i = 2

lemma isCartanLike_cartan {B : Mat n} (hB : IsSkew B) : IsCartanLike (cartan B) where
  symm i j := by
    unfold cartan
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h, hB i j, abs_neg]
  diag i := by simp [cartan]

lemma bil_simple_left (S : Mat n) (i : Fin n) (v : Vec n) : bil S (simple i) v = (S *ᵥ v) i := by
  simp [bil, simple]

lemma bil_comm {S : Mat n} (hS : IsCartanLike S) (v w : Vec n) : bil S v w = bil S w v := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS.symm]; ring

lemma bil_simple_simple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) :
    bil S (simple i) (simple i) = 2 := by
  rw [bil_simple_left]; simp [simple, mulVec, dotProduct, Pi.single_apply, hS.diag]

lemma bil_sub_smul_left (S : Mat n) (v w x : Vec n) (a : ℤ) :
    bil S (v - a • w) x = bil S v x - a * bil S w x := by
  simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_sub_smul_right (S : Mat n) (v w x : Vec n) (a : ℤ) :
    bil S x (v - a • w) = bil S x v - a * bil S x w := by
  simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Simple reflections are involutions. -/
lemma reflSimple_reflSimple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) (v : Vec n) :
    reflMat S (simple i) *ᵥ (reflMat S (simple i) *ᵥ v) = v := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_sub_smul_right, bil_simple_simple hS]
  ext j; simp; ring

/-- Simple reflections preserve the form. -/
lemma bil_reflSimple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) (v w : Vec n) :
    bil S (reflMat S (simple i) *ᵥ v) (reflMat S (simple i) *ᵥ w) = bil S v w := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_sub_smul_left, bil_sub_smul_right,
    bil_sub_smul_right, bil_simple_simple hS, bil_comm hS v (simple i)]
  ring

lemma IsRealRoot.bil_self {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (h : IsRealRoot S v) :
    bil S v v = 2 := by
  induction h with
  | simple i => exact bil_simple_simple hS i
  | reflect i _ ih => rw [bil_reflSimple hS, ih]

lemma IsRealRoot.neg {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (h : IsRealRoot S v) :
    IsRealRoot S (-v) := by
  induction h with
  | simple i =>
    have : reflMat S (QuiverMutation.simple i) *ᵥ QuiverMutation.simple i =
        -QuiverMutation.simple i := by
      rw [reflMat_mulVec, bil_simple_simple hS]; ext j; simp; ring
    rw [← this]; exact .reflect i (.simple i)
  | reflect i _ ih =>
    rw [← mulVec_neg]; exact .reflect i ih

lemma IsRealRoot.of_reflect {S : Mat n} (hS : IsCartanLike S) {i : Fin n} {v : Vec n}
    (h : IsRealRoot S (reflMat S (QuiverMutation.simple i) *ᵥ v)) : IsRealRoot S v := by
  have := IsRealRoot.reflect i h
  rwa [reflSimple_reflSimple hS] at this

end QuiverMutation
