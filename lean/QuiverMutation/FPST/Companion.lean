import QuiverMutation.FPST.Graded
import QuiverMutation.Roots
import QuiverMutation.Tang.GMat

/-!
# Descent gradings, unipotent companions, and the specialization `t = 1`

Notes: `docs/formalization-survey/fpst/EULER-NOTE.md` (§5, §6).

[C] R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484.
[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* `euler_descent`: for **every** skew `B` and every injective height function `ρ` (a linear order), the graded
  quiver with the *descent grading* (`d a = 1` iff `a` goes down) has `E = Uᵀ - t U`, with `U = companionBy B ρ`
  the Fomin–Neville unipotent companion for that order [FN, Def. 4.2].
* `casals_FN_comparison` (**[C, Lemma 3.19]**): if all arrows go from smaller to larger labels
  (`UpperLabelled B`) and the grading is zero, then `E = Uᵀ - t U` with `U = companion B` (`Roots.lean`), and
  `det E = (-1)ⁿ Δ^{FN}(t)`, `Δ^{FN}(t) = det(t U - Uᵀ)` [FN, Def. 8.1]. Casals states this for tree quivers
  (where the zero grading is the unique dilation, [C, Lemma 3.16]); the identity itself needs only the order.
* `euler_eval_one`, `mutMat_eval_one`: at `t = 1`, `E(1) = B` and the congruence matrix `mutMat` is Tang's
  `Fmat k B`, so Theorem A specializes to `μ_k B = Fᵀ B F` (`Tang.gmutate_eq_FT_mul_mul`).
-/

namespace QuiverMutation.FPST

open Matrix LaurentPolynomial QuiverMutation

variable {n : ℕ}

/-- The cast of an integer matrix to `Λ`. -/
noncomputable def castMat (U : Mat n) : LMat n := U.map (Int.cast : ℤ → Λ)

lemma castMat_apply (U : Mat n) (i j : Fin n) : castMat U i j = (U i j : Λ) := rfl

/-- If all arrows `i → j` have degree `c`, the arrow polynomial is `#(D i j) • t^c`. -/
lemma arrowPoly_of_const {D : GArrows n} {i j : Fin n} {c : ℤ} (h : ∀ r ∈ D i j, r = c) :
    arrowPoly D i j = ((D i j).card : Λ) * T c := by
  rw [arrowPoly_apply, Multiset.eq_replicate_card.mpr h]
  simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

lemma natCast_card_eq_pos (G : GradedQuiver n) (i j : Fin n) :
    ((G.deg i j).card : Λ) = ((pos (G.B i j) : ℤ) : Λ) := by
  rw [← G.card_deg i j]; simp

/-! ### Descent gradings -/

/-- The unipotent companion for the linear order given by a height function `ρ` [FN, Def. 4.2]: `1` on the
diagonal, `-b_ij` if `ρ i < ρ j`, `0` if `ρ i > ρ j`. For `ρ = id` this is `companion B`. -/
def companionBy (B : Mat n) (ρ : Fin n → ℤ) : Mat n := fun i j =>
  if i = j then 1 else if ρ i < ρ j then -B i j else 0

/-- The descent grading of the order `ρ`: arrows `i → j` get degree `1` if `ρ j < ρ i`, else `0`. -/
def descentDeg (B : Mat n) (ρ : Fin n → ℤ) : GArrows n := fun i j =>
  Multiset.replicate (pos (B i j)).toNat (if ρ j < ρ i then 1 else 0)

/-- The graded quiver `(Q, d_ρ)` with the descent grading. -/
def descentQuiver (B : Mat n) (hB : IsSkew B) (ρ : Fin n → ℤ) : GradedQuiver n where
  B := B
  skew := hB
  deg := descentDeg B ρ
  card_deg i j := by
    simp only [descentDeg, Multiset.card_replicate]
    rw [Int.toNat_of_nonneg (show 0 ≤ pos (B i j) from le_max_right _ _)]

lemma arrowPoly_descent (B : Mat n) (ρ : Fin n → ℤ) (i j : Fin n) :
    arrowPoly (descentDeg B ρ) i j = ((pos (B i j) : ℤ) : Λ) * T (if ρ j < ρ i then 1 else 0) := by
  rw [arrowPoly_of_const (c := if ρ j < ρ i then 1 else 0)]
  · simp only [descentDeg, Multiset.card_replicate]
    rw [show (((pos (B i j)).toNat : ℕ) : Λ) = ((pos (B i j) : ℤ) : Λ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ pos (B i j) from le_max_right _ _)]]
  · intro r hr; exact Multiset.eq_of_mem_replicate hr

lemma pos_sub_pos_neg_cast (x : ℤ) : ((pos x : ℤ) : Λ) - ((pos (-x) : ℤ) : Λ) = (x : Λ) := by
  rw [← Int.cast_sub, pos_sub_pos_neg]

/-- **Descent gradings give companions** (EULER-NOTE Prop. 6.1): for every skew `B` and injective `ρ`,
`E(Q, d_ρ) = Uᵀ - t U` with `U` the unipotent companion of `(Q, ρ)`. -/
theorem euler_descent (B : Mat n) (hB : IsSkew B) {ρ : Fin n → ℤ} (hρ : Function.Injective ρ) :
    (descentQuiver B hB ρ).euler = (castMat (companionBy B ρ))ᵀ - (T 1 : Λ) • castMat (companionBy B ρ) := by
  refine Matrix.ext fun i j => ?_
  simp only [GradedQuiver.euler, descentQuiver, gEuler, eulerMat_apply, arrowPoly_descent, sub_apply,
    transpose_apply, smul_apply, castMat_apply, companionBy, smul_eq_mul, map_mul, map_intCast, invert_T]
  by_cases hij : i = j
  · subst hij
    have h0 : B i i = 0 := by have := hB i i; omega
    simp [h0, pos]
  · have hji : j ≠ i := Ne.symm hij
    have hne : ρ i ≠ ρ j := fun h => hij (hρ h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : ¬ ρ j < ρ i := not_lt.mpr hlt.le
      simp only [hij, hji, if_false, hlt, h1, if_true, T_zero, neg_zero, mul_one, Int.cast_neg,
        Int.cast_zero, zero_sub]
      rw [hB i j]
      have := pos_sub_pos_neg_cast (B i j)
      linear_combination (T 1) * this
    · have h1 : ¬ ρ i < ρ j := not_lt.mpr hlt.le
      simp only [hij, hji, if_false, hlt, h1, if_true, T_zero, mul_one, Int.cast_neg,
        Int.cast_zero, zero_sub, mul_zero, sub_zero]
      rw [hB i j]
      have hT := T_one_mul_T_neg_one
      have := pos_sub_pos_neg_cast (B i j)
      simp only [Int.cast_neg, neg_neg]
      linear_combination this + ((pos (B i j) : ℤ) : Λ) * hT

lemma companionBy_id (B : Mat n) : companionBy B (fun i => (i : ℤ)) = companion B := by
  funext i j
  simp only [companionBy, companion, Nat.cast_lt, Fin.val_fin_lt]

/-- **[C, Lemma 3.19] (comparison with Fomin–Neville).** Let `G` be a graded quiver whose arrows all go from
smaller to larger labels (`UpperLabelled G.B`; e.g. a tree quiver with a topological order) and whose grading is
zero. Then Casals' graded Euler matrix is `E = Uᵀ - t U` with `U = companion G.B` the unipotent companion
[FN, Def. 4.2]. (Casals states it for trees; the identity holds for every such `G`.) -/
theorem casals_FN_comparison (G : GradedQuiver n) (hup : UpperLabelled G.B)
    (hd : ∀ i j, ∀ r ∈ G.deg i j, r = 0) :
    G.euler = (castMat (companion G.B))ᵀ - (T 1 : Λ) • castMat (companion G.B) := by
  have hdeg : G.deg = descentDeg G.B (fun i => (i : ℤ)) := by
    funext i j
    simp only [descentDeg]
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun r hr => ?_⟩
    · have := G.card_deg i j
      rw [← this]; simp
    · rw [hd i j r hr]
      by_cases hlt : (j : ℤ) < (i : ℤ)
      · -- an arrow `i → j` with `j < i` cannot exist
        exfalso
        have hji : j < i := by exact_mod_cast hlt
        have h1 := hup j i hji
        have h2 := G.card_deg i j
        have hpos : pos (G.B i j) = 0 := by
          have := G.skew j i; simp only [pos]; omega
        rw [hpos] at h2
        have : (G.deg i j).card = 0 := by exact_mod_cast h2
        rw [Multiset.card_eq_zero.mp this] at hr
        simp at hr
      · simp [hlt]
  have hG : G = descentQuiver G.B G.skew (fun i => (i : ℤ)) := by
    cases G; simp only [descentQuiver, GradedQuiver.mk.injEq, true_and]; exact hdeg
  rw [hG, euler_descent _ _ (fun a b h => Fin.ext (by exact_mod_cast h)), companionBy_id]
  rfl

/-- **[C, Lemma 3.19], determinant form:** `det E = (-1)ⁿ Δ^{FN}(t)` with `Δ^{FN}(t) = det(t U - Uᵀ)`
[FN, Def. 8.1]. -/
theorem casals_FN_comparison_det (G : GradedQuiver n) (hup : UpperLabelled G.B)
    (hd : ∀ i j, ∀ r ∈ G.deg i j, r = 0) :
    G.euler.det = (-1) ^ n * ((T 1 : Λ) • castMat (companion G.B) - (castMat (companion G.B))ᵀ).det := by
  rw [casals_FN_comparison G hup hd, ← neg_sub, det_neg, Fintype.card_fin]

/-! ### Specialization `t = 1` -/

/-- Evaluation `t ↦ 1`, `Λ → ℤ`. -/
noncomputable def ev1 : Λ →+* ℤ := eval₂ (RingHom.id ℤ) 1

@[simp] lemma ev1_T (m : ℤ) : ev1 (T m) = 1 := by simp [ev1]

lemma ev1_invert (f : Λ) : ev1 (invert f) = ev1 f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T m a => simp [ev1]

lemma ev1_arrowPoly (D : GArrows n) (i j : Fin n) : ev1 (arrowPoly D i j) = (D i j).card := by
  rw [arrowPoly_apply, map_multiset_sum, Multiset.map_map]
  simp

/-- **`E(1) = B`**: the ungraded Euler pairing is the exchange matrix ([C, after Prop. 3.6]). -/
theorem euler_eval_one (G : GradedQuiver n) : G.euler.map ev1 = G.B := by
  refine Matrix.ext fun i j => ?_
  simp only [map_apply, GradedQuiver.euler, gEuler, eulerMat_apply, map_add, map_sub, map_mul,
    ev1_invert, ev1_arrowPoly, ev1_T, one_mul]
  rw [B_eq_card_sub]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- **At `t = 1` the congruence matrix is Tang's `Fmat`**, so Theorem A at `t = 1` is `μ_k B = Fᵀ B F`. -/
theorem mutMat_eval_one (G : GradedQuiver n) (k : Fin n) :
    (mutMat k (arrowPoly G.deg)).map ev1 = Tang.Fmat k G.B := by
  refine Matrix.ext fun i j => ?_
  simp only [map_apply, mutMat, rowMat_apply, Tang.Fmat, Tang.rowE, Matrix.add_apply, one_apply]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp only [if_true, hj, if_false, ev1_invert, ev1_arrowPoly, zero_add, Ne.symm hj]
      rw [G.card_deg]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hij]

end QuiverMutation.FPST
