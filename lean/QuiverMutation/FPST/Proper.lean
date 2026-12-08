import QuiverMutation.FPST.Companion

/-!
# Proper mutations: Theorem A specializes to the Fomin–Neville companion congruence

Notes: `docs/formalization-survey/fpst/EULER-NOTE.md` §6, Proposition 6.2.

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

Let `ρ` be a linear order (an injective height function) and `k` a vertex that is *proper* for `ρ`
([FN, Def. 5.2, Rem. 5.5]): every arrow into `k` comes from below, every arrow out of `k` goes up. Let `ρ'` be `ρ`
with `k` moved to the end (cyclically the same as FN's "k first").

* `isGradedMutL_descent`: the left graded mutation of the descent grading `d_ρ` at `k` (deleting the 2-cycles in
  balanced pairs) is the descent grading `d_{ρ'}` of `μ_k B`; in particular graded mutations exist here.
* `mutMat_descent`: the congruence matrix of Theorem A is then constant: it is Tang's `Fmat k B`.
* **`proper_companion_congr`** ([FN, Thm 7.1], one proper mutation, linear-order form): the unipotent companions
  satisfy `U_{ρ'}(μ_k B) = Fᵀ U_ρ(B) F` with `F = Fmat k B`. It is derived from Theorem A
  (`IsGradedMutL.euler_eq`) and `E = Uᵀ - t U` (`euler_descent`) by evaluating at `t = 1` and `t = -1`.
-/

namespace QuiverMutation.FPST

open Matrix LaurentPolynomial QuiverMutation

variable {n : ℕ}

/-- `k` is proper for the linear order `ρ` [FN, Def. 5.2, Rem. 5.5]: `ρ i < ρ k` for every arrow `i → k` and
`ρ k < ρ j` for every arrow `k → j`. -/
def IsProperAt (B : Mat n) (ρ : Fin n → ℤ) (k : Fin n) : Prop :=
  (∀ i, 0 < B i k → ρ i < ρ k) ∧ (∀ j, 0 < B k j → ρ k < ρ j)

/-- The order `ρ` with `k` moved to the end. -/
def moveLast (ρ : Fin n → ℤ) (k : Fin n) : Fin n → ℤ := Function.update ρ k (1 + ∑ i, |ρ i|)

lemma moveLast_of_ne (ρ : Fin n → ℤ) {k i : Fin n} (hi : i ≠ k) : moveLast ρ k i = ρ i := by
  simp [moveLast, hi]

lemma moveLast_lt (ρ : Fin n → ℤ) {k i : Fin n} (hi : i ≠ k) : moveLast ρ k i < moveLast ρ k k := by
  rw [moveLast_of_ne ρ hi]
  simp only [moveLast, Function.update_self]
  have h1 : ρ i ≤ |ρ i| := le_abs_self _
  have h2 : |ρ i| ≤ ∑ j, |ρ j| :=
    Finset.single_le_sum (f := fun j => |ρ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

lemma moveLast_injective {ρ : Fin n → ℤ} (hρ : Function.Injective ρ) (k : Fin n) :
    Function.Injective (moveLast ρ k) := by
  intro a b h
  by_cases ha : a = k
  · by_cases hb : b = k
    · rw [ha, hb]
    · exfalso; subst ha; have := moveLast_lt ρ hb; omega
  · by_cases hb : b = k
    · exfalso; subst hb; have := moveLast_lt ρ ha; omega
    · rw [moveLast_of_ne ρ ha, moveLast_of_ne ρ hb] at h; exact hρ h

/-! ### Multiset bookkeeping -/

lemma replicate_product_replicate (a b : ℕ) (x y : ℤ) :
    Multiset.replicate a x ×ˢ Multiset.replicate b y = Multiset.replicate (a * b) (x, y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Multiset.replicate_succ, Multiset.cons_product, ih, Multiset.map_replicate, add_mul, one_mul,
      add_comm (a * b), Multiset.replicate_add]

lemma replicate_congr' {a b : ℕ} {x y : ℤ} (hab : a = b) (hxy : a ≠ 0 → x = y) :
    Multiset.replicate a x = Multiset.replicate b y := by
  subst hab
  by_cases ha : a = 0
  · subst ha; rfl
  · rw [hxy ha]

/-- `[b]₊` as a natural number. -/
def posN (x : ℤ) : ℕ := (pos x).toNat

lemma posN_cast (x : ℤ) : (posN x : ℤ) = pos x := Int.toNat_of_nonneg (le_max_right _ _)

lemma posN_ne_zero {x : ℤ} (h : posN x ≠ 0) : 0 < x := by
  have := posN_cast x
  simp only [pos] at this
  omega

lemma posN_mul_posN_neg (x y : ℤ) (h : y = -x) : posN x * posN y = 0 := by
  rcases le_or_gt x 0 with hx | hx
  · have : posN x = 0 := by
      have := posN_cast x; simp only [pos] at this; omega
    simp [this]
  · have : posN y = 0 := by
      have := posN_cast y; simp only [pos] at this; omega
    simp [this]

lemma descentDeg_eq (B : Mat n) (ρ : Fin n → ℤ) (i j : Fin n) :
    descentDeg B ρ i j = Multiset.replicate (posN (B i j)) (if ρ j < ρ i then 1 else 0) := rfl

/-- The number of arrows `i → j` after pre-mutation at `k` (for `i, j ≠ k`). -/
def preCount (B : Mat n) (k i j : Fin n) : ℕ := posN (B i j) + posN (B i k) * posN (B k j)

lemma mutate_eq_preCount (B : Mat n) (hB : IsSkew B) {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    mutate k B i j = (preCount B k i j : ℤ) - preCount B k j i := by
  simp only [mutate, hi, hj, or_self, if_false, preCount]
  push_cast
  simp only [posN_cast]
  rw [hB i j, hB k i, hB j k]
  simp only [neg_neg]
  have := pos_sub_pos_neg (B i j)
  linarith

lemma posN_mutate (B : Mat n) (hB : IsSkew B) {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    posN (mutate k B i j) = preCount B k i j - preCount B k j i := by
  rw [mutate_eq_preCount B hB hi hj]
  simp only [posN, pos]
  omega

/-! ### The graded mutation of a descent grading at a proper vertex -/

/-- The deleted pairs: between `i, j ≠ k` with `ρ i < ρ j`, `min(p, q)` pairs of degrees `(0, 1)`. -/
def properPairs (B : Mat n) (ρ : Fin n → ℤ) (k : Fin n) : GArrows n := fun i j =>
  if i ≠ k ∧ j ≠ k ∧ ρ i < ρ j then Multiset.replicate (min (preCount B k i j) (preCount B k j i)) 0
  else 0

/-- **Existence of the graded mutation (EULER-NOTE Prop. 6.2(1)).** At a proper vertex, the left graded mutation of
the descent grading `d_ρ` is the descent grading `d_{ρ'}` of `μ_k B`, `ρ'` = `ρ` with `k` moved last. -/
theorem isGradedMutL_descent {B : Mat n} (hB : IsSkew B) {ρ : Fin n → ℤ} (hρ : Function.Injective ρ)
    {k : Fin n} (hk : IsProperAt B ρ k) :
    IsGradedMutL k (descentQuiver B hB ρ) (descentQuiver (mutate k B) (mutate_isSkew hB) (moveLast ρ k)) := by
  refine ⟨properPairs B ρ k, fun i j => ?_⟩
  simp only [descentQuiver, preMutDegL, pairsDeg, properPairs]
  by_cases hi : i = k
  · -- row `k`: the arrows `a*`, no deletions
    subst hi
    simp only [if_true, ne_eq, not_true_eq_false, false_and, and_false, if_false, Multiset.map_zero,
      add_zero, descentDeg_eq, Multiset.map_replicate, mutate_apply_k_left]
    apply replicate_congr' (by rw [hB i j])
    intro h
    have hji : j ≠ i := by
      rintro rfl; have := posN_ne_zero h; have := hB j j; omega
    have hlt := hk.1 j (posN_ne_zero h)
    rw [if_neg (not_lt.mpr hlt.le), if_pos (moveLast_lt ρ hji)]
    norm_num
  · by_cases hj : j = k
    · -- column `k`: the arrows `b*`, no deletions
      subst hj
      simp only [hi, if_false, if_true, ne_eq, not_true_eq_false, and_false, false_and, if_false,
        Multiset.map_zero, add_zero, descentDeg_eq, Multiset.map_replicate, mutate_apply_k_right]
      apply replicate_congr' (by rw [hB j i, neg_neg])
      intro h
      have hlt := hk.2 i (posN_ne_zero h)
      rw [if_neg (not_lt.mpr hlt.le), if_neg (not_lt.mpr (moveLast_lt ρ hi).le)]
      norm_num
    · simp only [hi, hj, if_false, descentDeg_eq, replicate_product_replicate, Multiset.map_replicate,
        moveLast_of_ne ρ hi, moveLast_of_ne ρ hj, posN_mutate B hB hi hj, ne_eq, not_false_eq_true,
        true_and]
      -- merge the composites with the old arrows
      have hmerge : Multiset.replicate (posN (B i j)) (if ρ j < ρ i then (1 : ℤ) else 0) +
          Multiset.replicate (posN (B i k) * posN (B k j))
            ((if ρ k < ρ i then (1 : ℤ) else 0) + if ρ j < ρ k then 1 else 0) =
          Multiset.replicate (preCount B k i j) (if ρ j < ρ i then 1 else 0) := by
        rw [preCount, Multiset.replicate_add]
        congr 1
        apply replicate_congr' rfl
        intro h
        have h1 : 0 < B i k := posN_ne_zero (left_ne_zero_of_mul h)
        have h2 : 0 < B k j := posN_ne_zero (right_ne_zero_of_mul h)
        have l1 := hk.1 i h1
        have l2 := hk.2 j h2
        rw [if_neg (not_lt.mpr l1.le), if_neg (not_lt.mpr l2.le),
          if_neg (not_lt.mpr (l1.trans l2).le)]
        norm_num
      rw [hmerge]
      by_cases hij : i = j
      · subst hij
        have h0 : preCount B k i i = 0 := by
          simp only [preCount]
          have := hB i i
          rw [show B i i = 0 by omega, posN_mul_posN_neg _ _ (hB i k)]
          rfl
        simp [h0]
      · have hne : ρ i ≠ ρ j := fun h => hij (hρ h)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), if_neg (not_lt.mpr hlt.le), Multiset.map_zero,
            add_zero, ← Multiset.replicate_add]
          congr 1
          omega
        · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, if_pos hlt, Multiset.map_replicate, zero_add,
            sub_zero, ← Multiset.replicate_add]
          congr 1
          omega

/-- **The congruence matrix is constant (EULER-NOTE Prop. 6.2(2)):** for the descent grading at a proper vertex,
`mutMat k A = Fmat k B` (cast to `Λ`). -/
theorem mutMat_descent {B : Mat n} {ρ : Fin n → ℤ} {k : Fin n} (hk : IsProperAt B ρ k) :
    mutMat k (arrowPoly (descentDeg B ρ)) = castMat (Tang.Fmat k B) := by
  refine Matrix.ext fun i j => ?_
  simp only [mutMat, rowMat_apply, castMat_apply, Tang.Fmat, Tang.rowE, Matrix.add_apply, one_apply]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp only [if_true, hj, if_false, zero_add, Ne.symm hj, arrowPoly_descent, map_mul, map_intCast,
        invert_T]
      by_cases hp : 0 < B i j
      · rw [if_neg (not_lt.mpr (hk.2 j hp).le)]; simp
      · have : pos (B i j) = 0 := by simp only [pos]; omega
        simp [this]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hij]

/-! ### Evaluation at `t = ±1` -/

/-- Evaluation `t ↦ x` for a unit `x ∈ ℤˣ`. -/
noncomputable def evAt (x : ℤˣ) : Λ →+* ℤ := eval₂ (RingHom.id ℤ) x

lemma castMat_map_evAt (U : Mat n) (x : ℤˣ) : (castMat U).map (evAt x) = U := by
  refine Matrix.ext fun i j => ?_; simp [castMat_apply]

lemma dagger_castMat (F : Mat n) : dagger (castMat F) = castMat Fᵀ := by
  refine Matrix.ext fun i j => ?_; simp [castMat_apply]

lemma companionE_map_evAt (U : Mat n) (x : ℤˣ) :
    ((castMat U)ᵀ - (T 1 : Λ) • castMat U).map (evAt x) = Uᵀ - (x : ℤ) • U := by
  refine Matrix.ext fun i j => ?_
  simp [castMat_apply, evAt, Matrix.smul_apply, -zsmul_eq_mul, mul_comm]

/-- **[FN, Thm 7.1] for one proper mutation, derived from Theorem A.** If `k` is proper for the linear order `ρ`,
then the unipotent companion of `μ_k B` for the order `ρ'` (`k` moved last) is `Fᵀ U F`, where `U` is the unipotent
companion of `B` for `ρ` and `F = Fmat k B` (Tang's matrix with `μ_k B = Fᵀ B F`). -/
theorem proper_companion_congr {B : Mat n} (hB : IsSkew B) {ρ : Fin n → ℤ} (hρ : Function.Injective ρ)
    {k : Fin n} (hk : IsProperAt B ρ k) :
    companionBy (mutate k B) (moveLast ρ k) =
      (Tang.Fmat k B)ᵀ * companionBy B ρ * Tang.Fmat k B := by
  have h := (isGradedMutL_descent hB hρ hk).euler_eq
  rw [euler_descent _ _ (moveLast_injective hρ k), euler_descent _ _ hρ] at h
  change _ = dagger (mutMat k (arrowPoly (descentDeg B ρ))) * _ * mutMat k (arrowPoly (descentDeg B ρ))
    at h
  rw [mutMat_descent hk, dagger_castMat] at h
  set U := companionBy B ρ
  set U' := companionBy (mutate k B) (moveLast ρ k)
  set F := Tang.Fmat k B
  have hx : ∀ x : ℤˣ, U'ᵀ - (x : ℤ) • U' = Fᵀ * (Uᵀ - (x : ℤ) • U) * F := by
    intro x
    have := congrArg (fun X => X.map (evAt x)) h
    simp only at this
    rw [companionE_map_evAt, Matrix.map_mul, Matrix.map_mul, castMat_map_evAt, castMat_map_evAt,
      companionE_map_evAt] at this
    exact this
  have h1 := hx 1
  have h2 := hx (-1)
  simp only [Units.val_one, Units.val_neg, one_smul, neg_smul, sub_neg_eq_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul] at h1 h2
  refine Matrix.ext fun i j => ?_
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [sub_apply, add_apply] at e1 e2
  linarith

end QuiverMutation.FPST
