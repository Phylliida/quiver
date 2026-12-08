import QuiverMutation.UnitPSD

/-!
# Positive definite integer forms have finitely many vectors of bounded norm (CKFin)

`finite_of_posDefOn`: let `A` be a symmetric integer matrix that is positive definite on the integer
vectors supported in `D`. Then for every `N` only finitely many such vectors `x` have `xᵀAx ≤ N`.

Proof by Lagrange's reduction, over `ℤ`: for `k ∈ D` with `a = A_kk > 0` and `x = x' + t e_k`
(`x'_k = 0`), `a · xᵀAx = (a t + ℓ(x'))² + x'ᵀA''x'` with `ℓ(x') = (Ax')_k` and
`A'' = a A − (A e_k)(A e_k)ᵀ`, which is again positive definite on `D ∖ {k}`.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- `x` vanishes outside `D`. -/
def SuppIn (D : Finset (Fin n)) (x : Vec n) : Prop := ∀ i, i ∉ D → x i = 0

/-- The reduced matrix `a A − (A e_k)(A e_k)ᵀ`. -/
def redMat (A : Mat n) (k : Fin n) : Mat n := fun i j => A k k * A i j - A k i * A k j

lemma bil_simple_simple' (A : Mat n) (k : Fin n) : bil A (simple k) (simple k) = A k k := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- `ℓ(x) = (A x)_k`. -/
def lin (A : Mat n) (k : Fin n) (x : Vec n) : ℤ := ∑ j, A k j * x j

/-- The completed square. -/
lemma red_identity {A : Mat n} (hA : ∀ i j, A i j = A j i) (k : Fin n) {x' : Vec n} (hx' : x' k = 0)
    (t : ℤ) :
    A k k * bil A (x' + t • simple k) (x' + t • simple k) =
      (A k k * t + lin A k x') ^ 2 + bil (redMat A k) x' x' := by
  have hsum : ∀ y : Vec n, bil A y y = ∑ i, ∑ j, y i * A i j * y j := fun y => bil_eq_sum A y y
  rw [hsum, bil_eq_sum (redMat A k)]
  simp only [redMat, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
  have e1 : ∀ i j : Fin n, (x' i + t * (if i = k then 1 else 0)) * A i j * (x' j + t * (if j = k then 1 else 0))
      = x' i * A i j * x' j + t * ((if i = k then 1 else 0) * A i j * x' j) +
        t * (x' i * A i j * (if j = k then 1 else 0)) +
        t * t * ((if i = k then 1 else 0) * A i j * (if j = k then 1 else 0)) := by
    intro i j; ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have hs : ∑ i, x' i * A i k = ∑ j, A k j * x' j := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hA i k]; ring
  rw [hs]
  have hs2 : (∑ i, ∑ j, if i = k then A i j * x' j else 0) = ∑ j, A k j * x' j := by
    rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (by simp)]
    simp
  rw [hs2]
  have e2 : ∀ i j : Fin n, x' i * (A k k * A i j - A k i * A k j) * x' j =
      A k k * (x' i * A i j * x' j) - (A k i * x' i) * (A k j * x' j) := by intro i j; ring
  simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Positive definite forms have finitely many vectors of bounded norm.** -/
theorem finite_of_posDefOn (D : Finset (Fin n)) :
    ∀ (A : Mat n), (∀ i j, A i j = A j i) →
      (∀ x : Vec n, SuppIn D x → x ≠ 0 → 0 < bil A x x) →
      ∀ N : ℤ, {x : Vec n | SuppIn D x ∧ bil A x x ≤ N}.Finite := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro A _ _ N
    refine (Set.finite_singleton (0 : Vec n)).subset ?_
    rintro x ⟨hx, -⟩
    simp only [Set.mem_singleton_iff]
    funext i; exact hx i (Finset.notMem_empty i)
  | @insert k D' hk ih =>
    intro A hA hpd N
    have ha : 0 < A k k := by
      have := hpd (simple k) (fun i hi => by
        simp only [simple, Pi.single_apply]
        rw [if_neg]; rintro rfl; exact hi (Finset.mem_insert_self _ _))
        (fun h => by have := congrFun h k; simp [simple] at this)
      rwa [bil_simple_simple'] at this
    set a := A k k with ha_def
    -- the reduced form is positive definite on `D'`
    have hred_symm : ∀ i j, redMat A k i j = redMat A k j i := by
      intro i j; simp only [redMat]; rw [hA i j]; ring
    have hred_pd : ∀ x' : Vec n, SuppIn D' x' → x' ≠ 0 → 0 < bil (redMat A k) x' x' := by
      intro x' hx' hne
      have hx'k : x' k = 0 := hx' k hk
      set z : Vec n := a • x' with hz
      have hzk : z k = 0 := by simp [hz, hx'k]
      have hlin : lin A k z = a * lin A k x' := by
        simp only [lin, hz, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hbil : bil (redMat A k) z z = a * a * bil (redMat A k) x' x' := by
        simp only [hz, bil, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hid := red_identity hA k hzk (-lin A k x')
      rw [hlin, hbil] at hid
      have hsq : a * -lin A k x' + a * lin A k x' = 0 := by ring
      rw [hsq] at hid
      set y : Vec n := z + (-lin A k x') • simple k
      have hy : SuppIn (insert k D') y := by
        intro i hi
        have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        have hiD : i ∉ D' := fun h => hi (Finset.mem_insert_of_mem h)
        simp [y, hz, hx' i hiD, simple, Pi.single_apply, hik]
      have hy0 : y ≠ 0 := by
        intro h
        apply hne
        funext i
        by_cases hik : i = k
        · rw [hik, hx'k]; rfl
        · have := congrFun h i
          simp only [y, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply,
            hik, if_false, mul_zero, add_zero, Pi.zero_apply] at this
          rcases mul_eq_zero.1 this with h1 | h1
          · exact absurd h1 ha.ne'
          · exact h1
      have hpos := hpd y hy hy0
      have : 0 < a * bil A y y := mul_pos ha hpos
      rw [hid] at this
      have h2 : (0 : ℤ) < a * a := mul_pos ha ha
      nlinarith
    -- finiteness
    have hS'' := ih (redMat A k) hred_symm hred_pd (a * N)
    set S'' := {x : Vec n | SuppIn D' x ∧ bil (redMat A k) x x ≤ a * N}
    set M : Vec n → ℤ := fun x' => a * N + |lin A k x'|
    have hfin : (⋃ x' ∈ S'', (fun t : ℤ => Function.update x' k t) '' Set.Icc (-M x') (M x')).Finite :=
      hS''.biUnion fun x' _ => (Set.finite_Icc _ _).image _
    refine hfin.subset ?_
    rintro x ⟨hx, hN⟩
    set x' := Function.update x k 0
    have hx'k : x' k = 0 := by simp [x']
    have hdec : x = x' + x k • simple k := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [x', simple]
      · simp [x', simple, Pi.single_apply, hik]
    have hid := red_identity hA k hx'k (x k)
    rw [← hdec] at hid
    have hsq := sq_nonneg (a * x k + lin A k x')
    have hq'' : bil (redMat A k) x' x' ≤ a * N := by nlinarith
    have hx'S : x' ∈ S'' := by
      refine ⟨fun i hi => ?_, hq''⟩
      by_cases hik : i = k
      · rw [hik, hx'k]
      · simp only [x', Function.update_of_ne hik]
        exact hx i (fun h => by rcases Finset.mem_insert.1 h with h | h; exact hik h; exact hi h)
    have hq''0 : 0 ≤ bil (redMat A k) x' x' := by
      by_cases h0 : x' = 0
      · rw [h0]; simp [bil]
      · exact (hred_pd x' hx'S.1 h0).le
    have hbound : |a * x k + lin A k x'| ≤ a * N := by
      have h1 : (a * x k + lin A k x') ^ 2 ≤ a * N := by nlinarith
      have h2 : |a * x k + lin A k x'| ≤ (a * x k + lin A k x') ^ 2 := by
        have := Int.le_self_sq (|a * x k + lin A k x'|)
        rwa [sq_abs] at this
      exact h2.trans h1
    have hxk : |x k| ≤ M x' := by
      have h1 : |a * x k| ≤ a * N + |lin A k x'| := by
        have := abs_sub (a * x k + lin A k x') (lin A k x')
        simp only [add_sub_cancel_right] at this
        linarith
      have h2 : |x k| ≤ |a * x k| := by
        rw [abs_mul, abs_of_pos ha]; nlinarith [abs_nonneg (x k)]
      exact h2.trans h1
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    refine ⟨x', hx'S, x k, ⟨by linarith [neg_abs_le (x k)], (le_abs_self _).trans hxk⟩, ?_⟩
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [x', Function.update_of_ne hik]

end CKFin

end QuiverMutation
