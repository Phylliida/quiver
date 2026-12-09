import QuiverMutation.SpecBounds.Hadamard

/-!
# Vandermonde determinants: block splitting, Hadamard bound, integrality

* `det_vandermonde_append`: `V(a ++ b) = V(a) V(b) ∏_{i,j} (b_j − a_i)`.
* `norm_sq_det_vandermonde`: `|V(v)|² = ∏_i ∏_{j ≠ i} |v_i − v_j|`.
* `norm_sq_det_vandermonde_le`: `|V(v)|² ≤ ∏_i N · max(1,|v_i|)^{2(N−1)}` (Hadamard on rows).
* `one_le_norm_det_vandermonde`: if a monic integer polynomial `P` is `∏ (X − a_i)` over `ℂ` with distinct
  `a_i`, then `|V(a)| ≥ 1` (`|V(a)|² = |Res(P, P')|`, a nonzero integer).
* `prod_eval_eq_resultant`: `∏_i H(a_i)` is the integer `Res(P, H)`.
-/

namespace SpecBounds

open Matrix Polynomial

lemma prod_Ioi_eq {n : ℕ} (i : Fin n) (f : Fin n → ℂ) :
    ∏ j ∈ Finset.Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.prod_filter]; congr 1; ext j; simp

theorem det_vandermonde_append {d : ℕ} (a b : Fin d → ℂ) :
    (vandermonde (Fin.append a b)).det =
      (vandermonde a).det * (vandermonde b).det * ∏ i, ∏ j, (b j - a i) := by
  simp only [det_vandermonde, prod_Ioi_eq]
  rw [Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have h1 : ∀ i j : Fin d, (Fin.castAdd d i < Fin.castAdd d j ↔ i < j) := fun i j => by
    rw [Fin.lt_def, Fin.lt_def]; simp
  have h2 : ∀ i j : Fin d, Fin.castAdd d i < Fin.natAdd d j := fun i j => by
    rw [Fin.lt_def]; simp; omega
  have h3 : ∀ i j : Fin d, ¬ Fin.natAdd d i < Fin.castAdd d j := fun i j => by
    rw [Fin.lt_def]; simp; omega
  have h4 : ∀ i j : Fin d, (Fin.natAdd d i < Fin.natAdd d j ↔ i < j) := fun i j => by
    rw [Fin.lt_def, Fin.lt_def]; simp
  simp only [h1, h2, h3, h4, if_true, if_false, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  ring

lemma norm_det_vandermonde {N : ℕ} (v : Fin N → ℂ) :
    ‖(vandermonde v).det‖ = ∏ i, ∏ j, if i < j then ‖v j - v i‖ else 1 := by
  rw [det_vandermonde, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_filter]; congr 1; ext j; simp

theorem norm_sq_det_vandermonde {N : ℕ} (v : Fin N → ℂ) :
    ‖(vandermonde v).det‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖v i - v j‖ := by
  rw [sq, norm_det_vandermonde]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  rw [show Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) by ext; simp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos (ne_of_gt h), mul_one, norm_sub_rev]
  · simp
  · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos (ne_of_lt h), one_mul]

theorem norm_sq_det_vandermonde_le {N : ℕ} (v : Fin N → ℂ) :
    ‖(vandermonde v).det‖ ^ 2 ≤ ∏ i, (N * max 1 ‖v i‖ ^ (2 * (N - 1))) := by
  refine (hadamard_rows _).trans (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_)
  calc ∑ j : Fin N, ‖vandermonde v i j‖ ^ 2 ≤ ∑ _j : Fin N, max 1 ‖v i‖ ^ (2 * (N - 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [vandermonde_apply, norm_pow, ← pow_mul, mul_comm]
        calc ‖v i‖ ^ (2 * (j : ℕ)) ≤ (max 1 ‖v i‖) ^ (2 * (j : ℕ)) :=
              pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
          _ ≤ max 1 ‖v i‖ ^ (2 * (N - 1)) :=
              pow_le_pow_right₀ (le_max_left _ _) (by have := j.isLt; omega)
    _ = N * max 1 ‖v i‖ ^ (2 * (N - 1)) := by simp

/-- `P = ∏ (X − a_i)` over `ℂ`. -/
def IsRootFamily {e : ℕ} (P : ℤ[X]) (a : Fin e → ℂ) : Prop :=
  P.map (Int.castRingHom ℂ) = ∏ i, (X - C (a i))

lemma roots_of_family {e : ℕ} {P : ℤ[X]} {a : Fin e → ℂ} (h : IsRootFamily P a) :
    (P.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map a := by
  rw [h, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => X - C (a i)) = ((Finset.univ.val.map a).map fun x => X - C x) := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

/-- `∏_i H(a_i) = Res(P, H)` for monic `P = ∏ (X − a_i)`. -/
theorem prod_eval_eq_resultant {e : ℕ} {P : ℤ[X]} (hP : P.Monic) {a : Fin e → ℂ}
    (h : IsRootFamily P a) (H : ℤ[X]) :
    ∏ i, (H.map (Int.castRingHom ℂ)).eval (a i) =
      ((resultant P H P.natDegree H.natDegree : ℤ) : ℂ) := by
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have := resultant_eq_prod_eval (P.map (Int.castRingHom ℂ)) (H.map (Int.castRingHom ℂ)) H.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [hdeg, resultant_map_map, (hP.map _).leadingCoeff, one_pow, one_mul, roots_of_family h,
    Multiset.map_map] at this
  rw [eq_intCast (Int.castRingHom ℂ)] at this
  rw [this, Finset.prod_eq_multiset_prod]; rfl

/-- The product of `H(a_i)` is an integer: if nonzero, its norm is `≥ 1`. -/
theorem one_le_norm_prod_eval {e : ℕ} {P : ℤ[X]} (hP : P.Monic) {a : Fin e → ℂ}
    (h : IsRootFamily P a) (H : ℤ[X]) (hne : ∏ i, (H.map (Int.castRingHom ℂ)).eval (a i) ≠ 0) :
    1 ≤ ‖∏ i, (H.map (Int.castRingHom ℂ)).eval (a i)‖ := by
  rw [prod_eval_eq_resultant hP h H] at hne ⊢
  have hz : resultant P H P.natDegree H.natDegree ≠ 0 := by exact_mod_cast hne
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

theorem one_le_norm_det_vandermonde {e : ℕ} {P : ℤ[X]} (hP : P.Monic) {a : Fin e → ℂ}
    (ha : Function.Injective a) (h : IsRootFamily P a) : 1 ≤ ‖(vandermonde a).det‖ := by
  classical
  have hder : ∀ i, ((derivative P).map (Int.castRingHom ℂ)).eval (a i) =
      ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
    intro i
    rw [← derivative_map, h, Finset.prod_eq_multiset_prod]
    have : (Finset.univ.val.map fun i => X - C (a i)) = ((Finset.univ.val.map a).map fun x => X - C x) := by
      rw [Multiset.map_map]; rfl
    rw [this, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))]
    rw [← Multiset.map_erase a ha, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hprod : ∏ i, ((derivative P).map (Int.castRingHom ℂ)).eval (a i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [hder, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm)
  have h1 := one_le_norm_prod_eval hP h (derivative P) hprod
  have h2 : ‖∏ i, ((derivative P).map (Int.castRingHom ℂ)).eval (a i)‖ = ‖(vandermonde a).det‖ ^ 2 := by
    rw [norm_sq_det_vandermonde, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hder, norm_prod]
  rw [h2] at h1
  nlinarith [norm_nonneg (vandermonde a).det]

end SpecBounds
