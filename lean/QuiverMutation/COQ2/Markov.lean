import QuiverMutation.COQ.Congruence

/-!
# The Markov invariant ([FN, Def 8.1], [Ne, Def 3.19, Prop 3.21])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.

* `markov U = n - Trace(U^{-T} U)` [FN, Def 8.1, (8.3)]; `markov_eq_coeff`: it equals
  `n + (coefficient of t^{n-1} in Δ(t))` [Ne, Def 3.19].
* `markov_eq_sum`: with `N = I - U` (strictly upper triangular), `U⁻¹ = Σ_{k<n} N^k` and
  `M = Σ_{k=1}^{n-1} Σ_{a,b} N_{ab} (N^k)_{ab}` (the computation in the proof of [Ne, Prop 3.21]).
* `markov_ge_of_topological`: if all arrows go forward in the linear order, then `N ≥ 0` and
  `M_Q ≥ Σ_{v_i < v_j} b_{v_i v_j}^2 ≥ 0`.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

variable {n : ℕ}

/-- **[FN, Def 8.1]** The Markov invariant `M = n - Trace(U^{-T} U)` of a unipotent companion `U`. -/
noncomputable def markov (U : Mat n) : ℤ := (n : ℤ) - (cosquare U).trace

/-- [FN, (8.3)], [Ne, Def 3.19]: `M_Q = n + (coefficient of t^{n-1} in Δ_Q(t))`. -/
theorem markov_eq_coeff {U : Mat n} (hU : IsUnitri U) (hn : 0 < n) :
    markov U = n + (alexPoly U).coeff (n - 1) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [markov, ← alexPoly_eq_charpoly hU, trace_eq_neg_charpoly_coeff, Fintype.card_fin]
  ring

/-- Powers of a strictly upper triangular matrix. -/
lemma pow_strictUpper_apply {N : Mat n} (hN : ∀ a b, ¬ a < b → N a b = 0) (k : ℕ) (a b : Fin n)
    (h : ¬ a.val + k ≤ b.val) : (N ^ k) a b = 0 := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero, one_apply]
    rw [if_neg]; intro e; subst e; omega
  | succ k ih =>
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : a.val + k ≤ c.val
    · rw [hN c b (by rw [Fin.lt_def]; omega), mul_zero]
    · rw [ih c hc, zero_mul]

lemma pow_strictUpper_eq_zero {N : Mat n} (hN : ∀ a b, ¬ a < b → N a b = 0) : N ^ n = 0 := by
  ext a b
  rw [pow_strictUpper_apply hN n a b (by have := b.isLt; omega)]; rfl

lemma strictUpper_of_isUnitri {U : Mat n} (hU : IsUnitri U) :
    ∀ a b, ¬ a < b → (1 - U) a b = 0 := by
  intro a b h
  rcases lt_or_eq_of_le (not_lt.1 h) with h' | rfl
  · simp [sub_apply, one_apply, h'.ne', hU.lower a b h']
  · simp [sub_apply, hU.diag]

/-- `U⁻¹ = Σ_{k<n} N^k` for a unitriangular `U = I - N`. -/
lemma inv_isUnitri {U : Mat n} (hU : IsUnitri U) :
    U⁻¹ = ∑ k ∈ Finset.range n, (1 - U) ^ k := by
  apply Matrix.inv_eq_right_inv
  have h := mul_neg_geom_sum (1 - U) n
  rw [sub_sub_cancel, pow_strictUpper_eq_zero (strictUpper_of_isUnitri hU), sub_zero] at h
  exact h

lemma trace_cosquare {U : Mat n} : (cosquare U).trace = (Uᵀ * U⁻¹).trace := by
  rw [cosquare, trace_mul_comm, ← trace_transpose, transpose_mul, transpose_transpose,
    trace_mul_comm]

/-- The trace formula behind [Ne, Prop 3.21]: with `N = I - U`,
`M = Σ_{k=1}^{n-1} Σ_{a,b} N_{ab} (N^k)_{ab}`. -/
theorem markov_eq_sum {U : Mat n} (hU : IsUnitri U) :
    markov U = ∑ k ∈ Finset.Ico 1 n, ∑ a, ∑ b, (1 - U) a b * ((1 - U) ^ k) a b := by
  set N := 1 - U with hNdef
  have hN := strictUpper_of_isUnitri hU
  have hUN : U = 1 - N := by rw [hNdef, sub_sub_cancel]
  rw [markov, trace_cosquare, inv_isUnitri hU, Matrix.mul_sum, trace_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  have h0 : (Uᵀ * (1 - U) ^ 0).trace = (n : ℤ) := by
    rw [pow_zero, mul_one, trace_transpose, trace]
    simp [diag, hU.diag]
  have hk : ∀ k ∈ Finset.Ico 1 n, (Uᵀ * N ^ k).trace = -∑ a, ∑ b, N a b * (N ^ k) a b := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hUN, transpose_sub, transpose_one, sub_mul, one_mul, trace_sub]
    have : (N ^ k).trace = 0 := by
      unfold trace; refine Finset.sum_eq_zero fun a _ => ?_
      exact pow_strictUpper_apply hN k a a (by omega)
    rw [this, zero_sub]
    congr 1
    simp only [trace, diag, mul_apply, transpose_apply]
    rw [Finset.sum_comm]
  rw [h0, Finset.sum_congr rfl hk, Finset.sum_neg_distrib]
  ring

/-- If every arrow goes forward in the linear order `o` (a topological order of an acyclic quiver),
the strictly upper part `N = I - U` of the unipotent companion is entrywise nonnegative. -/
lemma companionAt_N_apply (B : Mat n) (o : Equiv.Perm (Fin n)) (a b : Fin n) :
    (1 - companionAt B o) a b = if a < b then B (o a) (o b) else 0 := by
  simp only [sub_apply, one_apply, companionAt, companion, relabel_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, if_false, zero_sub]
    split_ifs <;> simp

lemma N_nonneg_of_topological {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) (a b : Fin n) :
    0 ≤ (1 - companionAt B o) a b := by
  rw [companionAt_N_apply]
  split_ifs with hab
  · by_contra hneg
    have h := htop (o b) (o a) (by have := hB (o a) (o b); omega)
    simp only [opos, Equiv.symm_apply_apply] at h
    exact absurd (Fin.lt_def.1 hab) (by omega)
  · exact le_refl 0

lemma pow_nonneg_mat {N : Mat n} (hN : ∀ a b, 0 ≤ N a b) (k : ℕ) (a b : Fin n) : 0 ≤ (N ^ k) a b := by
  induction k generalizing b with
  | zero => simp only [pow_zero, one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih c) (hN c b)

/-- For a linear order in which all arrows go forward: `M_Q ≥ Σ_{v_i < v_j} b_{v_i v_j}^2`
(the `k = 1` term of `markov_eq_sum`; the other terms are nonnegative). -/
theorem markov_ge_of_topological {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) :
    ∑ a, ∑ b, (if a < b then B (o a) (o b) ^ 2 else 0) ≤ markov (companionAt B o) := by
  have hU : IsUnitri (companionAt B o) := companion_isUnitri _
  rw [markov_eq_sum hU]
  set N : Mat n := 1 - companionAt B o with hNdef
  have hN : ∀ a b, 0 ≤ N a b := N_nonneg_of_topological hB htop
  have hterm : ∀ k, 0 ≤ ∑ a, ∑ b, N a b * (N ^ k) a b :=
    fun k => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hN a b) (pow_nonneg_mat hN k a b)
  have hsq : ∑ a, ∑ b, (if a < b then B (o a) (o b) ^ 2 else 0) =
      ∑ a, ∑ b, N a b * (N ^ 1) a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pow_one, hNdef, companionAt_N_apply]
    split_ifs <;> ring
  rcases lt_or_ge 1 n with h1 | h1
  · rw [hsq, Finset.sum_eq_sum_Ico_succ_bot h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hterm k)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
    rw [if_neg]; intro hab; have := a.isLt; have := b.isLt; rw [Fin.lt_def] at hab; omega

end QuiverMutation.COQ2
