import QuiverMutation.Trace
import QuiverMutation.Liouville
import QuiverMutation.Spectral

/-!
# Lemma `sizes` (a) and Lemma `lower` (a) (writeup §6.5)

Let `β ≥ 0` bound the entries of `B`, `A = 1 + β` and `Λ = n Aⁿ`. For `U = U(B, id) = 1 - N`:
* `|(U⁻¹)_ij| ≤ β A^{j-i-1}` for `i < j` (from `U⁻¹ = 1 + N U⁻¹`);
* every entry of `c = -U⁻¹Uᵀ` has modulus at most `Aⁿ`, so its absolute row sums are at most `Λ`;
* every complex eigenvalue of `c` has modulus at most `Λ`;
* Lemma `lower`(a): if `ρ > 1` is an eigenvalue of `c`, then `ρ - 1 ≥ (Λ + 1)^{1-n}` (Liouville).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

section Inverse

variable {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
include hβ

lemma strictUpper_abs_le (i j : Fin n) : |strictUpper B i j| ≤ β := by
  unfold strictUpper; split_ifs
  · exact hβ i j
  · simp

omit hβ in
lemma companionInv_eq (B : Mat n) : companionInv B = 1 + strictUpper B * companionInv B := by
  have h1 : companion B * companionInv B = 1 := mul_eq_one_comm.1 (companionInv_mul B)
  rw [companion_eq_one_sub, sub_mul, Matrix.one_mul] at h1
  rw [← h1]; abel

omit hβ in
lemma companionInv_lower (B : Mat n) {i j : Fin n} (h : j < i) : companionInv B i j = 0 := by
  rw [companionInv, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => strictUpper_pow_eq_zero B k i j ?_
  rw [Fin.lt_def] at h; omega

/-- `|(U⁻¹)_ij| ≤ β A^{j-i-1}` for `i < j`. -/
theorem companionInv_abs_le {i j : Fin n} (h : i < j) :
    |companionInv B i j| ≤ β * (1 + β) ^ (j.val - i.val - 1) := by
  -- strong induction on `j - i`
  suffices H : ∀ d : ℕ, ∀ i : Fin n, j.val - i.val = d → i < j →
      |companionInv B i j| ≤ β * (1 + β) ^ (d - 1) from H _ i rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd hij
    rw [companionInv_eq, add_apply, one_apply_ne (ne_of_lt hij), zero_add, mul_apply]
    -- only `i < k ≤ j` contribute
    have hterm : ∀ k : Fin n, |strictUpper B i k * companionInv B k j| ≤
        if i < k ∧ k < j then (β : ℤ) * (β * (1 + β) ^ (j.val - k.val - 1))
        else if k = j then (β : ℤ) else 0 := by
      intro k
      rw [abs_mul]
      by_cases hik : i < k
      · by_cases hkj : k < j
        · rw [if_pos ⟨hik, hkj⟩]
          exact mul_le_mul (strictUpper_abs_le hβ i k)
            (ih (j.val - k.val) (by rw [Fin.lt_def] at hik hkj; omega) k rfl hkj)
            (abs_nonneg _) (by positivity)
        · rw [if_neg (fun h => hkj h.2)]
          by_cases hk : k = j
          · subst hk; rw [if_pos rfl, companionInv_diag, abs_one, mul_one]
            exact strictUpper_abs_le hβ i k
          · rw [if_neg hk, companionInv_lower B (lt_of_le_of_ne (not_lt.1 hkj) (Ne.symm hk)),
              abs_zero, mul_zero]
      · rw [if_neg (fun h => hik h.1)]
        have : strictUpper B i k = 0 := by simp [strictUpper, hik]
        rw [this, abs_zero, zero_mul]
        split_ifs <;> positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    -- evaluate the bound: `β (1 + β Σ_{t < d-1} Aᵗ) = β A^{d-1}`
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hj1 : (Finset.univ.filter fun k : Fin n => ¬ (i < k ∧ k < j)).filter (fun k => k = j) =
        {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨fun h => lt_irrefl _ h.2, rfl⟩
    rw [hj1, Finset.sum_singleton]
    -- the sum over `i < k < j`, reindexed by `t = j - k - 1`
    have hgeom : ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ k < j),
        (β : ℤ) * (β * (1 + β) ^ (j.val - k.val - 1)) = β * ((1 + β) ^ (d - 1) - 1) := by
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ k < j),
          (1 + (β : ℤ)) ^ (j.val - k.val - 1) = ∑ t ∈ Finset.range (d - 1), (1 + (β : ℤ)) ^ t := by
        refine Finset.sum_nbij' (fun k => j.val - k.val - 1)
          (fun t => ⟨j.val - 1 - t, by omega⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
          simp only [Finset.mem_range]; omega
        · intro t ht
          simp only [Finset.mem_range] at ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          rw [Fin.lt_def] at hij; omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
          ext; simp only; omega
        · intro t ht
          simp only [Finset.mem_range] at ht
          rw [Fin.lt_def] at hij; simp only; omega
      have hg : (β : ℤ) * ∑ t ∈ Finset.range (d - 1), (1 + (β : ℤ)) ^ t = (1 + β) ^ (d - 1) - 1 := by
        have := geom_sum_mul (1 + (β : ℤ)) (d - 1)
        rw [add_sub_cancel_left] at this; rw [mul_comm, this]
      rw [← hg, ← hsum, Finset.mul_sum, Finset.mul_sum]
    rw [hgeom]
    have hd1 : 1 ≤ (1 + (β : ℤ)) ^ (d - 1) :=
      one_le_pow₀ (by linarith [Int.natCast_nonneg β] : (1 : ℤ) ≤ 1 + β)
    nlinarith

/-- The absolute row sums of `U⁻¹` are at most `A^{n-1}`. -/
theorem companionInv_rowsum_le (i : Fin n) :
    ∑ k, |companionInv B i k| ≤ (1 + β) ^ (n - 1) := by
  have hrow : ∀ k : Fin n, |companionInv B i k| ≤
      if i < k then (β : ℤ) * (1 + β) ^ (k.val - i.val - 1) else if k = i then 1 else 0 := by
    intro k
    by_cases hik : i < k
    · rw [if_pos hik]; exact companionInv_abs_le hβ hik
    · rw [if_neg hik]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, companionInv_diag, abs_one]
      · rw [if_neg hk, companionInv_lower B (lt_of_le_of_ne (not_lt.1 hik) hk), abs_zero]
  refine (Finset.sum_le_sum fun k _ => hrow k).trans ?_
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hi1 : (Finset.univ.filter fun k : Fin n => ¬ i < k).filter (fun k => k = i) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨lt_irrefl _, rfl⟩
  rw [hi1, Finset.sum_singleton]
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
      (1 + (β : ℤ)) ^ (k.val - i.val - 1) = ∑ t ∈ Finset.range (n - 1 - i.val), (1 + (β : ℤ)) ^ t := by
    refine Finset.sum_nbij' (fun k => k.val - i.val - 1)
      (fun t => ⟨min (i.val + 1 + t) (n - 1), by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
      simp only [Finset.mem_range]; omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
      ext; simp only; omega
    · intro t ht; simp only [Finset.mem_range] at ht; simp only; omega
  have hg : (β : ℤ) * ∑ t ∈ Finset.range (n - 1 - i.val), (1 + (β : ℤ)) ^ t =
      (1 + β) ^ (n - 1 - i.val) - 1 := by
    have := geom_sum_mul (1 + (β : ℤ)) (n - 1 - i.val)
    rw [add_sub_cancel_left] at this; rw [mul_comm, this]
  rw [← Finset.mul_sum, hsum, hg]
  have : (1 + (β : ℤ)) ^ (n - 1 - i.val) ≤ (1 + β) ^ (n - 1) :=
    pow_le_pow_right₀ (by linarith [Int.natCast_nonneg β]) (by omega)
  linarith

lemma companion_abs_le (i j : Fin n) : |companion B i j| ≤ 1 + β := by
  unfold companion
  split_ifs
  · rw [abs_one]; linarith [Int.natCast_nonneg β]
  · rw [abs_neg]; linarith [hβ i j]
  · rw [abs_zero]; positivity

/-- **Lemma `sizes`(a)**: every entry of `c = c_{U(B,id)}` has modulus at most `Aⁿ`. -/
theorem cox_abs_le (i j : Fin n) :
    |reflProd (companion B + (companion B)ᵀ) simple i j| ≤ (1 + β) ^ n := by
  have hn : 1 ≤ n := Fin.pos i
  have hc : reflProd (companion B + (companion B)ᵀ) simple = -(companionInv B * (companion B)ᵀ) := by
    have h1 := mul_reflProd_simple (companion_isUnitri B)
    calc reflProd (companion B + (companion B)ᵀ) simple
        = companionInv B * companion B * reflProd (companion B + (companion B)ᵀ) simple := by
          rw [companionInv_mul, Matrix.one_mul]
      _ = -(companionInv B * (companion B)ᵀ) := by rw [Matrix.mul_assoc, h1, Matrix.mul_neg]
  rw [hc, neg_apply, abs_neg, mul_apply]
  calc |∑ k, companionInv B i k * (companion B)ᵀ k j|
      ≤ ∑ k, |companionInv B i k| * (1 + β) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, transpose_apply]
        exact mul_le_mul_of_nonneg_left (companion_abs_le hβ j k) (abs_nonneg _)
    _ = (∑ k, |companionInv B i k|) * (1 + β) := by rw [Finset.sum_mul]
    _ ≤ (1 + β) ^ (n - 1) * (1 + β) :=
        mul_le_mul_of_nonneg_right (companionInv_rowsum_le hβ i) (by positivity)
    _ = (1 + β) ^ n := by rw [← pow_succ]; congr 1; omega

/-- The absolute row sums of `c` are at most `Λ = n Aⁿ`. -/
theorem cox_rowsum_le (i : Fin n) :
    ∑ j, |reflProd (companion B + (companion B)ᵀ) simple i j| ≤ n * (1 + β) ^ n := by
  calc ∑ j, |reflProd (companion B + (companion B)ᵀ) simple i j|
      ≤ ∑ _j : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun j _ => cox_abs_le hβ i j
    _ = n * (1 + β) ^ n := by simp

/-- Every complex eigenvalue of `c` has modulus at most `Λ = n Aⁿ`. -/
theorem cox_eigenvalue_le {z : ℂ}
    (hz : z ∈ ((reflProd (companion B + (companion B)ᵀ) simple).charpoly.map
      (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ n * (1 + β) ^ n := by
  set c := reflProd (companion B + (companion B)ᵀ) simple
  set cC : Matrix (Fin n) (Fin n) ℂ := c.map (algebraMap ℤ ℂ)
  have hroot : (cC.charpoly).IsRoot z := by
    rw [Matrix.charpoly_map]
    exact (mem_roots'.1 hz).2
  rw [IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hcv : cC *ᵥ v = z • v := by
    rw [sub_mulVec] at hv
    have : (scalar (Fin n) z) *ᵥ v = z • v := by
      ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
    rw [this] at hv
    exact (sub_eq_zero.1 hv).symm
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨⟨0, by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (_root_.funext fun j : Fin 0 => Fin.elim0 j) hv0
    · exact h⟩, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := by
    rcases (norm_nonneg (v i)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0; funext j
      have := hi j (Finset.mem_univ _); rw [← h] at this
      exact norm_le_zero_iff.1 this
  have key : ‖z‖ * ‖v i‖ ≤ (n * (1 + β) ^ n : ℝ) * ‖v i‖ := by
    have e := congrFun hcv i
    rw [Pi.smul_apply, smul_eq_mul] at e
    rw [← norm_mul, ← e]
    simp only [mulVec, dotProduct, cC, Matrix.map_apply]
    calc ‖∑ j, (algebraMap ℤ ℂ) (c i j) * v j‖ ≤ ∑ j, ‖(algebraMap ℤ ℂ) (c i j) * v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, (|c i j| : ℝ) * ‖v i‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          have : ‖(algebraMap ℤ ℂ) (c i j)‖ = (|c i j| : ℝ) := by
            simp [Complex.norm_intCast]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (by positivity)
      _ = (∑ j, (|c i j| : ℝ)) * ‖v i‖ := by rw [Finset.sum_mul]
      _ ≤ (n * (1 + β) ^ n : ℝ) * ‖v i‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have := cox_rowsum_le hβ i
          exact_mod_cast this
  exact le_of_mul_le_mul_right key hvi

/-- **Lemma `lower`(a)**: if `ρ > 1` is an eigenvalue of `c`, then
`(ρ - 1) (Λ + 1)^{n-1} ≥ 1`, i.e. `ρ - 1 ≥ (Λ + 1)^{1-n}`. -/
theorem rho_sub_one_ge {ρ : ℝ} (hρ : 1 < ρ)
    (hroot : ((reflProd (companion B + (companion B)ᵀ) simple).charpoly.map
      (algebraMap ℤ ℝ)).IsRoot ρ) :
    1 ≤ (ρ - 1) * ((n * (1 + β) ^ n : ℝ) + 1) ^ (n - 1) := by
  set c := reflProd (companion B + (companion B)ᵀ) simple
  set g : ℤ[X] := c.charpoly.comp (X + C 1)
  have hmon : g.Monic :=
    (Matrix.charpoly_monic c).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; norm_num)
  have hdeg : g.natDegree = n := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hgroot : aeval ((ρ : ℂ) - 1) g = 0 := by
    have h1 : aeval (ρ : ℂ) c.charpoly = 0 := by
      have := hroot
      rw [IsRoot, eval_map_algebraMap] at this
      have h2 : aeval (ρ : ℂ) c.charpoly = algebraMap ℝ ℂ (aeval ρ c.charpoly) := by
        rw [← aeval_algebraMap_apply]; rfl
      rw [h2, this, map_zero]
    simp only [g, aeval_comp, map_add, aeval_X, map_one, sub_add_cancel, h1]
  have hξ : ((ρ : ℂ) - 1) ≠ 0 := by
    intro h
    have : (ρ : ℂ) = 1 := sub_eq_zero.1 h
    have : ρ = 1 := by exact_mod_cast this
    linarith
  have hroots : ∀ z ∈ (g.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ (n * (1 + β) ^ n : ℝ) + 1 := by
    intro z hz
    have hz' : z + 1 ∈ (c.charpoly.map (algebraMap ℤ ℂ)).roots := by
      rw [mem_roots'] at hz ⊢
      refine ⟨((Matrix.charpoly_monic c).map _).ne_zero, ?_⟩
      have := hz.2
      rw [IsRoot, Polynomial.map_comp, eval_comp] at this
      simpa using this
    have := cox_eigenvalue_le hβ hz'
    calc ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (n * (1 + β) ^ n : ℝ) + 1 := by rw [norm_one]; linarith
  have hX : (1 : ℝ) ≤ (n * (1 + β) ^ n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n * (1 + β) ^ n := by positivity
    linarith
  have := liouville_of_root hξ hmon hgroot hX hroots
  rw [hdeg] at this
  have hn : ‖(ρ : ℂ) - 1‖ = ρ - 1 := by
    rw [show (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  rwa [hn] at this

end Inverse

end QuiverMutation
