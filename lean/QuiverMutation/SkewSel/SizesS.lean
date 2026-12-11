import QuiverMutation.Sizes
import QuiverMutation.SkewSel.CoxeterS

/-!
# Lemma `sizes` (a) and Lemma `lower` (a) for the integral species Coxeter matrix

Let `β ≥ 0` bound the entries of `B` (no symmetrizer is needed), `A = 1 + β` and `Λ = n Aⁿ`. For the integral
Coxeter matrix `Φ = coxUnitS B = −U⁻¹ (U∨)ᵀ` (`U = companion B`, `U∨ = companion (−Bᵀ)`):
* `coxUnitS_abs_le`: every entry of `Φ` has modulus at most `Aⁿ`;
* `coxUnitS_rowsum_le`: the absolute row sums are at most `Λ`;
* `coxUnitS_eigenvalue_le`: every complex eigenvalue of `Φ` has modulus at most `Λ`;
* `coxUnitS_rho_sub_one_ge` (Lemma `lower`(a)): if `ρ > 1` is an eigenvalue of `Φ`, then
  `(ρ − 1)(Λ + 1)^{n−1} ≥ 1` (Liouville).
The last two hold for every integer matrix with absolute row sums at most `L`
(`eigenvalue_le_of_rowsumS`, `rho_sub_one_ge_of_rowsumS`).
Every Coxeter matrix `coxeterAtS B' σ = coxUnitS (relabel σ B')` of the decider is of this form, with the same `β`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial

variable {n : ℕ}

section Generic

variable {c : Mat n} {L : ℝ} (hc : ∀ i, ∑ j, (|c i j| : ℝ) ≤ L)
include hc

/-- Every complex eigenvalue of an integer matrix with absolute row sums `≤ L` has modulus `≤ L`. -/
theorem eigenvalue_le_of_rowsumS {z : ℂ} (hz : z ∈ (c.charpoly.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ L := by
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
  have key : ‖z‖ * ‖v i‖ ≤ L * ‖v i‖ := by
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
      _ ≤ L * ‖v i‖ := mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  exact le_of_mul_le_mul_right key hvi

/-- **Liouville**: if `ρ > 1` is a real eigenvalue of an integer matrix with absolute row sums `≤ L`, then
`(ρ − 1)(L + 1)^{n−1} ≥ 1`. -/
theorem rho_sub_one_ge_of_rowsumS (hL : 0 ≤ L) {ρ : ℝ} (hρ : 1 < ρ)
    (hroot : (c.charpoly.map (algebraMap ℤ ℝ)).IsRoot ρ) : 1 ≤ (ρ - 1) * (L + 1) ^ (n - 1) := by
  set g : ℤ[X] := c.charpoly.comp (X + C 1)
  have hmon : g.Monic :=
    (Matrix.charpoly_monic c).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; norm_num)
  have hdeg : g.natDegree = n := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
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
  have hroots : ∀ z ∈ (g.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ L + 1 := by
    intro z hz
    have hz' : z + 1 ∈ (c.charpoly.map (algebraMap ℤ ℂ)).roots := by
      rw [mem_roots'] at hz ⊢
      refine ⟨((Matrix.charpoly_monic c).map _).ne_zero, ?_⟩
      have := hz.2
      rw [IsRoot, Polynomial.map_comp, eval_comp] at this
      simpa using this
    have := eigenvalue_le_of_rowsumS hc hz'
    calc ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ L + 1 := by rw [norm_one]; linarith
  have hX : (1 : ℝ) ≤ L + 1 := by linarith
  have := liouville_of_root hξ hmon hgroot hX hroots
  rw [hdeg] at this
  have hn : ‖(ρ : ℂ) - 1‖ = ρ - 1 := by
    rw [show (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  rwa [hn] at this

end Generic

section Species

variable {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
include hβ

/-- **Lemma `sizes`(a), species form**: every entry of `Φ = coxUnitS B` has modulus at most `(1 + β)ⁿ`. -/
theorem coxUnitS_abs_le (i j : Fin n) : |(coxUnitS B).val i j| ≤ (1 + β) ^ n := by
  have hn : 1 ≤ n := Fin.pos i
  have hβV : ∀ i j, |dualExchangeS B i j| ≤ β := fun i j => by
    simp only [dualExchangeS, neg_apply, transpose_apply, abs_neg]; exact hβ j i
  rw [coxUnitS_val, neg_apply, abs_neg, mul_apply]
  calc |∑ k, companionInv B i k * (companion (dualExchangeS B))ᵀ k j|
      ≤ ∑ k, |companionInv B i k| * (1 + β) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, transpose_apply]
        exact mul_le_mul_of_nonneg_left (companion_abs_le hβV j k) (abs_nonneg _)
    _ = (∑ k, |companionInv B i k|) * (1 + β) := by rw [Finset.sum_mul]
    _ ≤ (1 + β) ^ (n - 1) * (1 + β) :=
        mul_le_mul_of_nonneg_right (companionInv_rowsum_le hβ i) (by positivity)
    _ = (1 + β) ^ n := by rw [← pow_succ]; congr 1; omega

/-- The absolute row sums of `Φ` are at most `Λ = n (1 + β)ⁿ`. -/
theorem coxUnitS_rowsum_le (i : Fin n) : ∑ j, |(coxUnitS B).val i j| ≤ n * (1 + β) ^ n := by
  calc ∑ j, |(coxUnitS B).val i j| ≤ ∑ _j : Fin n, ((1 + β) ^ n : ℤ) :=
        Finset.sum_le_sum fun j _ => coxUnitS_abs_le hβ i j
    _ = n * (1 + β) ^ n := by simp

lemma coxUnitS_rowsum_le_real (i : Fin n) :
    ∑ j, (|(coxUnitS B).val i j| : ℝ) ≤ (n * (1 + β) ^ n : ℝ) := by
  have := coxUnitS_rowsum_le hβ i
  exact_mod_cast this

/-- Every complex eigenvalue of `Φ = coxUnitS B` has modulus at most `Λ = n (1 + β)ⁿ`. -/
theorem coxUnitS_eigenvalue_le {z : ℂ}
    (hz : z ∈ ((coxUnitS B).val.charpoly.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ n * (1 + β) ^ n :=
  eigenvalue_le_of_rowsumS (coxUnitS_rowsum_le_real hβ) hz

/-- **Lemma `lower`(a), species form**: if `ρ > 1` is an eigenvalue of `Φ = coxUnitS B`, then
`(ρ − 1)(Λ + 1)^{n−1} ≥ 1`. -/
theorem coxUnitS_rho_sub_one_ge {ρ : ℝ} (hρ : 1 < ρ)
    (hroot : ((coxUnitS B).val.charpoly.map (algebraMap ℤ ℝ)).IsRoot ρ) :
    1 ≤ (ρ - 1) * ((n * (1 + β) ^ n : ℝ) + 1) ^ (n - 1) :=
  rho_sub_one_ge_of_rowsumS (coxUnitS_rowsum_le_real hβ) (by positivity) hρ hroot

end Species

end QuiverMutation.SkewSel
