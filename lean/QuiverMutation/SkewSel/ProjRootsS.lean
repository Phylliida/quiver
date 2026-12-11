import QuiverMutation.ProjRoots
import QuiverMutation.SkewSel.CoxeterS

/-! # Projective classes and their Coxeter orbits for species -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The two triangular parts of the Cartan matrix use opposite valuations. -/
lemma cartan_eq_companion_dualS (h : IsSymz d B) (hup : UpperLabelled B) :
    cartan B = companion B + (companion (dualExchangeS B))ᵀ := by
  have he : diagonal d * cartan B = diagonal d * (companion B + (companion (dualExchangeS B))ᵀ) := by
    calc diagonal d * cartan B = symz d B := by ext i j; rw [diagonal_mul, symz_apply]
      _ = companionS d B + (companionS d B)ᵀ := symz_eq_companionS_add h hup
      _ = _ := by
        rw [companionS_eq_diagonal_mul, transpose_mul, diagonal_transpose,
          ← diagonal_mul_companion_dual_transposeS h, Matrix.mul_add]
  ext i j
  apply mul_left_cancel₀ (h.pos i).ne'
  simpa only [diagonal_mul] using congrFun (congrFun he i) j

lemma projVec_specS (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    ∀ t, (∀ l : Fin n, (l.val < i.val ∨ i.val + t < l.val) → projVec B i t l = 0) ∧
      ∀ j : Fin n, j.val ≤ i.val + t →
        bil (companion (dualExchangeS B)) (projVec B i t) (simple j) = if j = i then 1 else 0
  | 0 => by
    refine ⟨fun l hl => ?_, fun j hj => ?_⟩
    · have : l ≠ i := fun h => by subst l; omega
      simp [projVec, simple, this]
    · simp only [projVec]
      rw [bil_simple_left']
      simp only [simple, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      by_cases hji : j = i
      · subst hji; simp [companion]
      · have hlt : j < i := by
          rw [Fin.lt_def]; have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega
        simp [companion, hji, Ne.symm hji, not_lt.2 hlt.le]
  | t + 1 => by
    obtain ⟨hsupp, hchi⟩ := projVec_specS h hup i t
    unfold projVec
    split_ifs with hk
    · set k : Fin n := ⟨i.val + t + 1, hk⟩
      let x := projVec B i t
      have hS := cartan_eq_companion_dualS h hup
      have hUkl : ∀ l : Fin n, l.val ≤ i.val + t → companion (dualExchangeS B) k l = 0 := fun l hl => by
        have : l < k := by rw [Fin.lt_def]; simp [k]; omega
        simp [companion, ne_of_gt this, not_lt.2 this.le]
      have hc : bil (cartan B) (simple k) x = bil (companion (dualExchangeS B)) x (simple k) := by
        rw [hS, bil_simple_left', bil_simple_right']
        simp only [add_apply, transpose_apply, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l, companion B k l * x l = 0 := Finset.sum_eq_zero fun l _ => by
          by_cases hl : i.val + t < l.val
          · change companion B k l * projVec B i t l = 0
            rw [hsupp l (Or.inr hl), mul_zero]
          · rw [(companion_isUnitri B).lower k l (by rw [Fin.lt_def]; simp [k]; omega), zero_mul]
        rw [h1, zero_add]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have hx' : reflMat (cartan B) (simple k) *ᵥ x =
          x - bil (companion (dualExchangeS B)) x (simple k) • simple k := by
        rw [reflMat_mulVec, hc]
      rw [hx']
      refine ⟨fun l hl => ?_, fun j hj => ?_⟩
      · have hlk : l ≠ k := fun e => by subst e; simp [k] at hl; omega
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply, hlk,
          if_false, mul_zero, sub_zero]
        exact hsupp l (by omega)
      · rw [bil_sub_smul_left]
        by_cases hjk : j.val ≤ i.val + t
        · rw [hchi j hjk]
          have : bil (companion (dualExchangeS B)) (simple k) (simple j) = 0 := by
            rw [bil_simple_left']; simp [simple, Pi.single_apply, hUkl j hjk]
          rw [this, mul_zero, sub_zero]
        · have hjk' : j = k := Fin.ext (by simp [k]; omega)
          subst hjk'
          have hik : k ≠ i := fun e => by
            have := congrArg Fin.val e; simp [k] at this; omega
          have hkk : bil (companion (dualExchangeS B)) (simple k) (simple k) = 1 := by
            rw [bil_simple_left']; simp [simple, Pi.single_apply, companion]
          rw [hkk, mul_one, sub_self, if_neg hik]
    · refine ⟨fun l hl => hsupp l (by omega), fun j hj => ?_⟩
      exact hchi j (by have := j.isLt; omega)

/-- `[P_i] = s_{n-1} ⋯ s_{i+1} e_i`. -/
lemma projClassS_eq_projVec (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    projClassS B i = projVec B i n := by
  obtain ⟨-, hchi⟩ := projVec_specS h hup i n
  have h1 : (companion (dualExchangeS B))ᵀ *ᵥ projVec B i n = simple i := by
    ext j
    have := hchi j (by have := j.isLt; omega)
    rw [bil_simple_right'] at this
    simp only [mulVec, dotProduct, transpose_apply]
    rw [show ∑ l, companion (dualExchangeS B) l j * projVec B i n l = ∑ l, projVec B i n l * companion (dualExchangeS B) l j from
      Finset.sum_congr rfl fun l _ => mul_comm _ _, this]
    simp [simple, Pi.single_apply, eq_comm]
  have h2 := companion_transpose_mulVec_projClass (dualExchangeS B) i
  change (companion (dualExchangeS B))ᵀ *ᵥ projClassS B i = simple i at h2
  have hinv : (companionInv (dualExchangeS B))ᵀ * (companion (dualExchangeS B))ᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.1 (companionInv_mul (dualExchangeS B)), transpose_one]
  calc projClassS B i = (companionInv (dualExchangeS B))ᵀ *ᵥ ((companion (dualExchangeS B))ᵀ *ᵥ projClassS B i) := by
        rw [mulVec_mulVec, hinv, one_mulVec]
    _ = (companionInv (dualExchangeS B))ᵀ *ᵥ ((companion (dualExchangeS B))ᵀ *ᵥ projVec B i n) := by rw [h1, h2]
    _ = projVec B i n := by rw [mulVec_mulVec, hinv, one_mulVec]

lemma projClassS_isRealRoot (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    IsRealRoot (cartan B) (projClassS B i) := by
  rw [projClassS_eq_projVec h hup]; exact projVec_isRealRoot i n


lemma coxUnitS_inv_eq (h : IsSymz d B) (hup : UpperLabelled B) :
    (coxUnitS B).inv = coxInv (cartan B) := by
  have hC : coxInv (cartan B) * coxeter B = 1 := by
    apply list_prod_reverse_mul_prod
    intro x hx
    rcases List.mem_map.1 hx with ⟨a, -, rfl⟩
    exact r_mul_r_S B a
  calc
    (coxUnitS B).inv = coxInv (cartan B) * coxeter B * (coxUnitS B).inv := by rw [hC, Matrix.one_mul]
    _ = coxInv (cartan B) := by
      rw [Matrix.mul_assoc, ← coxUnitS_val_eq h hup, (coxUnitS B).val_inv, Matrix.mul_one]

/-- Positive and negative powers of the initial Coxeter element belong to the Weyl group. -/
lemma isW_coxPowS (h : IsSymz d B) (hup : UpperLabelled B) (m : ℤ) :
    IsW (cartan B) (coxPowS B m) := by
  have hpow {A : Mat n} (hA : IsW (cartan B) A) (k : ℕ) : IsW (cartan B) (A ^ k) := by
    induction k with
    | zero => rw [pow_zero]; exact .one
    | succ k ih => rw [pow_succ]; exact ih.comp hA
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [coxPowS_natCast_eq h hup]
    exact hpow (isW_reflProd _) k
  · rw [coxPowS, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change IsW (cartan B) ((coxUnitS B).inv ^ k)
    rw [coxUnitS_inv_eq h hup]
    exact hpow (isW_coxInv _) k

lemma tclassS_isRealRoot (h : IsSymz d B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    IsRealRoot (cartan B) (tclassS B m i) :=
  (isW_coxPowS h hup m).isRealRoot (projClassS_isRealRoot h hup i)

end QuiverMutation.SkewSel
