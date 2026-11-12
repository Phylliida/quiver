import QuiverMutation.Spectral
import QuiverMutation.Reflections

/-!
# Classes of projectives are real roots

For an upper labelled acyclic quiver (arrows `i → j` only for `i < j`), the class of the
indecomposable projective `P_i` is `s_{n-1} ⋯ s_{i+1} e_i` (0-indexed). Hence `[P_i]` and every
`[τ^m P_i] = Φ^m [P_i]` is a real root. (Used for writeup (H3)–(H4) and Lemma `axis`.)
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-- `s_{i+t} ⋯ s_{i+1} e_i`, truncated at `n - 1`. -/
def projVec (B : Mat n) (i : Fin n) : ℕ → Vec n
  | 0 => simple i
  | t + 1 => if h : i.val + t + 1 < n then
      reflMat (cartan B) (simple ⟨i.val + t + 1, h⟩) *ᵥ projVec B i t else projVec B i t

lemma projVec_isRealRoot (i : Fin n) : ∀ t, IsRealRoot (cartan B) (projVec B i t)
  | 0 => .simple i
  | t + 1 => by
    unfold projVec
    split_ifs
    · exact .reflect _ (projVec_isRealRoot i t)
    · exact projVec_isRealRoot i t

lemma bil_simple_right' (U : Mat n) (x : Vec n) (k : Fin n) :
    bil U x (simple k) = ∑ l, x l * U l k := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

lemma bil_simple_left' (U : Mat n) (k : Fin n) (x : Vec n) :
    bil U (simple k) x = ∑ l, U k l * x l := by
  rw [bil_simple_left]; rfl

lemma projVec_spec (hskew : IsSkew B) (hup : UpperLabelled B) (i : Fin n) :
    ∀ t, (∀ l : Fin n, (l.val < i.val ∨ i.val + t < l.val) → projVec B i t l = 0) ∧
      ∀ j : Fin n, j.val ≤ i.val + t →
        bil (companion B) (projVec B i t) (simple j) = if j = i then 1 else 0
  | 0 => by
    refine ⟨fun l hl => ?_, fun j hj => ?_⟩
    · have : l ≠ i := fun h => by subst h; omega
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
    obtain ⟨hsupp, hchi⟩ := projVec_spec hskew hup i t
    unfold projVec
    split_ifs with h
    · set k : Fin n := ⟨i.val + t + 1, h⟩
      set x := projVec B i t
      have hS : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
      have hUkl : ∀ l : Fin n, l.val ≤ i.val + t → companion B k l = 0 := fun l hl => by
        have : l < k := by rw [Fin.lt_def]; simp [k]; omega
        simp [companion, ne_of_gt this, not_lt.2 this.le]
      have hc : bil (cartan B) (simple k) x = bil (companion B) x (simple k) := by
        rw [hS, bil_simple_left', bil_simple_right']
        simp only [add_apply, transpose_apply, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l, companion B k l * x l = 0 := Finset.sum_eq_zero fun l _ => by
          by_cases hl : i.val + t < l.val
          · rw [hsupp l (Or.inr hl), mul_zero]
          · rw [hUkl l (by omega), zero_mul]
        rw [h1, zero_add]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have hx' : reflMat (cartan B) (simple k) *ᵥ x =
          x - bil (companion B) x (simple k) • simple k := by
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
          have : bil (companion B) (simple k) (simple j) = 0 := by
            rw [bil_simple_left']; simp [simple, Pi.single_apply, hUkl j hjk]
          rw [this, mul_zero, sub_zero]
        · have hjk' : j = k := Fin.ext (by simp [k]; omega)
          subst hjk'
          have hik : k ≠ i := fun e => by
            have := congrArg Fin.val e; simp [k] at this; omega
          have hkk : bil (companion B) (simple k) (simple k) = 1 := by
            rw [bil_simple_left']; simp [simple, Pi.single_apply, companion]
          rw [hkk, mul_one, sub_self, if_neg hik]
    · refine ⟨fun l hl => hsupp l (by omega), fun j hj => ?_⟩
      exact hchi j (by have := j.isLt; omega)

/-- `[P_i] = s_{n-1} ⋯ s_{i+1} e_i`. -/
lemma projClass_eq_projVec (hskew : IsSkew B) (hup : UpperLabelled B) (i : Fin n) :
    projClass B i = projVec B i n := by
  obtain ⟨-, hchi⟩ := projVec_spec hskew hup i n
  have h1 : (companion B)ᵀ *ᵥ projVec B i n = simple i := by
    ext j
    have := hchi j (by have := j.isLt; omega)
    rw [bil_simple_right'] at this
    simp only [mulVec, dotProduct, transpose_apply]
    rw [show ∑ l, companion B l j * projVec B i n l = ∑ l, projVec B i n l * companion B l j from
      Finset.sum_congr rfl fun l _ => mul_comm _ _, this]
    simp [simple, Pi.single_apply, eq_comm]
  have h2 := companion_transpose_mulVec_projClass B i
  have hinv : (companionInv B)ᵀ * (companion B)ᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.1 (companionInv_mul B), transpose_one]
  calc projClass B i = (companionInv B)ᵀ *ᵥ ((companion B)ᵀ *ᵥ projClass B i) := by
        rw [mulVec_mulVec, hinv, one_mulVec]
    _ = (companionInv B)ᵀ *ᵥ ((companion B)ᵀ *ᵥ projVec B i n) := by rw [h1, h2]
    _ = projVec B i n := by rw [mulVec_mulVec, hinv, one_mulVec]

lemma projClass_isRealRoot (hskew : IsSkew B) (hup : UpperLabelled B) (i : Fin n) :
    IsRealRoot (cartan B) (projClass B i) := by
  rw [projClass_eq_projVec hskew hup]; exact projVec_isRealRoot i n

/-- Classes of `τ^m P_i` are real roots. -/
lemma tclass_isRealRoot (hskew : IsSkew B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    IsRealRoot (cartan B) (tclass B m i) := by
  have hW : IsW (cartan B) (coxPow (companion_isUnitri B) m) := by
    have := isW_coxPow (companion_isUnitri B) m
    rwa [← cartan_eq_companion_add hskew hup] at this
  exact hW.isRealRoot (projClass_isRealRoot hskew hup i)

end QuiverMutation
