import QuiverMutation.IceComp.Block

/-!
# The Gram model of mutation

`docs/mutation-equivalence/orbit/ICEC-PROOF.md`, Lemma 1.1: if `B_vw = ω(c_v, c_w)` for an
alternating form `ω(y, z) = y ⬝ᵥ P z` (`P` skew), then `μ_k B` is the Gram matrix of
`c'_k = −c_k`, `c'_w = c_w + [B_kw]₊ c_k` (`gram_gmutate`). Also: the principal part of a mutation
at a principal index is the mutation of the principal part (`prin_gmutateSeq`).
-/

namespace IceComp

open Tang Matrix QuiverMutation

section Gram

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- The form `ω(y, z) = y ⬝ᵥ (P *ᵥ z)`. -/
def omega (P : Matrix κ κ ℤ) (y z : κ → ℤ) : ℤ := y ⬝ᵥ (P *ᵥ z)

/-- The Gram matrix of a family of vectors. -/
def gram (P : Matrix κ κ ℤ) (c : ι → κ → ℤ) : Matrix ι ι ℤ := fun v w => omega P (c v) (c w)

lemma omega_add_left (P : Matrix κ κ ℤ) (y y' z : κ → ℤ) : omega P (y + y') z = omega P y z + omega P y' z := by
  simp [omega, add_dotProduct]

lemma omega_add_right (P : Matrix κ κ ℤ) (y z z' : κ → ℤ) : omega P y (z + z') = omega P y z + omega P y z' := by
  simp [omega, mulVec_add, dotProduct_add]

lemma omega_smul_left (P : Matrix κ κ ℤ) (t : ℤ) (y z : κ → ℤ) : omega P (t • y) z = t * omega P y z := by
  unfold omega; rw [smul_dotProduct, smul_eq_mul]

lemma omega_smul_right (P : Matrix κ κ ℤ) (t : ℤ) (y z : κ → ℤ) : omega P y (t • z) = t * omega P y z := by
  unfold omega; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma omega_neg_left (P : Matrix κ κ ℤ) (y z : κ → ℤ) : omega P (-y) z = -omega P y z := by
  simp [omega, neg_dotProduct]

lemma omega_neg_right (P : Matrix κ κ ℤ) (y z : κ → ℤ) : omega P y (-z) = -omega P y z := by
  simp [omega, mulVec_neg, dotProduct_neg]

lemma omega_swap {P : Matrix κ κ ℤ} (hP : ∀ a b, P b a = -P a b) (y z : κ → ℤ) :
    omega P z y = -omega P y z := by
  unfold omega
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hP]; ring

lemma omega_self {P : Matrix κ κ ℤ} (hP : ∀ a b, P b a = -P a b) (y : κ → ℤ) : omega P y y = 0 := by
  have := omega_swap hP y y; omega

/-- The transported family of Lemma 1.1. -/
def gramMut (P : Matrix κ κ ℤ) (c : ι → κ → ℤ) (k : ι) : ι → κ → ℤ := fun w =>
  if w = k then -c k else c w + pos (omega P (c k) (c w)) • c k

/-- **Lemma 1.1** (Gram model of mutation). -/
theorem gram_gmutate {P : Matrix κ κ ℤ} (hP : ∀ a b, P b a = -P a b) (c : ι → κ → ℤ) (k : ι) :
    gmutate k (gram P c) = gram P (gramMut P c k) := by
  ext v w
  have hkk : omega P (c k) (c k) = 0 := omega_self hP _
  rw [gmutate_apply]
  by_cases hv : v = k <;> by_cases hw : w = k
  · subst hv; subst hw; simp [gram, gramMut, hkk, omega_neg_left, omega_neg_right]
  · subst hv
    simp only [gram, gramMut, hw, if_true, if_false, true_or, omega_neg_left, omega_add_right,
      omega_smul_right, hkk, mul_zero, add_zero, omega_neg_right, neg_zero]
  · subst hw
    simp only [gram, gramMut, hv, if_true, if_false, or_true, omega_neg_right, omega_add_left,
      omega_smul_left, hkk, mul_zero, add_zero]
  · rw [if_neg (by tauto)]
    simp only [gram, gramMut, hv, hw, if_false, omega_add_left, omega_add_right, omega_smul_left,
      omega_smul_right, hkk]
    have e1 : omega P (c v) (c k) = -omega P (c k) (c v) := omega_swap hP _ _
    rw [e1]
    set p := omega P (c k) (c v)
    set q := omega P (c k) (c w)
    have hcorr : corr (-p) q = pos q * -p + pos p * q := by
      unfold corr pos
      rcases le_total p 0 with hp | hp <;> rcases le_total q 0 with hq | hq <;>
        simp [max_eq_left, max_eq_right, hp, hq, neg_nonneg.2, neg_nonpos.2] <;> ring
    rw [hcorr]; ring

end Gram

/-! ### Principal parts -/

variable {m : ℕ}

/-- The principal part (all indices except `f = none`). -/
def prin (B : Matrix (Idx m) (Idx m) ℤ) : Matrix (Fin m × Fin 8) (Fin m × Fin 8) ℤ := B.submatrix some some

theorem prin_gmutate (B : Matrix (Idx m) (Idx m) ℤ) (k : Fin m × Fin 8) :
    prin (gmutate (some k) B) = gmutate k (prin B) :=
  gmutate_submatrix (Function.Embedding.some) B k

theorem prin_gmutateSeq (ks : List (Fin m × Fin 8)) (B : Matrix (Idx m) (Idx m) ℤ) :
    prin (gmutateSeq (ks.map some) B) = gmutateSeq ks (prin B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    show prin (gmutateSeq (ks.map some) (gmutate (some k) B)) = gmutateSeq ks (gmutate k (prin B))
    rw [ih, prin_gmutate]

end IceComp
