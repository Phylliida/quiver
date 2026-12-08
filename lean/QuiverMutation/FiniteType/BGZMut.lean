import QuiverMutation.FiniteType.BGZComp

/-!
# BGZ, part 3: mutation of positive quasi-Cartan companions (FZFT, Theorem 3)

[BGZ, Prop. 3.2] (arXiv:math/0411341): for a positive quasi-Cartan companion `A` of a skew-symmetric `B` whose
triangles through `k` are cyclically oriented, `A' = Mᵀ A M` with `M = J − F` (`J = diag(1,…,−1,…,1)`,
`F_kb = a_kb` if `b_kb < 0`, other rows zero) is a positive quasi-Cartan companion of `μ_k B`
(`PosComp.mutate`). `M` is invertible (`jF_mulVec_eq_zero`), so `A'` is positive definite; its entries are
`a'_kj = ±a_kj` and `a'_ij = a_ij − a_ik a_kj (p_i + q_j − 2 p_i q_j)` (`p_i = [b_ik > 0]`, `q_j = [b_kj < 0]`),
whose absolute values are those of `μ_k B` by a finite case analysis (`comp_entry`), using the cyclic triangle
identity `PosComp.triangle`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

lemma val3 {b : ℤ} (h : |b| ≤ 1) : b = -1 ∨ b = 0 ∨ b = 1 := by
  rw [abs_le] at h; omega

lemma valab {a b : ℤ} (h : |a| = |b|) : a = b ∨ a = -b := by
  rcases abs_eq_abs.1 h with h | h <;> simp [h]

/-- The entries of the mutated companion, as a finite case analysis. -/
lemma comp_entry (b1 b2 b3 a1 a2 a3 : ℤ) (hb1 : |b1| ≤ 1) (hb2 : |b2| ≤ 1) (hb3 : |b3| ≤ 1)
    (ha1 : |a1| = |b1|) (ha2 : |a2| = |b2|) (ha3 : |a3| = |b3|)
    (ht1 : 0 < b1 → 0 < b2 → b3 ≤ 0) (ht2 : b1 < 0 → b2 < 0 → 0 ≤ b3)
    (hc1 : 0 < b1 → 0 < b2 → b3 < 0 → a1 * a2 * a3 = 1) (hc2 : b1 < 0 → b2 < 0 → 0 < b3 → a1 * a2 * a3 = 1) :
    |a3 - a1 * a2 * ((if 0 < b1 then 1 else 0) + (if b2 < 0 then 1 else 0) -
        2 * (if 0 < b1 then 1 else 0) * (if b2 < 0 then 1 else 0))| =
      |b3 + pos b1 * pos b2 - pos (-b1) * pos (-b2)| := by
  rcases val3 hb1 with rfl | rfl | rfl <;> rcases val3 hb2 with rfl | rfl | rfl <;>
    rcases val3 hb3 with rfl | rfl | rfl <;>
    rcases valab ha1 with rfl | rfl <;> rcases valab ha2 with rfl | rfl <;> rcases valab ha3 with rfl | rfl <;>
    norm_num [pos] at *

/-- `M = J − F`. -/
def jF (A B : Mat n) (k : Fin n) : Mat n := fun a b =>
  (if a = b then (if a = k then -1 else 1) else 0) - (if a = k ∧ B k b < 0 then A k b else 0)

/-- The mutated companion `Mᵀ A M`. -/
def compMut (A B : Mat n) (k : Fin n) : Mat n := (jF A B k)ᵀ * A * jF A B k

lemma bil_compMut (A B : Mat n) (k : Fin n) (x : Vec n) :
    bil (compMut A B k) x x = bil A (jF A B k *ᵥ x) (jF A B k *ᵥ x) := by
  unfold bil compMut
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma jF_mulVec_eq_zero {A B : Mat n} {k : Fin n} (hkk : B k k = 0) {x : Vec n}
    (h : jF A B k *ᵥ x = 0) : x = 0 := by
  have hj : ∀ j, j ≠ k → x j = 0 := fun j hj => by
    have := congrFun h j
    simp only [mulVec, dotProduct, jF, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib] at this
    simpa [hj, ite_mul] using this
  funext j
  by_cases hjk : j = k
  · subst hjk
    have hval : (jF A B j *ᵥ x) j = -x j := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp [jF, hkk]
      · intro b _ hb; rw [hj b hb, mul_zero]
      · simp
    have := congrFun h j
    rw [hval] at this; simpa using this
  · exact hj j hjk

/-- Sums against a column of `M`. -/
lemma sum_jF_col (A B : Mat n) (k i : Fin n) (g : Fin n → ℤ) :
    ∑ a, jF A B k a i * g a = (if i = k then -1 else 1) * g i - (if B k i < 0 then A k i else 0) * g k := by
  simp only [jF, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
  · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]; simp

lemma compMut_apply (A B : Mat n) (k i j : Fin n) :
    compMut A B k i j = (if i = k then -1 else 1) *
        ((if j = k then -1 else 1) * A i j - (if B k j < 0 then A k j else 0) * A i k) -
      (if B k i < 0 then A k i else 0) *
        ((if j = k then -1 else 1) * A k j - (if B k j < 0 then A k j else 0) * A k k) := by
  have h1 : ∀ a, ∑ b, A a b * jF A B k b j =
      (if j = k then -1 else 1) * A a j - (if B k j < 0 then A k j else 0) * A a k := fun a => by
    rw [show (fun b => A a b * jF A B k b j) = fun b => jF A B k b j * A a b from funext fun b => mul_comm _ _]
    exact sum_jF_col A B k j (fun b => A a b)
  have e : compMut A B k i j = ∑ a, jF A B k a i * ∑ b, A a b * jF A B k b j := by
    simp only [compMut, mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [e]
  simp only [h1]
  exact sum_jF_col A B k i _

lemma compMut_symm {A B : Mat n} (hsym : ∀ i j, A i j = A j i) (k i j : Fin n) :
    compMut A B k i j = compMut A B k j i := by
  have hAt : Aᵀ = A := by ext a b; exact hsym b a
  have h : (compMut A B k)ᵀ = compMut A B k := by
    simp only [compMut, transpose_mul, transpose_transpose, hAt, Matrix.mul_assoc]
  have := congrFun (congrFun h i) j
  simpa using this.symm

lemma compMut_diag {A B : Mat n} (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 2) {k : Fin n}
    (hkk : B k k = 0) (i : Fin n) : compMut A B k i i = 2 := by
  rw [compMut_apply]
  by_cases hik : i = k
  · subst hik; simp [hkk, hdiag]
  · simp only [hik, if_false, one_mul, hdiag, hsym k i]
    split_ifs <;> ring

lemma compMut_kj {A B : Mat n} (hdiag : ∀ i, A i i = 2) {k : Fin n} (hkk : B k k = 0) {j : Fin n}
    (hjk : j ≠ k) : |compMut A B k k j| = |A k j| := by
  rw [compMut_apply]
  simp only [if_true, hjk, if_false, hkk, lt_irrefl, one_mul, zero_mul, sub_zero, hdiag]
  split_ifs
  · rw [show -1 * (A k j - A k j * 2) = A k j by ring]
  · rw [show -1 * (A k j - 0 * 2) = -A k j by ring, abs_neg]

lemma compMut_ik {A B : Mat n} (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 2) {k : Fin n}
    (hkk : B k k = 0) {i : Fin n} (hik : i ≠ k) : |compMut A B k i k| = |A i k| := by
  rw [compMut_apply]
  simp only [if_true, hik, if_false, one_mul, hdiag, hsym k i, hkk, lt_irrefl]
  split_ifs
  · rw [show -1 * A i k - 0 * A i k - A i k * (-1 * 2 - 0 * 2) = A i k by ring]
  · rw [show -1 * A i k - 0 * A i k - 0 * (-1 * 2 - 0 * 2) = -A i k by ring, abs_neg]

lemma compMut_ij {A B : Mat n} (hB : IsSkew B) (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 2)
    {k i j : Fin n} (hik : i ≠ k) (hjk : j ≠ k) :
    compMut A B k i j = A i j - A i k * A k j * ((if 0 < B i k then 1 else 0) + (if B k j < 0 then 1 else 0) -
      2 * (if 0 < B i k then 1 else 0) * (if B k j < 0 then 1 else 0)) := by
  rw [compMut_apply]
  simp only [hik, hjk, if_false, one_mul, hdiag, hsym k i]
  have e : (B k i < 0) ↔ (0 < B i k) := by rw [hB i k]; constructor <;> intro h <;> omega
  by_cases h1 : 0 < B i k <;> by_cases h2 : B k j < 0 <;> simp [h1, h2, e] <;> ring

/-- **Mutation of positive quasi-Cartan companions** ([BGZ, Prop. 3.2], skew-symmetric case). -/
theorem PosComp.mutate {A B : Mat n} (hB : IsSkew B) (h : PosComp A B) {k : Fin n}
    (ht1 : ∀ i j, 0 < B i k → 0 < B k j → B i j ≤ 0) (ht2 : ∀ i j, B i k < 0 → B k j < 0 → 0 ≤ B i j) :
    PosComp (compMut A B k) (QuiverMutation.mutate k B) := by
  have hb := h.abs_le hB
  obtain ⟨⟨hsym, hdiag, habs⟩, hpd⟩ := h
  have hkk : B k k = 0 := by have := hB k k; omega
  refine ⟨⟨fun i j => compMut_symm hsym k i j, fun i => compMut_diag hsym hdiag hkk i,
    fun i j hij => ?_⟩, fun x hx => ?_⟩
  · by_cases hik : i = k
    · subst hik
      rw [compMut_kj hdiag hkk (Ne.symm hij), mutate_apply_k_left, abs_neg, habs i j hij]
    by_cases hjk : j = k
    · subst hjk
      rw [compMut_ik hsym hdiag hkk hik, mutate_apply_k_right, abs_neg, habs i j hij]
    rw [compMut_ij hB hsym hdiag hik hjk]
    have key := comp_entry (B i k) (B k j) (B i j) (A i k) (A k j) (A i j) (hb i k) (hb k j) (hb i j)
      (habs i k hik) (habs k j (Ne.symm hjk)) (habs i j hij) (ht1 i j) (ht2 i j)
      (fun h1 h2 h3 => by
        have := PosComp.triangle hB ⟨⟨hsym, hdiag, habs⟩, hpd⟩ h1 h2 (by rw [hB]; omega)
        rw [hsym j i] at this; exact this)
      (fun h1 h2 h3 => by
        have := PosComp.triangle hB ⟨⟨hsym, hdiag, habs⟩, hpd⟩ (i := j) (k := k) (j := i)
          (by rw [hB]; omega) (by rw [hB]; omega) h3
        rw [hsym j k, hsym k i] at this; linarith [this])
    rw [key]
    unfold QuiverMutation.mutate
    rw [if_neg (by rintro (e | e) <;> contradiction)]
  · rw [bil_compMut]
    exact hpd _ fun h0 => hx (jF_mulVec_eq_zero hkk h0)

end FiniteType

end QuiverMutation
