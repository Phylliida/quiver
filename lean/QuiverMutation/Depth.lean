import QuiverMutation.Kac
import QuiverMutation.Weyl

/-!
# Depth of positive roots (writeup §6.6, Lemma `fold`)

For a symmetric generalized Cartan matrix `S` (off-diagonal entries `≤ 0`) with the standard
positive system `Δ⁺` (nonnegative real roots) and simple reflections `r_i`, the depth of `β ∈ Δ⁺`
is the least length of a word `w` with `w β ∉ Δ⁺`. Lemma `fold`: if `x, y ∈ Δ⁺` and
`(x, y) < 0`, then `dp(x) < dp(s_y x)`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Depth

variable (S : Mat n)

/-- The depth: least length of a word sending `β` out of the nonnegative cone. -/
noncomputable def dp (β : Vec n) : ℕ :=
  sInf {k | ∃ l : List (Fin n), l.length = k ∧ ¬ Nonneg (prod S l *ᵥ β)}

variable {S}

lemma dp_le {β : Vec n} {l : List (Fin n)} (h : ¬ Nonneg (prod S l *ᵥ β)) : dp S β ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, h⟩

lemma exists_dp {β : Vec n} (h : ∃ l : List (Fin n), ¬ Nonneg (prod S l *ᵥ β)) :
    ∃ l : List (Fin n), l.length = dp S β ∧ ¬ Nonneg (prod S l *ᵥ β) := by
  obtain ⟨l, hl⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ l : List (Fin n), l.length = k ∧ ¬ Nonneg (prod S l *ᵥ β)})
    ⟨l.length, l, rfl, hl⟩

lemma nonneg_of_lt_dp {β : Vec n} {l : List (Fin n)} (h : l.length < dp S β) :
    Nonneg (prod S l *ᵥ β) := by
  by_contra h'; exact absurd (dp_le h') (not_le.2 h)

variable (hS : IsCartanLike S)
include hS

lemma prod_reverse_mul (l : List (Fin n)) : prod S l.reverse * prod S l = 1 := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    rw [List.reverse_cons, prod_concat, prod_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (r S a),
      r_mul_r hS, Matrix.one_mul, ih]

lemma prod_mul_reverse (l : List (Fin n)) : prod S l * prod S l.reverse = 1 := by
  have := prod_reverse_mul hS l.reverse
  rwa [List.reverse_reverse] at this

omit hS in
lemma isW_prod (l : List (Fin n)) : IsW S (prod S l) := by
  induction l with
  | nil => exact IsW.one
  | cons a l ih => rw [prod_cons]; exact IsW.mul a ih

omit hS in
lemma exists_prod_of_isW {M : Mat n} (hM : IsW S M) : ∃ l : List (Fin n), M = prod S l := by
  induction hM with
  | one => exact ⟨[], rfl⟩
  | mul i _ ih => obtain ⟨l, rfl⟩ := ih; exact ⟨i :: l, by rw [prod_cons]; rfl⟩

/-- Every real root is sent out of `Δ⁺` by some word. -/
lemma exists_word_out {β : Vec n} (hβ : IsRealRoot S β) :
    ∃ l : List (Fin n), ¬ Nonneg (prod S l *ᵥ β) := by
  obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hβ
  obtain ⟨l, rfl⟩ := exists_prod_of_isW hM
  refine ⟨i :: l.reverse, fun h => ?_⟩
  rw [prod_cons, mulVec_mulVec, Matrix.mul_assoc, prod_reverse_mul hS, Matrix.mul_one] at h
  have := h i
  have e : (r S i *ᵥ simple i) i = -1 := by
    rw [r_mulVec]; simp [mulVec, dotProduct, simple, Pi.single_apply, hS.diag]
  rw [e] at this; omega

variable (hneg : ∀ i j, i ≠ j → S i j ≤ 0)
include hneg

/-- `r_i` permutes `Δ⁺ ∖ {e_i}`. -/
lemma r_nonneg_of_ne {β : Vec n} (hβ : IsRealRoot S β) (hnn : Nonneg β) {i : Fin n}
    (hne : β ≠ simple i) : Nonneg (r S i *ᵥ β) := by
  have hr : IsRealRoot S (r S i *ᵥ β) := hβ.reflect i
  rcases realRoot_sign hS hneg hr with h | h
  · exact h
  · exfalso
    by_cases hsupp : ∃ j, j ≠ i ∧ 0 < β j
    · obtain ⟨j, hji, hj⟩ := hsupp
      have := h j
      rw [r_mulVec] at this
      simp [simple, Pi.single_apply, hji] at this
      omega
    · push Not at hsupp
      have hβeq : β = β i • simple i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [simple]
        · have := hsupp j hj; have := hnn j
          simp [simple, Pi.single_apply, hj]; omega
      have h2 := hβ.bil_self hS
      rw [hβeq] at h2
      simp only [bil, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2
      have hii : simple i ⬝ᵥ (S *ᵥ simple i) = 2 := by
        simp [simple, mulVec, dotProduct, Pi.single_apply, hS.diag]
      rw [hii] at h2
      have h1 : β i = 1 := by have := hnn i; nlinarith
      exact hne (by rw [hβeq, h1, one_smul])

omit hS hneg in
/-- A word sending `β` out of `Δ⁺` has a last letter at which this happens. -/
lemma exists_suffix {y : Vec n} (hy : Nonneg y) :
    ∀ l : List (Fin n), ¬ Nonneg (prod S l *ᵥ y) → ∃ (l1 : List (Fin n)) (j : Fin n)
      (l2 : List (Fin n)), l = l1 ++ j :: l2 ∧ Nonneg (prod S l2 *ᵥ y) ∧
        ¬ Nonneg (r S j *ᵥ (prod S l2 *ᵥ y)) := by
  intro l
  induction l with
  | nil => intro h; exact absurd (by simpa [prod] using hy) h
  | cons a l ih =>
    intro h
    by_cases hl : Nonneg (prod S l *ᵥ y)
    · refine ⟨[], a, l, rfl, hl, ?_⟩
      rwa [prod_cons, ← mulVec_mulVec] at h
    · obtain ⟨l1, j, l2, rfl, h1, h2⟩ := ih hl
      exact ⟨a :: l1, j, l2, rfl, h1, h2⟩

/-- **Lemma `fold`.** -/
theorem fold {x y : Vec n} (hx : IsRealRoot S x) (hxn : Nonneg x) (hy : IsRealRoot S y)
    (hyn : Nonneg y) (hxy : bil S x y < 0) : dp S x < dp S (reflMat S y *ᵥ x) := by
  set z := reflMat S y *ᵥ x
  have hc : bil S y x = bil S x y := bil_comm hS y x
  have hz : z = x + (-bil S x y) • y := by
    simp only [z, reflMat_mulVec, hc]; ext; simp; ring
  have hzn : Nonneg z := by
    rw [hz]; intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hxn i; have := hyn i; nlinarith
  have hzr : IsRealRoot S z := (hy.reflMat_isW hS).isRealRoot hx
  have hy0 : y ≠ 0 := by
    intro h; have := hy.bil_self hS; rw [h] at this; simp [bil] at this
  obtain ⟨l, hlen, hl⟩ := exists_dp (exists_word_out hS hzr)
  -- `l` is nonempty
  obtain ⟨i, l'', rfl⟩ : ∃ i l'', l = i :: l'' := by
    cases l with
    | nil => exact absurd (by simpa [prod] using hzn) hl
    | cons i l'' => exact ⟨i, l'', rfl⟩
  simp only [List.length_cons] at hlen
  have hz'' : Nonneg (prod S l'' *ᵥ z) := nonneg_of_lt_dp (by omega)
  have hsplit : prod S (i :: l'') *ᵥ z =
      prod S (i :: l'') *ᵥ x + (-bil S x y) • (prod S (i :: l'') *ᵥ y) := by
    rw [hz, mulVec_add, mulVec_smul]
  by_cases hxo : Nonneg (prod S (i :: l'') *ᵥ x)
  · -- case `w y ∉ Δ⁺`
    have hyo : ¬ Nonneg (prod S (i :: l'') *ᵥ y) := by
      intro hyo; apply hl; rw [hsplit]; intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hxo k; have := hyo k; nlinarith
    obtain ⟨l1, j, l2, hl12, h1, h2⟩ := exists_suffix hyn (i :: l'') hyo
    have he : prod S l2 *ᵥ y = simple j := by
      by_contra hne
      exact h2 (r_nonneg_of_ne hS hneg ((isW_prod l2).isRealRoot hy) h1 hne)
    have hconj : r S j = prod S l2 * reflMat S y * prod S l2.reverse := by
      rw [r, ← he]
      exact reflMat_mulVec_conj hS (isW_prod l2) (prod_reverse_mul hS l2) (prod_mul_reverse hS l2) y
    have hsy : reflMat S y * reflMat S y = 1 := reflMat_mul_self (hy.bil_self hS)
    have hw : prod S (i :: l'') * reflMat S y = prod S (l1 ++ l2) := by
      rw [hl12, prod_append, prod_cons, hconj, prod_append]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (prod S l2.reverse) (prod S l2), prod_reverse_mul hS, Matrix.one_mul, hsy,
        Matrix.mul_one]
    have hout : ¬ Nonneg (prod S (l1 ++ l2) *ᵥ x) := by
      rw [← hw, ← mulVec_mulVec]; exact hl
    have hlen12 : (l1 ++ l2).length + 1 = (i :: l'').length := by
      rw [hl12]; simp; omega
    have := dp_le hout
    simp only [List.length_cons] at hlen12
    omega
  · -- case `w x ∉ Δ⁺`
    have hez : prod S l'' *ᵥ z = simple i := by
      by_contra hne
      apply hl
      rw [prod_cons, ← mulVec_mulVec]
      exact r_nonneg_of_ne hS hneg ((isW_prod l'').isRealRoot hzr) hz'' hne
    have hx'' : ¬ Nonneg (prod S l'' *ᵥ x) := by
      intro hnn
      have hex : prod S l'' *ᵥ x = simple i := by
        by_contra hne
        apply hxo
        rw [prod_cons, ← mulVec_mulVec]
        exact r_nonneg_of_ne hS hneg ((isW_prod l'').isRealRoot hx) hnn hne
      have hxz : x = z := by
        have h1 : prod S l''.reverse *ᵥ (prod S l'' *ᵥ x) = prod S l''.reverse *ᵥ (prod S l'' *ᵥ z) := by
          rw [hex, hez]
        simpa [mulVec_mulVec, prod_reverse_mul hS] using h1
      have : (-bil S x y) • y = 0 := by
        have := congrArg (· - x) hxz; simp only [sub_self] at this; rw [this, hz]; abel
      rcases smul_eq_zero.1 this with h | h
      · linarith [show bil S x y = 0 by linarith]
      · exact hy0 h
    have := dp_le hx''
    omega

end Depth

end QuiverMutation
