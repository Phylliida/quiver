import QuiverMutation.SkewUG.RootTestS

/-!
# Restriction to a support (SKEWUG, M4)

For `C : Matrix ι ι ℤ` and `D : Finset ι`, `resM C D : Matrix D D ℤ` is the principal submatrix and `extV D y`
extends a vector on `D` by zero. The root-test results (stated for a whole index type) apply to the support `D`
of a vector through:

* `sgcm_resM`: principal submatrices of symmetrizable GCMs are symmetrizable GCMs;
* `rr_extV`: simple reflections at nodes of `D` commute with the extension;
* **`isRR_restrict_iff`**: a nonnegative `x` supported in `D` is a real root of `C` iff its restriction is a real
  root of `C_D` (descent stays inside the support).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-- The principal submatrix on `D`. -/
def resM (C : Matrix ι ι ℤ) (D : Finset ι) : Matrix D D ℤ := fun a b => C a b

/-- Extension by zero. -/
def extV (D : Finset ι) (y : D → ℤ) : ι → ℤ := fun i => if h : i ∈ D then y ⟨i, h⟩ else 0

/-- Restriction. -/
def resV (D : Finset ι) (x : ι → ℤ) : D → ℤ := fun a => x a

lemma sgcm_resM (h : SGCM C e) (D : Finset ι) : SGCM (resM C D) (fun a => e a) where
  diag a := h.diag a
  off a b hab := h.off a b (fun h' => hab (Subtype.ext h'))
  pos a := h.pos a
  sym a b := h.sym a b

lemma sum_extV (D : Finset ι) (f : ι → ℤ) (y : D → ℤ) :
    ∑ j, f j * extV D y j = ∑ b : D, f b * y b := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun j _ hj => by simp [extV, hj])]
  rw [← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [extV, b.2]

lemma rr_extV (D : Finset ι) (a : D) (y : D → ℤ) :
    rr C a (extV D y) = extV D (rr (resM C D) a y) := by
  funext i
  rw [rr_apply, sum_extV]
  by_cases hi : i ∈ D
  · simp only [extV, dif_pos hi, rr_apply, resM]
    by_cases hia : i = (a : ι)
    · have : (⟨i, hi⟩ : D) = a := Subtype.ext hia
      rw [if_pos hia, if_pos this]
    · have : (⟨i, hi⟩ : D) ≠ a := fun h' => hia (congrArg Subtype.val h')
      rw [if_neg hia, if_neg this]
  · have hne : i ≠ a := fun h' => hi (h' ▸ a.2)
    simp [extV, hi, hne]

lemma extV_e (D : Finset ι) (a : D) : extV D (UGFinite.e a) = UGFinite.e (a : ι) := by
  funext i
  by_cases hi : i ∈ D
  · simp only [extV, dif_pos hi, e_apply]
    congr 1
    exact propext ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
  · have hne : i ≠ a := fun h' => hi (h' ▸ a.2)
    simp [extV, hi, e_apply, hne]

lemma IsRR.extV {D : Finset ι} {y : D → ℤ} (hy : IsRR (resM C D) y) : IsRR C (extV D y) := by
  induction hy with
  | simple a => rw [extV_e]; exact IsRR.simple _
  | refl a _ ih => rw [← rr_extV]; exact IsRR.refl _ ih

lemma extV_resV {D : Finset ι} {x : ι → ℤ} (hx : ∀ i, i ∉ D → x i = 0) : extV D (resV D x) = x := by
  funext i
  by_cases hi : i ∈ D
  · simp [extV, resV, hi]
  · simp [extV, hi, hx i hi]

/-- **Real roots supported in `D`.** A nonnegative `x` vanishing outside `D` is a real root of `C` iff its
restriction is a real root of the principal submatrix `C_D`. -/
theorem isRR_restrict_iff (h : SGCM C e) {D : Finset ι} {x : ι → ℤ} (hx0 : ∀ k, 0 ≤ x k)
    (hxD : ∀ i, i ∉ D → x i = 0) : IsRR C x ↔ IsRR (resM C D) (resV D x) := by
  constructor
  · intro hx
    -- strong induction on the height, descending inside the support
    suffices H : ∀ n : ℕ, ∀ x : ι → ℤ, ht x ≤ n → IsRR C x → (∀ k, 0 ≤ x k) →
        (∀ i, i ∉ D → x i = 0) → IsRR (resM C D) (resV D x) from
      H (ht x).toNat x (Int.self_le_toNat _) hx hx0 hxD
    intro n
    induction n with
    | zero =>
      intro x hn hx hx0 _
      exfalso
      have hsum : ∑ i, x i = 0 := le_antisymm (by simpa [ht] using hn)
        (Finset.sum_nonneg fun i _ => hx0 i)
      exact hx.ne_zero h (funext fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx0 i).1 hsum k (Finset.mem_univ _))
    | succ n ih =>
      intro x hn hx hx0 hxD
      by_cases hs : ∃ i, x = UGFinite.e i
      · obtain ⟨i, rfl⟩ := hs
        have hiD : i ∈ D := by
          by_contra hi
          have := hxD i hi
          simp [e_apply] at this
        have : resV D (UGFinite.e i) = UGFinite.e (⟨i, hiD⟩ : D) := by
          funext a
          simp only [resV, e_apply]
          congr 1
          exact propext ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
        rw [this]; exact IsRR.simple _
      push Not at hs
      obtain ⟨k, hk, -⟩ := hx.len h
      obtain ⟨i, hxi, hpos⟩ := exists_pos_pair h hx0 (by rw [hk]; linarith [h.pos k])
      have hiD : i ∈ D := by
        by_contra hi; have := hxD i hi; omega
      obtain ⟨h1, h2, h3⟩ := desc_step h hx hx0 (hs i) hpos
      have hD' : ∀ m, m ∉ D → rr C i x m = 0 := by
        intro m hm
        have hmi : m ≠ i := fun h' => hm (h' ▸ hiD)
        rw [rr_apply_ne i x hmi]; exact hxD m hm
      have hrec := ih _ (by rw [ht_rr]; push_cast at hn ⊢; linarith) h1 h2 hD'
      have e1 : resV D (rr C i x) = rr (resM C D) ⟨i, hiD⟩ (resV D x) := by
        have := rr_extV (C := C) D ⟨i, hiD⟩ (resV D x)
        rw [extV_resV hxD] at this
        funext a
        have := congr_fun this a
        simp only [extV, dif_pos a.2] at this
        exact this
      rw [e1] at hrec
      have := IsRR.refl ⟨i, hiD⟩ hrec
      rwa [rr_rr (sgcm_resM h D)] at this
  · intro hy
    have := hy.extV (C := C)
    rwa [extV_resV hxD] at this

end SkewUG

end QuiverMutation
