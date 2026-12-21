import QuiverMutation.TLPSurf.AnnArr

/-!
# Flips of annulus triangulations away from the cut are mutations (TLPSURF4, affine A)

* `aflip p q c T k`: for `k ≠ c`, the type A flip of the cut polygon at `k` (for `k = c` it is the
  identity; flips at the cut are done after re-cutting, `AnnCut.lean`).
* `AnnTri.aflip`: the flip is again a cut triangulation.
* **`annB_aflip`**: `annB (aflip k) = mutate k annB` for `k ≠ c`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m : ℕ}

/-- The flip of the cut polygon at a label `k ≠ c` (identity at `k = c`). -/
noncomputable def aflip (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) (k : Fin (m + 1)) :
    Fin (m + 1) → ℕ × ℕ :=
  if h : k = c then T
  else Function.update T k (flipD (p + q + 2) (T ∘ c.succAbove) (Fin.exists_succAbove_eq h).choose)

lemma update_comp_succAbove (T : Fin (m + 1) → ℕ × ℕ) (c : Fin (m + 1)) {k : Fin (m + 1)}
    {k' : Fin m} (hk : c.succAbove k' = k) (y : ℕ × ℕ) :
    Function.update T k y ∘ c.succAbove = Function.update (T ∘ c.succAbove) k' y := by
  subst hk; exact Function.update_comp_eq_of_injective T (Fin.succAbove_right_injective) k' y

lemma aflip_eq {p q : ℕ} {c k : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) (hk : k ≠ c) {k' : Fin m}
    (hk' : c.succAbove k' = k) :
    aflip p q c T k = Function.update T k (flipD (p + q + 2) (T ∘ c.succAbove) k') := by
  unfold aflip
  rw [dif_neg hk]
  have h1 := (Fin.exists_succAbove_eq hk).choose_spec
  have h2 : (Fin.exists_succAbove_eq hk).choose = k' :=
    Fin.succAbove_right_injective (h1.trans hk'.symm)
  rw [h2]

lemma aflip_comp {p q : ℕ} {c k : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) (hk : k ≠ c) {k' : Fin m}
    (hk' : c.succAbove k' = k) :
    aflip p q c T k ∘ c.succAbove = Polygon.flip (p + q + 2) (T ∘ c.succAbove) k' := by
  rw [aflip_eq T hk hk', update_comp_succAbove T c hk']; rfl

lemma aflip_self {p q : ℕ} {c : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) : aflip p q c T c = T := by
  unfold aflip; rw [dif_pos rfl]

lemma aflip_apply_ne {p q : ℕ} {c k i : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) (hi : i ≠ k) :
    aflip p q c T k i = T i := by
  unfold aflip; split_ifs
  · rfl
  · rw [Function.update_of_ne hi]

lemma pos_add_same {x y : ℤ} (h1 : ¬ (0 < x ∧ y < 0)) (h2 : ¬ (x < 0 ∧ 0 < y)) :
    pos (x + y) = pos x + pos y := by
  unfold pos; omega

section Flip

variable {p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

/-- Updating a non-cut label by the other diagonal of its quadrilateral keeps a cut triangulation. -/
lemma AnnTri.update_quad {k : Fin (m + 1)} (hk : k ≠ c) {a b e d : ℕ}
    (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d) {w : ℕ × ℕ}
    (hw : (T k = (a, e) ∧ w = (b, d)) ∨ (T k = (b, d) ∧ w = (a, e))) :
    AnnTri p q c (Function.update T k w) := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  refine ⟨hT.hp, hT.hq, by rw [Function.update_of_ne (Ne.symm hk), hT.cut], ?_⟩
  rw [update_comp_succAbove T c hk']
  refine isTri_update_quad hT.tri hq ?_
  simp only [Function.comp_apply, hk']
  exact hw

lemma AnnTri.aflip (k : Fin (m + 1)) : AnnTri p q c (aflip p q c T k) := by
  by_cases hk : k = c
  · subst hk; rw [aflip_self]; exact hT
  obtain ⟨k', hk'⟩ := exists_pre hk
  refine ⟨hT.hp, hT.hq, by rw [aflip_apply_ne T (Ne.symm hk), hT.cut], ?_⟩
  rw [aflip_comp T hk hk']
  exact isTri_flip hT.tri k'

/-- `annB` entries of the updated triangulation, by cases. -/
theorem AnnTri.annB_update_ac {k : Fin (m + 1)} (hk : k ≠ c) {a b e d : ℕ}
    (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d) (hka : T k = (a, e)) :
    annB p q c (Function.update T k (b, d)) = mutate k (annB p q c T) := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  have hT' := hT.update_quad hk hq (Or.inl ⟨hka, rfl⟩)
  have hka' : (T ∘ c.succAbove) k' = (a, e) := by simp only [Function.comp_apply, hk']; exact hka
  have hAE : AE p q c (Function.update T k (b, d)) =
      Edge (p + q + 2) (Function.update (T ∘ c.succAbove) k' (b, d)) := by
    unfold AE; rw [update_comp_succAbove T c hk']
  have tri := hT.tri
  -- the edges involved
  have hne : ∀ i, i ≠ k → T i ≠ (a, e) := fun i hi e' => hi (hT.inj' (e'.trans hka.symm))
  have hs1 : (0, p + q + 1) ≠ (a, e) := by rw [← hka]; exact (hT.ne_s1 hk).symm
  have hs2 : (p, p + 1) ≠ (a, e) := by rw [← hka]; exact (hT.ne_s2 k).symm
  have E1 := hT.edge_s1; have E2 := hT.edge_s2
  have Ei : ∀ i, AE p q c T (T i) := hT.edge'
  unfold AE at E1 E2 Ei
  have U : ∀ x y, Edge (p + q + 2) (T ∘ c.succAbove) x → Edge (p + q + 2) (T ∘ c.succAbove) y →
      x ≠ (a, e) → y ≠ (a, e) → phi (AE p q c (Function.update T k (b, d))) x y =
        phi (AE p q c T) x y + pos (phi (AE p q c T) x (a, e)) * pos (phi (AE p q c T) (a, e) y) -
          pos (-phi (AE p q c T) x (a, e)) * pos (-phi (AE p q c T) (a, e) y) := by
    intro x y hx hy hx' hy'
    rw [hAE]; exact phi_update_ac tri hq hka' hx hy hx' hy'
  have K : ∀ y, Edge (p + q + 2) (T ∘ c.succAbove) y → y ≠ (a, e) →
      phi (AE p q c (Function.update T k (b, d))) (b, d) y = -phi (AE p q c T) (a, e) y := by
    intro y hy hy'
    rw [hAE]; exact phi_update_k tri hq hka' hy hy'
  -- no cancellation at the two copies of the cut
  have hP : ∀ y, Edge (p + q + 2) (T ∘ c.succAbove) y → phi (AE p q c T) y (a, e) =
      ind (y = (a, b) ∨ y = (e, d)) - ind (y = (b, e) ∨ y = (a, d)) := by
    intro y hy; unfold phi AE; rw [arrE_to_ac tri hq hy, arrE_from_ac tri hq hy]
  obtain ⟨q1, q2, q3, -, -, -, ead⟩ := hq
  have hdN := ead.lt tri
  simp only at hdN
  have hp := hT.hp; have hqq := hT.hq
  have c1 : phi (AE p q c T) (0, p + q + 1) (a, e) = -ind ((0, p + q + 1) = (a, d)) := by
    rw [hP _ E1, ind_neg (by simp only [Prod.mk.injEq]; omega)]
    have : ¬ ((0, p + q + 1) = (b, e) ∨ (0, p + q + 1) = (a, d)) ↔
        ¬ (0, p + q + 1) = (a, d) := by simp only [Prod.mk.injEq]; omega
    by_cases h : (0, p + q + 1) = (a, d)
    · rw [ind_pos h, ind_pos (Or.inr h)]; ring
    · rw [ind_neg h, ind_neg (this.2 h)]; ring
  have c2 : (0, p + q + 1) = (a, d) → phi (AE p q c T) (p, p + 1) (a, e) ≤ 0 := by
    intro h
    simp only [Prod.mk.injEq] at h
    rw [hP _ E2, ind_neg (by simp only [Prod.mk.injEq]; omega)]
    unfold ind; split_ifs <;> norm_num
  have nc1 : ¬ (0 < phi (AE p q c T) (0, p + q + 1) (a, e) ∧ phi (AE p q c T) (p, p + 1) (a, e) < 0) := by
    rw [c1]; unfold ind; split_ifs <;> norm_num
  have nc2 : ¬ (phi (AE p q c T) (0, p + q + 1) (a, e) < 0 ∧ 0 < phi (AE p q c T) (p, p + 1) (a, e)) := by
    rintro ⟨h1, h2⟩
    have : (0, p + q + 1) = (a, d) := by
      by_contra h; rw [c1, ind_neg h] at h1; simp at h1
    have := c2 this; omega
  have hTk : Function.update T k (b, d) k = (b, d) := Function.update_self _ _ _
  have hTi : ∀ i, i ≠ k → Function.update T k (b, d) i = T i :=
    fun i hi => Function.update_of_ne hi _ _
  have hkc : k ≠ c := hk
  ext i j
  by_cases hik : i = k <;> by_cases hjk : j = k
  · rw [hik, hjk, annB_self, mutate_apply_k_left, annB_self]; simp
  · rw [hik, mutate_apply_k_left]
    unfold annB
    simp only [if_neg hkc, hTk]
    by_cases hjc : j = c
    · simp only [if_pos hjc]
      rw [K _ E1 hs1, K _ E2 hs2, ← hka]; ring
    · simp only [if_neg hjc, hTi j hjk]
      rw [K _ (Ei j) (hne j hjk), ← hka]
  · rw [hjk, mutate_apply_k_right]
    unfold annB
    simp only [if_neg hkc, hTk]
    by_cases hic : i = c
    · simp only [if_pos hic]
      rw [phi_anti _ _ (b, d), phi_anti _ _ (b, d), K _ E1 hs1, K _ E2 hs2, ← hka,
        phi_anti _ (T k), phi_anti _ (T k)]; ring
    · simp only [if_neg hic, hTi i hik]
      rw [phi_anti _ _ (b, d), K _ (Ei i) (hne i hik), ← hka, phi_anti _ (T k)]; ring
  · simp only [mutate, hik, hjk, or_self, if_false]
    unfold annB
    simp only [if_neg hkc, hka]
    by_cases hic : i = c <;> by_cases hjc : j = c
    · rw [hic, hjc]
      simp only [if_true]
      have hx : phi (AE p q c T) (a, e) (0, p + q + 1) + phi (AE p q c T) (a, e) (p, p + 1) =
          -(phi (AE p q c T) (0, p + q + 1) (a, e) + phi (AE p q c T) (p, p + 1) (a, e)) := by
        rw [phi_anti _ (a, e) (0, p + q + 1), phi_anti _ (a, e) (p, p + 1)]; ring
      rw [hx]
      generalize phi (AE p q c T) (0, p + q + 1) (a, e) + phi (AE p q c T) (p, p + 1) (a, e) = x
      rw [neg_neg]
      rcases le_total x 0 with h | h
      · rw [show pos x = 0 from max_eq_right h]; ring
      · rw [show pos (-x) = 0 from max_eq_right (by omega)]; ring
    · simp only [if_pos hic, if_neg hjc, hTi j hjk]
      rw [U _ _ E1 (Ei j) hs1 (hne j hjk), U _ _ E2 (Ei j) hs2 (hne j hjk)]
      simp only [neg_add]
      rw [pos_add_same nc1 nc2, pos_add_same (by omega) (by omega)]
      ring
    · simp only [if_neg hic, if_pos hjc, hTi i hik]
      rw [U _ _ (Ei i) E1 (hne i hik) hs1, U _ _ (Ei i) E2 (hne i hik) hs2,
        phi_anti _ (a, e) (0, p + q + 1), phi_anti _ (a, e) (p, p + 1)]
      simp only [neg_add, neg_neg]
      rw [pos_add_same nc1 nc2, pos_add_same (by omega) (by omega)]
      ring
    · simp only [if_neg hic, if_neg hjc, hTi i hik, hTi j hjk]
      exact U _ _ (Ei i) (Ei j) (hne i hik) (hne j hjk)

/-- **Flips away from the cut are mutations.** -/
theorem annB_aflip {k : Fin (m + 1)} (hk : k ≠ c) :
    annB p q c (aflip p q c T k) = mutate k (annB p q c T) := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  obtain ⟨a, b, e, d, hq, hka | hkb⟩ := exists_quad hT.tri k'
  · simp only [Function.comp_apply, hk'] at hka
    rw [aflip_eq T hk hk', flipD_ac hT.tri hq (by simp only [Function.comp_apply, hk']; exact hka)]
    exact hT.annB_update_ac hk hq hka
  · simp only [Function.comp_apply, hk'] at hkb
    rw [aflip_eq T hk hk', flipD_bd hT.tri hq (by simp only [Function.comp_apply, hk']; exact hkb)]
    have h2 := hT.update_quad hk hq (Or.inr ⟨hkb, rfl⟩)
    have hq2 : Quad (p + q + 2) (Function.update T k (a, e) ∘ c.succAbove) a b e d := by
      rw [update_comp_succAbove T c hk']
      exact hq.update (Or.inr (by simp only [Function.comp_apply, hk']; exact hkb)) _
    have := h2.annB_update_ac hk hq2 (Function.update_self _ _ _)
    rw [Function.update_idem, ← hkb, Function.update_eq_self] at this
    rw [this, mutate_mutate]

end Flip

end QuiverMutation.TLP.Annulus
