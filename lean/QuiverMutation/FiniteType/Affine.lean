import QuiverMutation.FiniteType.Graph
import QuiverMutation.CKFin.Atilde

/-!
# Affine trees are not 2-finite (FZFT, milestone M4)

[FZII, Prop. 9.3 and its proof]. Standard acyclic orientations (all arrows from smaller to larger labels):
* `dtil m` (`m ≥ 4`), the extended Dynkin diagram `D̃_m` on `m + 1` vertices: leaves `0, 1` at `2`, the
  path `2 — 3 — ⋯ — m-2`, leaves `m-1, m` at `m-2`;
* `et6`, `et7`, `et8`: `Ẽ₆ = T₂,₂,₂`, `Ẽ₇ = T₁,₃,₃`, `Ẽ₈ = T₁,₂,₅` (centre `0`).

`D̃_{m+1}`: mutating at `2` and deleting it gives `D̃_m` (`dtil_reduce`, FZ's induction); `D̃₄`, `Ẽ₆`, `Ẽ₇`,
`Ẽ₈`: explicit mutation sequences producing a double arrow, checked step by step by `decide`.

`not_twoFinite_of_abs_eq`: every acyclic quiver with the underlying graph of a quiver that is not 2-finite is
not 2-finite (orientations of forests are reflection equivalent, `CKFin.bgp`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### Orientation independence -/

/-- **Orientation independence.** An acyclic quiver with the same weights as a quiver `A` which is not 2-finite
is not 2-finite. -/
theorem not_twoFinite_of_abs_eq {A M : Mat n} (hA : ¬ TwoFinite A) (hM : IsSkew M) (ha : IsAcyclic M)
    (hAs : IsSkew A) (habs : ∀ i j, |A i j| = |M i j|) : ¬ TwoFinite M := by
  intro h2
  have hf := forest_of_twoFinite_acyclic hM h2 ha
  have hr := CKFin.bgp hM ha hf hAs habs
  obtain ⟨ks, hks⟩ := CKFin.mutEquiv_of_reflTransGen hr
  exact hA (h2.of_mutEquiv ⟨ks, 1, by rw [hks, relabel_one]⟩)

/-! ### `D̃_m` -/

/-- The arrows of the standard `D̃_m`. -/
def adjDt (m i j : ℕ) : Prop :=
  (i < 2 ∧ j = 2) ∨ (2 ≤ i ∧ j = i + 1 ∧ j + 2 ≤ m) ∨ (i + 2 = m ∧ (j + 1 = m ∨ j = m))

instance (m i j : ℕ) : Decidable (adjDt m i j) := by unfold adjDt; infer_instance

/-- The standard orientation of `D̃_m` on `m + 1` vertices. -/
def dtil (m : ℕ) : Mat (m + 1) := fun i j => if adjDt m i j then 1 else if adjDt m j i then -1 else 0

lemma dtil_isSkew (m : ℕ) : IsSkew (dtil m) := fun i j => by
  unfold dtil; split_ifs <;> simp_all [adjDt] <;> omega

lemma dtil_upper (m : ℕ) : UpperLabelled (dtil m) := fun i j hij => by
  unfold dtil adjDt; rw [Fin.lt_def] at hij; split_ifs <;> omega

lemma val_two' {m : ℕ} (hm : 1 ≤ m) : ((2 : Fin (m + 2)) : ℕ) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

/-- The labels after deleting vertex `2`. -/
def shift2 (x : ℕ) : ℕ := if x < 2 then x else x + 1

lemma val_succAbove_two {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1)) :
    ((Fin.succAbove (2 : Fin (m + 2)) x : Fin (m + 2)) : ℕ) = shift2 x := by
  have h2 := val_two' hm
  unfold shift2
  rw [Fin.succAbove]
  split_ifs with h1 h3 h3
  · rfl
  · rw [Fin.lt_def, Fin.val_castSucc, h2] at h1; omega
  · rw [Fin.lt_def, Fin.val_castSucc, h2] at h1; omega
  · rfl

lemma adjDt_shift {m a b : ℕ} (hm : 4 ≤ m) (h : 3 ≤ a ∨ 3 ≤ b) :
    adjDt (m + 1) (shift2 a) (shift2 b) ↔ adjDt m a b := by
  unfold adjDt shift2; split_ifs <;> omega

lemma dtil_two_left {m : ℕ} (hm : 4 ≤ m) (y : Fin (m + 2)) (hy : 4 ≤ (y : ℕ)) : dtil (m + 1) 2 y = 0 := by
  have h2 := val_two' (m := m) (by omega)
  unfold dtil adjDt
  rw [h2, if_neg (by omega), if_neg (by omega)]

/-- The entries of `D̃_m` among the vertices `0, …, 3` (`m ≥ 5`). -/
def dtSmall (p q : ℕ) : ℤ := if p < 2 ∧ q = 2 then 1 else if q < 2 ∧ p = 2 then -1 else
  if p = 2 ∧ q = 3 then 1 else if p = 3 ∧ q = 2 then -1 else 0

lemma dtil_small {m : ℕ} (hm : 5 ≤ m) (x y : Fin (m + 1)) (hx : (x : ℕ) < 4) (hy : (y : ℕ) < 4) :
    dtil m x y = dtSmall x y := by
  unfold dtil adjDt dtSmall; split_ifs <;> omega

lemma dtil_reduce_small {m : ℕ} (hm : 4 ≤ m) (a b : Fin (m + 1)) (ha : (a : ℕ) < 3) (hb : (b : ℕ) < 3) :
    mutate 2 (dtil (m + 1)) (Fin.succAbove 2 a) (Fin.succAbove 2 b) = dtil m a b := by
  have ha2 : Fin.succAbove (2 : Fin (m + 2)) a ≠ 2 := Fin.succAbove_ne _ _
  have hb2 : Fin.succAbove (2 : Fin (m + 2)) b ≠ 2 := Fin.succAbove_ne _ _
  unfold mutate
  rw [if_neg (by rintro (h | h) <;> contradiction)]
  have e2 : ((2 : Fin (m + 2)) : ℕ) = 2 := val_two' (by omega)
  have hva := val_succAbove_two (m := m) (by omega) a
  have hvb := val_succAbove_two (m := m) (by omega) b
  rw [dtil_small (by omega) _ _ (by rw [hva]; unfold shift2; split_ifs <;> omega)
      (by rw [hvb]; unfold shift2; split_ifs <;> omega),
    dtil_small (by omega) _ _ (by rw [hva]; unfold shift2; split_ifs <;> omega) (by rw [e2]; omega),
    dtil_small (by omega) _ _ (by rw [e2]; omega) (by rw [hvb]; unfold shift2; split_ifs <;> omega),
    hva, hvb, e2]
  have hab : dtil m a b = if (a : ℕ) < 2 ∧ (b : ℕ) = 2 then 1 else
      if (b : ℕ) < 2 ∧ (a : ℕ) = 2 then -1 else 0 := by
    unfold dtil adjDt; split_ifs <;> omega
  rw [hab]
  have h3a : (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
  have h3b : (b : ℕ) = 0 ∨ (b : ℕ) = 1 ∨ (b : ℕ) = 2 := by omega
  rcases h3a with h1 | h1 | h1 <;> rcases h3b with h2 | h2 | h2 <;>
    simp [h1, h2, shift2, dtSmall, pos]

/-- **FZ's induction step**: mutating `D̃_{m+1}` at `2` and deleting `2` gives `D̃_m`. -/
theorem dtil_reduce {m : ℕ} (hm : 4 ≤ m) :
    (mutate 2 (dtil (m + 1))).submatrix (Fin.succAbove 2) (Fin.succAbove 2) = dtil m := by
  ext a b
  simp only [submatrix_apply]
  have hsk := dtil_isSkew (m + 1)
  have ha2 : Fin.succAbove (2 : Fin (m + 2)) a ≠ 2 := Fin.succAbove_ne _ _
  have hb2 : Fin.succAbove (2 : Fin (m + 2)) b ≠ 2 := Fin.succAbove_ne _ _
  have hva := val_succAbove_two (by omega) a
  have hvb := val_succAbove_two (by omega) b
  by_cases hab : 3 ≤ (a : ℕ) ∨ 3 ≤ (b : ℕ)
  · rw [mutate_apply_of_nonadj hsk ha2 hb2 ?_]
    · unfold dtil
      rw [hva, hvb]
      simp only [adjDt_shift hm hab, adjDt_shift hm hab.symm]
    · rcases hab with h | h
      · left; exact dtil_two_left hm _ (by rw [hva]; unfold shift2; split_ifs <;> omega)
      · right; exact dtil_two_left hm _ (by rw [hvb]; unfold shift2; split_ifs <;> omega)
  · push Not at hab
    exact dtil_reduce_small hm a b hab.1 hab.2

/-- `D̃₄` is not 2-finite: `μ₄ μ₃ μ₀ μ₂` produces a double arrow `1 ⇒ 0`. -/
theorem dtil4_not_twoFinite : ¬ TwoFinite (dtil 4) := by
  intro h
  have := h [2, 0, 3, 4] 0 1
  revert this
  decide

/-- **`D̃_m` is not 2-finite** (`m ≥ 4`). -/
theorem dtil_not_twoFinite : ∀ m, 4 ≤ m → ¬ TwoFinite (dtil m)
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => dtil4_not_twoFinite
  | m + 5, _ => by
    intro h2
    apply dtil_not_twoFinite (m + 4) (by omega)
    rw [← dtil_reduce (m := m + 4) (by omega)]
    exact (h2.mutate 2).submatrix (Fin.succAbove_right_injective)

/-! ### `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (centre `0`, arms oriented away from the centre)

`Ẽ₆ = T₂,₂,₂`: arms `0 — 1 — 2`, `0 — 3 — 4`, `0 — 5 — 6`; `Ẽ₇ = T₁,₃,₃`: arms `0 — 1`, `0 — 2 — 3 — 4`,
`0 — 5 — 6 — 7`; `Ẽ₈ = T₁,₂,₅`: arms `0 — 1`, `0 — 2 — 3`, `0 — 4 — ⋯ — 8`. The mutation sequences were found
by computer search; each step is checked by `decide`. -/

/-- The standard `et6`. -/
def et6 : Mat 7 := !![0, 1, 0, 1, 0, 1, 0; -1, 0, 1, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]

private def et6M1 : Mat 7 := !![0, -1, 1, 1, 0, 1, 0; 1, 0, -1, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
private def et6M2 : Mat 7 := !![0, 0, -1, 1, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0; 1, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
private def et6M3 : Mat 7 := !![0, 0, 1, -1, 0, -1, 0; 0, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 0, 1, 0; 1, 0, -1, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
private def et6M4 : Mat 7 := !![0, 0, 0, 1, 0, -1, 0; 0, 0, 1, 0, 0, 0, 0; 0, -1, 0, -1, 1, 1, 0; -1, 0, 1, 0, -1, 0, 0; 0, 0, -1, 1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
private def et6M5 : Mat 7 := !![0, 0, -1, 1, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0; 1, -1, 0, -1, 1, -1, 1; -1, 0, 1, 0, -1, 0, 0; 0, 0, -1, 1, 0, 0, 0; -1, 0, 1, 0, 0, 0, -1; 0, 0, -1, 0, 0, 1, 0]
private def et6M6 : Mat 7 := !![0, -1, 1, 0, 0, 0, 0; 1, 0, -1, 0, 1, 0, 1; -1, 1, 0, 1, -1, 1, -1; 0, 0, -1, 0, 0, 0, 1; 0, -1, 1, 0, 0, -1, 0; 0, 0, -1, 0, 1, 0, 0; 0, -1, 1, -1, 0, 0, 0]
private def et6M7 : Mat 7 := !![0, 1, -1, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 1; 1, 0, 0, 1, -1, 1, -1; 0, 0, -1, 0, 0, 0, 1; 0, -1, 1, 0, 0, -1, 0; 0, 0, -1, 0, 1, 0, 0; 0, -1, 1, -1, 0, 0, 0]
private def et6M8 : Mat 7 := !![0, 1, -1, 0, 0, 0, 0; -1, 0, 1, 0, -1, 0, 1; 1, -1, 0, 1, 1, 0, -1; 0, 0, -1, 0, 0, 0, 1; 0, 1, -1, 0, 0, 1, 0; 0, 0, 0, 0, -1, 0, 0; 0, -1, 1, -1, 0, 0, 0]
private def et6M9 : Mat 7 := !![0, 1, -1, 0, 0, 0, 0; -1, 0, 2, 0, -1, 0, -1; 1, -2, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, -1; 0, 1, -1, 0, 0, 1, 0; 0, 0, 0, 0, -1, 0, 0; 0, 1, -1, 1, 0, 0, 0]

private lemma et6_step1 : mutate 1 et6 = et6M1 := by
  ext a b; revert a b; decide
private lemma et6_step2 : mutate 2 et6M1 = et6M2 := by
  ext a b; revert a b; decide
private lemma et6_step3 : mutate 0 et6M2 = et6M3 := by
  ext a b; revert a b; decide
private lemma et6_step4 : mutate 3 et6M3 = et6M4 := by
  ext a b; revert a b; decide
private lemma et6_step5 : mutate 5 et6M4 = et6M5 := by
  ext a b; revert a b; decide
private lemma et6_step6 : mutate 2 et6M5 = et6M6 := by
  ext a b; revert a b; decide
private lemma et6_step7 : mutate 0 et6M6 = et6M7 := by
  ext a b; revert a b; decide
private lemma et6_step8 : mutate 4 et6M7 = et6M8 := by
  ext a b; revert a b; decide
private lemma et6_step9 : mutate 6 et6M8 = et6M9 := by
  ext a b; revert a b; decide

/-- `et6` is not 2-finite: a double arrow after `[1, 2, 0, 3, 5, 2, 0, 4, 6]`. -/
theorem et6_not_twoFinite : ¬ TwoFinite et6 := by
  intro h
  have h1 := h [1, 2, 0, 3, 5, 2, 0, 4, 6] 1 2
  simp only [mutateSeq_cons, mutateSeq_nil, et6_step1, et6_step2, et6_step3, et6_step4, et6_step5, et6_step6, et6_step7, et6_step8, et6_step9] at h1
  revert h1; decide

/-- The standard `et7`. -/
def et7 : Mat 8 := !![0, 1, 1, 0, 0, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]

private def et7M1 : Mat 8 := !![0, -1, 1, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]
private def et7M2 : Mat 8 := !![0, -1, -1, 1, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, -1, 0, 0, 0, 0; -1, 0, 1, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]
private def et7M3 : Mat 8 := !![0, 1, 1, -1, 0, -1, 0, 0; -1, 0, 0, 1, 0, 1, 0, 0; -1, 0, 0, 0, 0, 1, 0, 0; 1, -1, 0, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 1, -1, -1, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]
private def et7M4 : Mat 8 := !![0, 0, 1, 1, 0, -1, 0, 0; 0, 0, 0, -1, 1, 1, 0, 0; -1, 0, 0, 0, 0, 1, 0, 0; -1, 1, 0, 0, -1, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0; 1, -1, -1, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]
private def et7M5 : Mat 8 := !![0, -1, 0, 1, 0, 1, 0, 0; 1, 0, 0, -1, 1, -1, 1, 0; 0, 0, 0, 0, 0, -1, 1, 0; -1, 1, 0, 0, -1, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0; -1, 1, 1, 0, 0, 0, -1, 0; 0, -1, -1, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]
private def et7M6 : Mat 8 := !![0, -1, 0, 1, 0, 1, 0, 0; 1, 0, 0, -1, 1, 0, -1, 1; 0, 0, 0, 0, 0, 0, -1, 1; -1, 1, 0, 0, -1, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 1, 0, 0, -1, 0, -1; 0, -1, -1, 0, 0, 0, 1, 0]
private def et7M7 : Mat 8 := !![0, 1, 0, 0, 0, 1, -1, 0; -1, 0, 0, 1, -1, 0, 1, -1; 0, 0, 0, 0, 0, 0, -1, 1; 0, -1, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, 0, 0, 1, 0; 1, -1, 1, 0, 1, -1, 0, 0; 0, 1, -1, -1, 0, 0, 0, 0]
private def et7M8 : Mat 8 := !![0, -1, 0, 0, 0, -1, 1, 0; 1, 0, 0, 1, -1, 0, 0, -1; 0, 0, 0, 0, 0, 0, -1, 1; 0, -1, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, -1, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 1, 0, 1, 0, 0, 0; 0, 1, -1, -1, 0, 0, 0, 0]
private def et7M9 : Mat 8 := !![0, -1, 0, 0, 0, -1, 1, 0; 1, 0, 0, 1, -1, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, -1; 0, -1, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, -1, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, 0, -1, 0, 1, 0, 0, 1; 0, 1, 1, -1, 0, 0, -1, 0]
private def et7M10 : Mat 8 := !![0, -1, 0, 0, 0, -1, 1, 0; 1, 0, 0, 1, 1, 0, -1, -1; 0, 0, 0, 0, 0, 0, 1, -1; 0, -1, 0, 0, 0, 0, 0, 1; 0, -1, 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, 1, -1, 0, -1, 0, 0, 1; 0, 1, 1, -1, 0, 0, -1, 0]
private def et7M11 : Mat 8 := !![0, -1, 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, 1, 0, -2, 1; 0, 0, 0, -1, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, 0, -1; 0, -1, 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, 2, 0, 0, -1, 0, 0, -1; 0, -1, -1, 1, 0, 0, 1, 0]

private lemma et7_step1 : mutate 1 et7 = et7M1 := by
  ext a b; revert a b; decide
private lemma et7_step2 : mutate 2 et7M1 = et7M2 := by
  ext a b; revert a b; decide
private lemma et7_step3 : mutate 0 et7M2 = et7M3 := by
  ext a b; revert a b; decide
private lemma et7_step4 : mutate 3 et7M3 = et7M4 := by
  ext a b; revert a b; decide
private lemma et7_step5 : mutate 5 et7M4 = et7M5 := by
  ext a b; revert a b; decide
private lemma et7_step6 : mutate 6 et7M5 = et7M6 := by
  ext a b; revert a b; decide
private lemma et7_step7 : mutate 1 et7M6 = et7M7 := by
  ext a b; revert a b; decide
private lemma et7_step8 : mutate 0 et7M7 = et7M8 := by
  ext a b; revert a b; decide
private lemma et7_step9 : mutate 2 et7M8 = et7M9 := by
  ext a b; revert a b; decide
private lemma et7_step10 : mutate 4 et7M9 = et7M10 := by
  ext a b; revert a b; decide
private lemma et7_step11 : mutate 7 et7M10 = et7M11 := by
  ext a b; revert a b; decide

/-- `et7` is not 2-finite: a double arrow after `[1, 2, 0, 3, 5, 6, 1, 0, 2, 4, 7]`. -/
theorem et7_not_twoFinite : ¬ TwoFinite et7 := by
  intro h
  have h1 := h [1, 2, 0, 3, 5, 6, 1, 0, 2, 4, 7] 1 6
  simp only [mutateSeq_cons, mutateSeq_nil, et7_step1, et7_step2, et7_step3, et7_step4, et7_step5, et7_step6, et7_step7, et7_step8, et7_step9, et7_step10, et7_step11] at h1
  revert h1; decide


/-- The standard `et8`. -/
def et8 : Mat 9 := !![0, 1, 1, 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 0, 1, 0, 0; 0, 0, 0, 0, 0, -1, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 0, -1, 0]

private def et8M1 : Mat 9 := !![0, 1, 1, 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 1, 0, -1, 0, 0; 0, 0, 0, 0, -1, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 0, -1, 0]
private def et8M2 : Mat 9 := !![0, 1, 1, 0, -1, 0, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 1, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 0, -1, 0]
private def et8M3 : Mat 9 := !![0, 1, -1, 1, -1, 0, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, -1, 0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 1, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 0, -1, 0]
private def et8M4 : Mat 9 := !![0, 1, -1, 1, -1, 0, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, -1, 0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 1, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M5 : Mat 9 := !![0, -1, 1, -1, 1, 0, -1, 0, 0; 1, 0, -1, 0, -1, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 1, 0, 1, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M6 : Mat 9 := !![0, -1, 0, -1, 1, 0, 1, 0, 0; 1, 0, -1, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 1, 0, 1, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, -1, 0; 0, 0, -1, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M7 : Mat 9 := !![0, -1, 0, -1, 1, 0, 1, 0, 0; 1, 0, -1, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 1, 0, 1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, -1, 0; 0, 0, -1, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M8 : Mat 9 := !![0, 1, -1, -1, 0, 0, 1, 0, 0; -1, 0, 1, 0, 1, 0, 0, 0, 0; 1, -1, 0, 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; 0, -1, 0, 1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, -1, 0; 0, 0, -1, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M9 : Mat 9 := !![0, 1, -1, 1, -1, 0, 1, 0, 0; -1, 0, 1, 0, 1, 0, 0, 0, 0; 1, -1, 0, 0, 0, 0, -1, 1, 0; -1, 0, 0, 0, 1, 0, 0, 0, 0; 1, -1, 0, -1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, -1, 0; 0, 0, -1, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def et8M10 : Mat 9 := !![0, 1, -1, 1, -1, 0, 1, 0, 0; -1, 0, 1, 0, 1, 0, 0, 0, 0; 1, -1, 0, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, 1, 0, 0, 0, 0; 1, -1, 0, -1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 1, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 1, -1, 0]
private def et8M11 : Mat 9 := !![0, 0, -1, 0, 1, -1, 1, 0, 0; 0, 0, 1, 0, -1, 0, 0, 0, 0; 1, -1, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, 1, 0, 1, 0, 1, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 1, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 1, -1, 0]
private def et8M12 : Mat 9 := !![0, 0, -1, 0, 1, -1, 1, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0, 0; 1, 1, 0, 0, -1, 0, 0, -1, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, -1, 1, 1, 0, 1, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 1, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 1, -1, 0]
private def et8M13 : Mat 9 := !![0, 0, -1, 0, 1, -1, 1, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0, 0; 1, 1, 0, 0, -1, 0, 0, -1, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, -1, 1, 1, 0, 1, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, -1, 1, 0]
private def et8M14 : Mat 9 := !![0, 0, -1, 0, 1, -1, 1, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0, 0; 1, 1, 0, 0, -1, 0, 0, 1, -1; 0, 0, 0, 0, -1, 0, 0, 0, 0; -1, -1, 1, 1, 0, 1, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, -1, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, -1, -1, 0]
private def et8M15 : Mat 9 := !![0, 0, 1, 0, -1, 1, -1, 0, 0; 0, 0, -1, 0, 1, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 1, 1, -1; 0, 0, 0, 0, -1, 0, 0, 0, 0; 1, -1, 0, 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0, 0; 1, 0, -1, 0, 0, -1, 0, 0, 1; 0, 0, -1, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, -1, -1, 0]
private def et8M16 : Mat 9 := !![0, -1, 1, 0, 1, 1, -1, 0, 0; 1, 0, -1, 1, -1, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 1, 1, -1; 0, -1, 0, 0, 1, 0, 0, 0, 0; -1, 1, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0, 0; 1, 0, -1, 0, 0, -1, 0, 0, 1; 0, 0, -1, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0, -1, -1, 0]
private def et8M17 : Mat 9 := !![0, 0, -1, 0, 1, 1, 0, 1, 0; 0, 0, 1, 1, -1, 0, 0, 0, -1; 1, -1, 0, 0, 0, 0, -1, -1, 1; 0, -1, 0, 0, 1, 0, 0, 0, 0; -1, 1, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, -1, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0, 0, 0, 0]
private def et8M18 : Mat 9 := !![0, 0, 0, 0, 1, 1, 0, -1, 0; 0, 0, 1, 1, -1, 0, 0, 0, -1; 0, -1, 0, 0, 0, 0, -1, 1, 1; 0, -1, 0, 0, 1, 0, 0, 0, 0; -1, 1, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, -1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0, 0, 0, 0]
private def et8M19 : Mat 9 := !![0, 0, 0, 0, 1, 1, 0, -1, 0; 0, 0, -1, -1, 1, 0, 0, 0, 1; 0, 1, 0, 0, -1, 0, -1, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0, -1; -1, -1, 1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, -1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0]
private def et8M20 : Mat 9 := !![0, 0, 0, 0, 1, -1, 1, -1, 0; 0, 0, -1, -1, 1, 0, 0, 0, 1; 0, 1, 0, 0, -1, 0, -1, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0, -1; -1, -1, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, -1, 0, 0; -1, 0, 1, 0, 0, 1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0]
private def et8M21 : Mat 9 := !![0, 0, 1, 0, -1, -1, 1, -1, 0; 0, 0, 0, -1, -1, 0, 0, 0, 1; -1, 0, 0, 0, 1, 0, -1, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0, -1; 1, 1, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, -1, 0, 0; -1, 0, 1, 0, 0, 1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0]
private def et8M22 : Mat 9 := !![0, 0, 2, 0, -1, 0, -1, -1, 0; 0, 0, 0, -1, -1, 0, 0, 0, 1; -2, 0, 0, 0, 1, 0, 1, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0, -1; 1, 1, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0; 1, 0, -1, 0, 0, -1, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0]

private lemma et8_step1 : mutate 5 et8 = et8M1 := by
  ext a b; revert a b; decide
private lemma et8_step2 : mutate 4 et8M1 = et8M2 := by
  ext a b; revert a b; decide
private lemma et8_step3 : mutate 2 et8M2 = et8M3 := by
  ext a b; revert a b; decide
private lemma et8_step4 : mutate 8 et8M3 = et8M4 := by
  ext a b; revert a b; decide
private lemma et8_step5 : mutate 0 et8M4 = et8M5 := by
  ext a b; revert a b; decide
private lemma et8_step6 : mutate 6 et8M5 = et8M6 := by
  ext a b; revert a b; decide
private lemma et8_step7 : mutate 5 et8M6 = et8M7 := by
  ext a b; revert a b; decide
private lemma et8_step8 : mutate 1 et8M7 = et8M8 := by
  ext a b; revert a b; decide
private lemma et8_step9 : mutate 3 et8M8 = et8M9 := by
  ext a b; revert a b; decide
private lemma et8_step10 : mutate 7 et8M9 = et8M10 := by
  ext a b; revert a b; decide
private lemma et8_step11 : mutate 4 et8M10 = et8M11 := by
  ext a b; revert a b; decide
private lemma et8_step12 : mutate 1 et8M11 = et8M12 := by
  ext a b; revert a b; decide
private lemma et8_step13 : mutate 8 et8M12 = et8M13 := by
  ext a b; revert a b; decide
private lemma et8_step14 : mutate 7 et8M13 = et8M14 := by
  ext a b; revert a b; decide
private lemma et8_step15 : mutate 0 et8M14 = et8M15 := by
  ext a b; revert a b; decide
private lemma et8_step16 : mutate 4 et8M15 = et8M16 := by
  ext a b; revert a b; decide
private lemma et8_step17 : mutate 2 et8M16 = et8M17 := by
  ext a b; revert a b; decide
private lemma et8_step18 : mutate 7 et8M17 = et8M18 := by
  ext a b; revert a b; decide
private lemma et8_step19 : mutate 1 et8M18 = et8M19 := by
  ext a b; revert a b; decide
private lemma et8_step20 : mutate 5 et8M19 = et8M20 := by
  ext a b; revert a b; decide
private lemma et8_step21 : mutate 4 et8M20 = et8M21 := by
  ext a b; revert a b; decide
private lemma et8_step22 : mutate 6 et8M21 = et8M22 := by
  ext a b; revert a b; decide

/-- `et8` is not 2-finite: a double arrow after `[5, 4, 2, 8, 0, 6, 5, 1, 3, 7, 4, 1, 8, 7, 0, 4, 2, 7, 1, 5, 4, 6]`. -/
theorem et8_not_twoFinite : ¬ TwoFinite et8 := by
  intro h
  have h1 := h [5, 4, 2, 8, 0, 6, 5, 1, 3, 7, 4, 1, 8, 7, 0, 4, 2, 7, 1, 5, 4, 6] 0 2
  simp only [mutateSeq_cons, mutateSeq_nil, et8_step1, et8_step2, et8_step3, et8_step4, et8_step5, et8_step6, et8_step7, et8_step8, et8_step9, et8_step10, et8_step11, et8_step12, et8_step13, et8_step14, et8_step15, et8_step16, et8_step17, et8_step18, et8_step19, et8_step20, et8_step21, et8_step22] at h1
  revert h1; decide

lemma et6_isSkew : IsSkew et6 := by unfold IsSkew; decide
lemma et7_isSkew : IsSkew et7 := by unfold IsSkew; decide
lemma et8_isSkew : IsSkew et8 := by unfold IsSkew; decide

end FiniteType

end QuiverMutation
