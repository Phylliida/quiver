import QuiverMutation.FiniteType.Leaf

/-!
# Leaves on `D_n` (FZFT, milestone M6)

`leafQ D n u` (`n ≥ 4`): `u = 0` gives `D_{n+1}`; `u = n - 3` (the branch point) contains `D̃₄`; the short arms
`u ∈ {n-2, n-1}` give `D₅` (`n = 4`), `E_{n+1}` (`5 ≤ n ≤ 7`) or contain `Ẽ₈` (`n ≥ 8`); the interior of the
long arm `1 ≤ u ≤ n - 4` contains `D̃_{n-u+1}`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

/-! ### Type `D` -/

section TypeD

open FPSTData

lemma val_finRotate_symm (n : ℕ) (i : Fin (n + 1)) :
    (((finRotate (n + 1)).symm i : Fin (n + 1)) : ℕ) = if (i : ℕ) = 0 then n else i - 1 := by
  have h := (finRotate (n + 1)).apply_symm_apply i
  generalize hj : (finRotate (n + 1)).symm i = j at h
  have hjl := j.isLt
  have := congrArg Fin.val h
  rw [coe_finRotate] at this
  by_cases h1 : j = Fin.last n
  · rw [if_pos h1] at this
    rw [if_pos this.symm, h1, Fin.val_last]
  · rw [if_neg h1] at this
    have : (j : ℕ) ≠ n := fun e => h1 (Fin.ext (by simp [e]))
    rw [if_neg (by omega)]; omega

lemma val_finRotate_symm_cases (n : ℕ) (i : Fin (n + 1)) :
    ((i : ℕ) = 0 ∧ (((finRotate (n + 1)).symm i : Fin (n + 1)) : ℕ) = n) ∨
    ((i : ℕ) ≠ 0 ∧ (((finRotate (n + 1)).symm i : Fin (n + 1)) : ℕ) = i - 1) := by
  rw [val_finRotate_symm]; split_ifs with h <;> simp [h]

lemma val_swap_cases {k : ℕ} (a b x : Fin k) :
    ((x : ℕ) = a ∧ ((Equiv.swap a b x : Fin k) : ℕ) = b) ∨
    ((x : ℕ) ≠ a ∧ (x : ℕ) = b ∧ ((Equiv.swap a b x : Fin k) : ℕ) = a) ∨
    ((x : ℕ) ≠ a ∧ (x : ℕ) ≠ b ∧ ((Equiv.swap a b x : Fin k) : ℕ) = x) := by
  by_cases h1 : x = a
  · subst h1; left; exact ⟨rfl, by rw [Equiv.swap_apply_left]⟩
  · by_cases h2 : x = b
    · subst h2; right; left
      exact ⟨fun e => h1 (Fin.ext e), rfl, by rw [Equiv.swap_apply_right]⟩
    · right; right
      exact ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e), by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]⟩

lemma abs_dtil (m : ℕ) (i j : Fin (m + 1)) :
    |dtil m i j| = if adjDt m i j ∨ adjDt m j i then 1 else 0 := by
  unfold dtil; split_ifs <;> simp_all

set_option maxHeartbeats 4000000 in
/-- `u = 0`: `D_{n+1}`. -/
lemma abs_leafQ_D_zero (n : ℕ) (hn : 4 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .D n ⟨0, by omega⟩ ((finRotate (n + 1)).symm i) ((finRotate (n + 1)).symm j)| =
      |DynkinFamily.D.quiver (n + 1) i j| := by
  rw [abs_leafQ, abs_quiver]
  refine if_congr ?_ rfl rfl
  have := i.isLt; have := j.isLt
  rcases val_finRotate_symm_cases n i with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases val_finRotate_symm_cases n j with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rw [e1, e2] <;> simp only [grL, gr, adjD, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, iff_true, true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true] <;> omega

set_option maxHeartbeats 4000000 in
/-- The two short arms of `D_n` are exchanged by `n-2 ↔ n-1`. -/
lemma abs_leafQ_D_swap (n : ℕ) (hn : 4 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .D n ⟨n - 1, by omega⟩ (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ i)
        (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ j)| =
      |leafQ .D n ⟨n - 2, by omega⟩ i j| := by
  rw [abs_leafQ, abs_leafQ]
  refine if_congr ?_ rfl rfl
  have := i.isLt; have := j.isLt
  rcases val_swap_cases (⟨n - 2, by omega⟩ : Fin (n + 1)) ⟨n - 1, by omega⟩ i with
    ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, h1', e1⟩ <;>
  rcases val_swap_cases (⟨n - 2, by omega⟩ : Fin (n + 1)) ⟨n - 1, by omega⟩ j with
    ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ | ⟨h2, h2', e2⟩ <;>
  rw [e1, e2] <;> simp only [grL, gr, adjD, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, iff_true, true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true] at * <;> omega

set_option maxHeartbeats 4000000 in
/-- `u = n - 2`, `n ≥ 5`: `E_{n+1}` (exchange `n - 1 ↔ n`). -/
lemma abs_leafQ_D_E (n : ℕ) (hn : 5 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .D n ⟨n - 2, by omega⟩ (Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) i)
        (Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n) j)| = |DynkinFamily.E.quiver (n + 1) i j| := by
  rw [abs_leafQ, abs_quiver]
  refine if_congr ?_ rfl rfl
  have := i.isLt; have := j.isLt
  rcases val_swap_cases (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) i with
    ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, h1', e1⟩ <;>
  rcases val_swap_cases (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) j with
    ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ | ⟨h2, h2', e2⟩ <;>
  rw [e1, e2] <;> simp only [grL, gr, adjD, adjE, Fin.val_last, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, iff_true, true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true] at * <;> omega

/-- The relabelling of `D₄` with a leaf at `2` as `D₅`. -/
def permD4 : Equiv.Perm (Fin 5) where
  toFun := ![4, 2, 1, 0, 3]
  invFun := ![3, 2, 1, 4, 0]
  left_inv := by decide
  right_inv := by decide

/-- `u = 2` on `D₄`: `D₅` (concrete). -/
lemma abs_leafQ_D4 (i j : Fin 5) :
    |leafQ .D 4 ⟨2, by omega⟩ (permD4 i) (permD4 j)| = |DynkinFamily.D.quiver 5 i j| := by
  revert i j; decide

/-- The `D̃₄` at the branch point of `D_n` (`u = n - 3`). -/
def fD4 (n : ℕ) (h : 4 ≤ n) : Fin 5 → Fin (n + 1) :=
  ![⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩, ⟨n, by omega⟩]

lemma fD4_inj (n : ℕ) (h : 4 ≤ n) : Function.Injective (fD4 n h) := by
  intro a b hab
  have := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp [fD4] at this ⊢ <;> omega

lemma fD4_abs (n : ℕ) (h : 4 ≤ n) (i j : Fin 5) :
    |dtil 4 i j| = |leafQ .D n ⟨n - 3, by omega⟩ (fD4 n h i) (fD4 n h j)| := by
  rw [abs_leafQ, abs_dtil]
  fin_cases i <;> fin_cases j <;> simp [fD4, grL, gr, adjD, adjDt] <;> omega

/-- The `Ẽ₈` in `D_n` with a leaf at `n - 2` (`n ≥ 8`), centre `n - 3`. -/
def fE8D (n : ℕ) (h : 8 ≤ n) : Fin 9 → Fin (n + 1) :=
  ![⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n, by omega⟩, ⟨n - 4, by omega⟩,
    ⟨n - 5, by omega⟩, ⟨n - 6, by omega⟩, ⟨n - 7, by omega⟩, ⟨n - 8, by omega⟩]

lemma fE8D_inj (n : ℕ) (h : 8 ≤ n) : Function.Injective (fE8D n h) := by
  intro a b hab
  have := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp [fE8D] at this ⊢ <;> omega

set_option maxHeartbeats 1000000 in
lemma fE8D_abs (n : ℕ) (h : 8 ≤ n) (i j : Fin 9) :
    |et8 i j| = |leafQ .D n ⟨n - 2, by omega⟩ (fE8D n h i) (fE8D n h j)| := by
  rw [abs_leafQ]
  fin_cases i <;> fin_cases j <;> simp [fE8D, grL, gr, adjD, et8] <;> omega

/-- The labels of `D̃_{n-u+1}` inside `D_n` with a leaf at `1 ≤ u ≤ n - 4`. -/
def fvDt (n u x : ℕ) : ℕ :=
  if x = 0 then u - 1 else if x = 1 then n else if x ≤ n - u - 1 then u + x - 2 else
    if x = n - u then n - 2 else n - 1

lemma fvDt_cases (n u x : ℕ) :
    (x = 0 ∧ fvDt n u x = u - 1) ∨ (x = 1 ∧ fvDt n u x = n) ∨
    (2 ≤ x ∧ x ≤ n - u - 1 ∧ fvDt n u x = u + x - 2) ∨ (n - u - 1 < x ∧ x = n - u ∧ fvDt n u x = n - 2) ∨
    (n - u - 1 < x ∧ x ≠ n - u ∧ 2 ≤ x ∧ fvDt n u x = n - 1) := by
  unfold fvDt; split_ifs <;> omega

/-- The `D̃_{n-u+1}` inside `D_n` with a leaf at `1 ≤ u ≤ n - 4`: leaves `u - 1`, `n` at `u`, the path
`u, …, n - 3`, leaves `n - 2`, `n - 1` at `n - 3`. -/
def fDt (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 4 ≤ n) : Fin (n - u + 1 + 1) → Fin (n + 1) := fun x =>
  ⟨fvDt n u x, by unfold fvDt; split_ifs <;> omega⟩

lemma fDt_inj (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 4 ≤ n) : Function.Injective (fDt n u h1 h2) := by
  intro a b hab
  have hv : fvDt n u a = fvDt n u b := congrArg Fin.val hab
  have := a.isLt; have := b.isLt
  apply Fin.ext
  rcases fvDt_cases n u a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ha'', ea⟩ <;>
  rcases fvDt_cases n u b with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', hb'', eb⟩ <;>
  rw [ea, eb] at hv <;> omega

set_option maxHeartbeats 4000000 in
lemma fDt_key (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 4 ≤ n) (x y : ℕ) (hx : x < n - u + 1 + 1)
    (hy : y < n - u + 1 + 1) :
    (adjDt (n - u + 1) x y ∨ adjDt (n - u + 1) y x) ↔ grL .D n u (fvDt n u x) (fvDt n u y) := by
  rcases fvDt_cases n u x with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ea⟩ | ⟨ha, ha', ha'', ea⟩ <;>
  rcases fvDt_cases n u y with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', eb⟩ | ⟨hb, hb', hb'', eb⟩ <;>
  rw [ea, eb] <;> simp only [adjDt, grL, gr, adjD, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, iff_true, true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true] <;> omega

lemma fDt_abs (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 4 ≤ n) (i j : Fin (n - u + 1 + 1)) :
    |dtil (n - u + 1) i j| = |leafQ .D n ⟨u, by omega⟩ (fDt n u h1 h2 i) (fDt n u h1 h2 j)| := by
  rw [abs_leafQ, abs_dtil]
  exact if_congr (fDt_key n u h1 h2 i j i.isLt j.isLt) rfl rfl

/-- **Leaves on `D_n`.** -/
theorem leaf_classify_D (n : ℕ) (hn : 4 ≤ n) (u : Fin n) (h2 : TwoFinite (leafQ .D n u)) :
    ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ MutEquiv (leafQ .D n u) (Y.quiver (n + 1)) := by
  have hs := leafQ_isSkew .D n u
  have ha := leafQ_isAcyclic .D n u
  have hun := u.isLt
  by_cases e0 : (u : ℕ) = 0
  · have hu' : u = ⟨0, by omega⟩ := Fin.ext e0
    rw [hu'] at h2 hs ha ⊢
    exact ⟨.D, by simp only [DynkinFamily.Valid]; omega,
      good_of_relabel hs ha h2 (DynkinFamily.quiver_isSkew _ _) _ (abs_leafQ_D_zero n hn)⟩
  by_cases e3 : (u : ℕ) = n - 3
  · have hu' : u = ⟨n - 3, by omega⟩ := Fin.ext e3
    rw [hu'] at h2 hs ha
    exact absurd h2 (bad_of_embed hs ha (dtil_isSkew 4) (dtil_not_twoFinite 4 le_rfl) (fD4_inj n hn)
      (fD4_abs n hn))
  -- the short arms: reduce `u = n - 1` to `u = n - 2`
  have short : TwoFinite (leafQ .D n ⟨n - 2, by omega⟩) →
      ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ MutEquiv (leafQ .D n ⟨n - 2, by omega⟩) (Y.quiver (n + 1)) := by
    intro h2'
    have hs' := leafQ_isSkew .D n ⟨n - 2, by omega⟩
    have ha' := leafQ_isAcyclic .D n ⟨n - 2, by omega⟩
    by_cases h8 : 8 ≤ n
    · exact absurd h2' (bad_of_embed hs' ha' et8_isSkew et8_not_twoFinite (fE8D_inj n h8) (fE8D_abs n h8))
    by_cases h5 : 5 ≤ n
    · exact ⟨.E, by simp only [DynkinFamily.Valid]; omega,
        good_of_relabel hs' ha' h2' (DynkinFamily.quiver_isSkew _ _) _ (abs_leafQ_D_E n h5)⟩
    · obtain rfl : n = 4 := by omega
      exact ⟨.D, by simp only [DynkinFamily.Valid]; omega,
        good_of_relabel hs' ha' h2' (DynkinFamily.quiver_isSkew _ _) _ abs_leafQ_D4⟩
  by_cases e2 : (u : ℕ) = n - 2
  · have hu' : u = ⟨n - 2, by omega⟩ := Fin.ext e2
    rw [hu'] at h2 ⊢
    exact short h2
  by_cases e1 : (u : ℕ) = n - 1
  · have hu' : u = ⟨n - 1, by omega⟩ := Fin.ext e1
    rw [hu'] at h2 hs ha ⊢
    have hrel := abs_leafQ_D_swap n hn
    obtain ⟨Y, hY, hm⟩ := short (twoFinite_of_relabel hs ha h2 (leafQ_isSkew _ _ _) _ hrel)
    exact ⟨Y, hY, (good_of_relabel hs ha h2 (leafQ_isSkew _ _ _) _ hrel).trans hm⟩
  -- interior of the long arm: `D̃_{n-u+1}`
  exact absurd h2 (bad_of_embed hs ha (dtil_isSkew _) (dtil_not_twoFinite (n - u + 1) (by omega))
    (fDt_inj n u (by omega) (by omega)) (fDt_abs n u (by omega) (by omega)))

end TypeD

end FiniteType

end QuiverMutation
