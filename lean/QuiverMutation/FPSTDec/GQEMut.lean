import QuiverMutation.FPSTDec.GQE

/-!
# Graded mutation of level gradings

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §4.2.

A **level grading** of a quiver with level function `lam` (all arrows join levels differing by at most one) gives
degree `1` to the arrows going one level down and `0` to all others (`ldeg`). For fence quivers this is Casals'
grading `d_𝔾` of [C, §4.6] (lexicographic descent grading), and it is gauge equivalent to Casals' divide grading
`d_D` of [C, §6.4].

**`GQE.of_mut_level`**: let `B` and `μ_k B` have no double arrows, with levels adjacent along arrows for `lam` and
for `lam'` (`lam' = lam` off `k`, `|lam' k - lam k| ≤ 1`), and assume
* (H3) for arrows `i → k → j` with `lam i = lam j`: `j → i` is an arrow iff `lam i ≠ lam k`;
* (H4) if `lam' k = lam k`: either all in-neighbours of `k` are at level `lam k` and no out-neighbour is, or
  vice versa.
Then the left graded mutation at `k` of `(B, ldeg lam)` cancels all 2-cycles in balanced pairs, and the result is
gauge equivalent to `(μ_k B, ldeg lam')`.
-/

namespace QuiverMutation.FPSTDec

open FPST Matrix Tang

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level grading: arrows one level down have degree `1`. -/
def ldeg (lam : ι → ℕ) (x y : ι) : ℤ := if lam y < lam x then 1 else 0

/-- No multiple arrows. -/
def SL (B : Matrix ι ι ℤ) : Prop := ∀ x y, B x y = -1 ∨ B x y = 0 ∨ B x y = 1

/-- Arrows join vertices whose levels differ by at most one. -/
def LAdj (B : Matrix ι ι ℤ) (lam : ι → ℕ) : Prop := ∀ x y, B x y ≠ 0 → lam x ≤ lam y + 1 ∧ lam y ≤ lam x + 1

lemma toNat_of_SL {z : ℤ} (h : z = -1 ∨ z = 0 ∨ z = 1) : z.toNat = if z = 1 then 1 else 0 := by
  rcases h with rfl | rfl | rfl <;> rfl

lemma rep_prod_map (m m' : ℕ) (hm : m ≤ 1) (hm' : m' ≤ 1) (r r' : ℤ) :
    (Multiset.replicate m r ×ˢ Multiset.replicate m' r').map (fun p : ℤ × ℤ => p.1 + p.2) =
      Multiset.replicate (m * m') (r + r') := by
  interval_cases m <;> interval_cases m' <;> simp

/-- The degrees after the left graded pre-mutation at `k`, before cancellation. -/
def d1 (lam : ι → ℕ) (k x y : ι) : ℤ :=
  if x = k then 1 - ldeg lam y x else if y = k then -ldeg lam k x else ldeg lam x y

section pmut

variable (B : Matrix ι ι ℤ) (hB : GIsSkew B) (lam lam' : ι → ℕ) (k : ι)

/-- The family of cancelled balanced pairs. -/
def Pf (x y : ι) : Multiset ℤ :=
  if x ≠ k ∧ y ≠ k ∧ B x k = 1 ∧ B k y = 1 ∧ B y x = 1 then {ldeg lam x k + ldeg lam k y} else 0

/-- The left pre-mutation entries, on `ι`. -/
def preE (x y : ι) : Multiset ℤ :=
  if x = k then (Multiset.replicate (B y k).toNat (ldeg lam y k)).map (fun r => 1 - r)
  else if y = k then (Multiset.replicate (B k x).toNat (ldeg lam k x)).map (fun r => -r)
  else Multiset.replicate (B x y).toNat (ldeg lam x y) +
    (Multiset.replicate (B x k).toNat (ldeg lam x k) ×ˢ Multiset.replicate (B k y).toNat (ldeg lam k y)).map
      (fun p : ℤ × ℤ => p.1 + p.2)

include hB in
lemma preE_eq (hSL : SL B) (hSL' : SL (gmutate k B)) (hadj : LAdj B lam) (hadj' : LAdj (gmutate k B) lam')
    (hlam : ∀ x, x ≠ k → lam' x = lam x)
    (H3 : ∀ i j, B i k = 1 → B k j = 1 → lam i = lam j → (B j i = 1 ↔ lam i ≠ lam k)) (x y : ι) :
    preE B lam k x y = Multiset.replicate (gmutate k B x y).toNat (d1 lam k x y) + Pf B lam k x y +
      (Pf B lam k y x).map (fun r => 1 - r) := by
  have hkk : B k k = 0 := hB.diag k
  by_cases hx : x = k
  · rw [hx]
    have hPf1 : Pf B lam k k y = 0 := by unfold Pf; rw [if_neg (by tauto)]
    by_cases hy : y = k
    · rw [hy]
      have hPf2 : Pf B lam k k k = 0 := by unfold Pf; rw [if_neg (by tauto)]
      simp only [preE, if_true, hkk, Int.toNat_zero, Multiset.replicate_zero, Multiset.map_zero, gmutate,
        true_or, neg_zero, hPf2, add_zero]
    · have hPf3 : Pf B lam k y k = 0 := by unfold Pf; rw [if_neg (by tauto)]
      simp only [preE, if_true, gmutate, true_or, d1, hPf1, hPf3, Multiset.map_zero, add_zero,
        Multiset.map_replicate]
      rw [hB k y]
  · by_cases hy : y = k
    · rw [hy]
      have hPf1 : Pf B lam k x k = 0 := by unfold Pf; rw [if_neg (by tauto)]
      have hPf3 : Pf B lam k k x = 0 := by unfold Pf; rw [if_neg (by tauto)]
      simp only [preE, if_neg hx, if_true, gmutate, or_true, d1, hPf1, hPf3, Multiset.map_zero, add_zero,
        Multiset.map_replicate]
      rw [hB x k]
    · -- both different from `k`
      have hm : gmutate k B x y = B x y + pos (B x k) * pos (B k y) - pos (-B x k) * pos (-B k y) := by
        simp [gmutate, hx, hy]
      have hd1 : d1 lam k x y = ldeg lam x y := by simp [d1, hx, hy]
      simp only [preE, if_neg hx, if_neg hy, hd1]
      have s1 := hSL x k; have s2 := hSL k y; have s3 := hSL x y; have s3' := hSL' x y
      rw [toNat_of_SL s1, toNat_of_SL s2, toNat_of_SL s3, toNat_of_SL s3']
      rw [rep_prod_map _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)]
      have hyx : B y x = -B x y := hB x y
      have hkx : B k x = -B x k := hB x k
      have hyk : B y k = -B k y := hB k y
      rcases s1 with h1 | h1 | h1 <;> rcases s2 with h2 | h2 | h2
      · -- `y → k → x`: composite in the opposite direction
        have hm' : gmutate k B x y = B x y - 1 := by rw [hm, h1, h2]; simp [pos]
        rw [hm'] at s3' ⊢
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hP1]
        rcases s3 with h3 | h3 | h3
        · omega
        · have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
          rw [hP2, h3]; simp [h1, h2]
        · have hP2 : Pf B lam k y x = {ldeg lam y k + ldeg lam k x} := by
            unfold Pf; rw [if_pos ⟨hy, hx, by omega, by omega, h3⟩]
          rw [hP2, h3]
          have key : ldeg lam x y = 1 - (ldeg lam y k + ldeg lam k x) := by
            have a1 := hadj y k (by omega); have a2 := hadj k x (by omega); have a3 := hadj x y (by omega)
            have h3' := H3 y x (by omega) (by omega)
            unfold ldeg
            by_cases e1 : lam y = lam x
            · have := (h3' e1).mp (by omega)
              split_ifs <;> omega
            · split_ifs <;> omega
          simp [h1, h2, key]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · have hm' : gmutate k B x y = B x y := by rw [hm, h1, h2]; simp [pos]
        have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hm', hP1, hP2]; simp [h1, h2]
      · -- `x → k → y`: composite `x → y`
        have hm' : gmutate k B x y = B x y + 1 := by rw [hm, h1, h2]; simp [pos]
        rw [hm'] at s3' ⊢
        have hP2 : Pf B lam k y x = 0 := by unfold Pf; rw [if_neg (by omega)]
        rw [hP2, Multiset.map_zero, add_zero]
        simp only [h1, h2, if_true, mul_one, Multiset.replicate_one]
        rcases s3 with h3 | h3 | h3
        · have hP1 : Pf B lam k x y = {ldeg lam x k + ldeg lam k y} := by
            unfold Pf; rw [if_pos ⟨hx, hy, h1, h2, by omega⟩]
          rw [hP1, h3]; simp
        · have hP1 : Pf B lam k x y = 0 := by unfold Pf; rw [if_neg (by omega)]
          rw [hP1, h3]
          have key : ldeg lam x k + ldeg lam k y = ldeg lam x y := by
            have a1 := hadj x k (by omega); have a2 := hadj k y (by omega)
            have a3 := hadj' x y (by omega)
            rw [hlam x hx, hlam y hy] at a3
            have h3' := H3 x y h1 h2
            unfold ldeg
            by_cases e1 : lam x = lam y
            · have h4 := h3' e1
              have : ¬ lam x ≠ lam k := fun h => by have := h4.mpr h; omega
              split_ifs <;> omega
            · split_ifs <;> omega
          simp [key]
        · omega

end pmut

/-- **Graded mutation of a level grading** (see the module docstring). -/
theorem GQE.of_mut_level (B : Matrix ι ι ℤ) (hB : GIsSkew B) (lam lam' : ι → ℕ) (k : ι)
    (hlam : ∀ x, x ≠ k → lam' x = lam x) (hk : lam' k ≤ lam k + 1 ∧ lam k ≤ lam' k + 1)
    (hSL : SL B) (hSL' : SL (gmutate k B)) (hadj : LAdj B lam) (hadj' : LAdj (gmutate k B) lam')
    (H3 : ∀ i j, B i k = 1 → B k j = 1 → lam i = lam j → (B j i = 1 ↔ lam i ≠ lam k))
    (H4 : lam' k = lam k → ((∀ i, B i k = 1 → lam i = lam k) ∧ (∀ j, B k j = 1 → lam j ≠ lam k)) ∨
      ((∀ i, B i k = 1 → lam i ≠ lam k) ∧ (∀ j, B k j = 1 → lam j = lam k))) :
    GQE B (ldeg lam) (gmutate k B) (ldeg lam') := by
  have hB' : GIsSkew (gmutate k B) := hB.gmutate k
  -- step 1: the graded mutation itself
  have step1 : GQE B (ldeg lam) (gmutate k B) (d1 lam k) := by
    let e := Fintype.equivFin ι
    refine ⟨_, e, e, hB, hB', Relation.EqvGen.rel _ _ (GradedStep.mutL (k := e k) ?_)⟩
    refine ⟨fun i j => Pf B lam k (e.symm i) (e.symm j), fun i j => ?_⟩
    have := preE_eq B hB lam lam' k hSL hSL' hadj hadj' hlam H3 (e.symm i) (e.symm j)
    simp only [preMutDegL, toGQ, pairsDeg, Equiv.symm_apply_apply]
    rw [← add_assoc]
    convert this using 1
    have hik : (i = e k) ↔ (e.symm i = k) := ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
    have hjk : (j = e k) ↔ (e.symm j = k) := ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
    simp only [preE, hik, hjk]
  -- step 2: a gauge at `k`
  have step2 : ∃ c : ℤ, ∀ x y, 0 < gmutate k B x y →
      ldeg lam' x y = d1 lam k x y + ((if y = k then c else 0) - (if x = k then c else 0)) := by
    have hcase : ∀ c : ℤ, (∀ i, B i k = 1 → ldeg lam' k i = 1 - ldeg lam i k - c) →
        (∀ j, B k j = 1 → ldeg lam' j k = -ldeg lam k j + c) →
        ∀ x y, 0 < gmutate k B x y →
          ldeg lam' x y = d1 lam k x y + ((if y = k then c else 0) - (if x = k then c else 0)) := by
      intro c hin hout x y hxy
      by_cases hx : x = k
      · rw [hx] at hxy ⊢
        by_cases hy : y = k
        · rw [hy] at hxy; simp [gmutate, hB.diag] at hxy
        · have hb : B y k = 1 := by
            have : gmutate k B k y = -B k y := by simp [gmutate]
            rw [this, ← hB k y] at hxy; rcases hSL y k with h | h | h <;> omega
          rw [hin y hb]; simp [d1, hy]; ring
      · by_cases hy : y = k
        · rw [hy] at hxy ⊢
          have hb : B k x = 1 := by
            have : gmutate k B x k = -B x k := by simp [gmutate]
            rw [this, ← hB x k] at hxy; rcases hSL k x with h | h | h <;> omega
          rw [hout x hb]; simp [d1, hx]
        · simp only [d1, hx, hy, if_false, sub_self, add_zero, ldeg, hlam x hx, hlam y hy]
    have lin : ∀ i, B i k = 1 → lam i ≤ lam k + 1 ∧ lam k ≤ lam i + 1 ∧ lam i ≤ lam' k + 1 ∧
        lam' k ≤ lam i + 1 ∧ lam' i = lam i := by
      intro i hi
      have a1 := hadj i k (by omega)
      have a2 := hadj' k i (by
        have : gmutate k B k i = -B k i := by simp [gmutate]
        rw [this, hB i k, neg_neg]; omega)
      have hik := hlam i (by rintro rfl; rw [hB.diag] at hi; omega)
      rw [hik] at a2
      omega
    have lout : ∀ j, B k j = 1 → lam j ≤ lam k + 1 ∧ lam k ≤ lam j + 1 ∧ lam j ≤ lam' k + 1 ∧
        lam' k ≤ lam j + 1 ∧ lam' j = lam j := by
      intro j hj
      have a1 := hadj k j (by omega)
      have a2 := hadj' j k (by
        have : gmutate k B j k = -B j k := by simp [gmutate]
        rw [this, hB k j, neg_neg]; omega)
      have hjk := hlam j (by rintro rfl; rw [hB.diag] at hj; omega)
      rw [hjk] at a2
      omega
    by_cases hup : lam' k = lam k + 1
    · refine ⟨0, hcase 0 (fun i hi => ?_) (fun j hj => ?_)⟩
      · have := lin i hi; unfold ldeg; split_ifs <;> omega
      · have := lout j hj; unfold ldeg; split_ifs <;> omega
    · by_cases hdn : lam' k + 1 = lam k
      · refine ⟨1, hcase 1 (fun i hi => ?_) (fun j hj => ?_)⟩
        · have := lin i hi; unfold ldeg; split_ifs <;> omega
        · have := lout j hj; unfold ldeg; split_ifs <;> omega
      · have heq : lam' k = lam k := by omega
        rcases H4 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨1, hcase 1 (fun i hi => ?_) (fun j hj => ?_)⟩
          · have := lin i hi; have := h1 i hi; unfold ldeg; split_ifs <;> omega
          · have := lout j hj; have := h2 j hj; unfold ldeg; split_ifs <;> omega
        · refine ⟨0, hcase 0 (fun i hi => ?_) (fun j hj => ?_)⟩
          · have := lin i hi; have := h1 i hi; unfold ldeg; split_ifs <;> omega
          · have := lout j hj; have := h2 j hj; unfold ldeg; split_ifs <;> omega
  obtain ⟨c, hc⟩ := step2
  exact step1.trans (GQE.of_gauge hB' (fun z => if z = k then c else 0) hc)

end QuiverMutation.FPSTDec
