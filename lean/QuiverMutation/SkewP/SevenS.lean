import QuiverMutation.SkewP.SevenCoreS
import QuiverMutation.ProperOrders

/-!
# Seed orders lie in `Λ`, skew-symmetrizable: Theorem P (SKEWP, M3)

Symmetrizable version of the cycle argument of `SevenCycles.lean` (Seven's chordless-cycle argument with signs,
[Seven, Lemmas 3.2, 3.3], Proc. AMS 143 (2015), arXiv:1201.4270). The argument only sees the signs of the
exchange matrix and of Seven's companion, so it is run on the skew-symmetric matrices `BT d Q₀ ks = D B^t`
(same sign pattern as `B^t`) and `aTS` (`SevenCoreS.lean`). The section `Cycles` below is the library's,
with `(seedOf Q₀ ks).B ↦ BT d Q₀ ks` and `aT ↦ aTS`.

* `cntA_chordlessS`: on every chordless cycle of `D B^t` the signed count of edges with `a > 0` is `1`, `-1` or `0`
  according as the cycle is forward oriented, backward oriented or neither.
* **`neville_fnS_st`**: for every seed of an upper labelled skew-symmetrizable `Q₀`, the Speyer–Thomas order `σ`
  (`χ₀(c_{σ a}, c_{σ b}) = U(B^t, σ)` with symmetrizer `d`) lies in `Λ(B^t)`.
* **`thmPS_st`** (Theorem P, corollary form): every order `o` with `χ₀(c_{o a}, c_{o b}) = U(B^t, o)` lies in
  `Λ(B^t)`.

Neville–Thomas's main theorem is not used. Staged on `STAllS` (suffix `_st`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ}

section Cycles

variable {d : Fin n → ℤ} {Q0 : Mat n} (hST : STAllS) (hsz : IsSymz d Q0) (hup : UpperLabelled Q0)
include hST hsz hup

/-- Edges of the cycle away from `k = w last` keep `b` and `a`. -/
lemma away_edgeS {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (BT d Q0 ks) w) {j : Fin (m + 1)} (hj : j ≠ Fin.last m) :
    (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.castSucc j))
        (w (Fin.castSucc (finRotate (m + 1) j))) =
      (BT d Q0 ks) (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) ∧
    aTS d Q0 (ks ++ [w (Fin.last (m + 1))]) (w (Fin.castSucc j))
        (w (Fin.castSucc (finRotate (m + 1) j))) =
      aTS d Q0 ks (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) := by
  have hjv := Fin.val_lt_last hj
  have hrv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
  apply edge_unchangedS hST hsz hup ks
  · exact fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
  · exact fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  · by_cases hj0 : (j : ℕ) = 0
    · right
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero, hrv] <;> omega
    · left
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero] <;> omega

/-- **Reduction**: removing an interior vertex `(w (Fin.last (m + 1))) = w last` by mutating at it. -/
theorem reduce_lastS {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (BT d Q0 ks) w)
    (hint : interiorAt (BT d Q0 ks) w (Fin.last (m + 1))) :
    IsChordlessCycle (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (fun j => w (Fin.castSucc j)) ∧
    expV (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (fun j => w (Fin.castSucc j)) =
      expV (BT d Q0 ks) w ∧
    cntA (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (aTS d Q0 (ks ++ [w (Fin.last (m + 1))]))
      (fun j => w (Fin.castSucc j)) = cntA (BT d Q0 ks) (aTS d Q0 ks) w := by
  have hBskew : IsSkew (BT d Q0 ks) := BT_skew hsz ks
  have hB'skew : IsSkew (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) := BT_skew hsz (ks ++ [(w (Fin.last (m + 1)))])
  unfold interiorAt at hint
  rw [last_sub_one, Fin.last_add_one] at hint
  have hP0 : (Fin.castSucc (Fin.last m)) ≠ 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_zero]; omega
  have hwP0 : w (Fin.castSucc (Fin.last m)) ≠ w 0 := fun e => hP0 (hw.inj e)
  have hPq : (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w 0) = 0 := by
    refine hw.chordless (Fin.castSucc (Fin.last m)) 0 hP0 ?_ ?_
    · rw [rot_castSucc_last]; simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · rw [finRotate_apply, zero_add]
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_one]; omega
  have hcore : (0 < (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.castSucc (Fin.last m))) (w 0) ↔ 0 < (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1)))) ∧ ((BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.castSucc (Fin.last m))) (w 0) < 0 ↔ (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) < 0) ∧
      edgeT (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (aTS d Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.last m))) (w 0) =
        edgeT (BT d Q0 ks) (aTS d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) + edgeT (BT d Q0 ks) (aTS d Q0 ks) (w (Fin.last (m + 1))) (w 0) := by
    rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hb, hi⟩ := reduce_coreS hST hsz hup ks (w (Fin.last (m + 1))) h1 h2 hPq hwP0
      have hpos : 0 < (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.castSucc (Fin.last m))) (w 0) := hb
      refine ⟨⟨fun _ => h1, fun _ => hpos⟩,
        ⟨fun h => absurd h (not_lt.2 hpos.le), fun h => absurd h (not_lt.2 h1.le)⟩, ?_⟩
      rw [edgeT_pos hpos, edgeT_pos h1, edgeT_pos h2]; exact hi
    · have h1' : 0 < (BT d Q0 ks) (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) := by rw [hBskew]; linarith
      have h2' : 0 < (BT d Q0 ks) (w 0) (w (Fin.last (m + 1))) := by rw [hBskew]; linarith
      have hqp : (BT d Q0 ks) (w 0) (w (Fin.castSucc (Fin.last m))) = 0 := by rw [hBskew, hPq]; simp
      obtain ⟨hb, hi⟩ := reduce_coreS hST hsz hup ks (w (Fin.last (m + 1))) h2' h1' hqp hwP0.symm
      have hneg : (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.castSucc (Fin.last m))) (w 0) < 0 := by
        rw [hB'skew]; exact neg_neg_of_pos hb
      refine ⟨⟨fun h => absurd h (not_lt.2 hneg.le), fun h => absurd h (not_lt.2 h1.le)⟩,
        ⟨fun _ => h1, fun _ => hneg⟩, ?_⟩
      rw [edgeT_neg hneg, edgeT_neg h1, edgeT_neg h2, aTS_symm hsz (ks ++ [(w (Fin.last (m + 1)))]) (w (Fin.castSucc (Fin.last m))) (w 0),
        aTS_symm hsz ks (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))), aTS_symm hsz ks (w (Fin.last (m + 1))) (w 0), hi]
      ring
  have hadjP : (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) ≠ 0 := by have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
  refine ⟨⟨by omega, hw.inj.comp (Fin.castSucc_injective _), fun j => ?_,
    fun i j hij h1 h2 => ?_⟩, ?_, ?_⟩
  · -- adjacency
    by_cases hj : j = Fin.last m
    · subst hj
      simp only [finRotate_last, Fin.castSucc_zero]
      rcases lt_or_gt_of_ne hadjP with h | h
      · exact (hcore.2.1.2 h).ne
      · exact (hcore.1.2 h).ne'
    · try dsimp only
      rw [(away_edgeS hST hsz hup hm ks hw hj).1]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · -- chords
    try dsimp only
    have hc2 : ∀ i j : Fin (m + 1), j ≠ finRotate (m + 1) i →
        Fin.castSucc j ≠ finRotate (m + 1 + 1) (Fin.castSucc i) := by
      intro i j h
      by_cases hi : i = Fin.last m
      · subst hi; rw [rot_castSucc_last]; exact (Fin.castSucc_lt_last j).ne
      · rw [rot_castSucc hi]; exact fun e => h (Fin.castSucc_injective _ e)
    have hBij : (BT d Q0 ks) (w (Fin.castSucc i)) (w (Fin.castSucc j)) = 0 :=
      hw.chordless _ _ (fun e => hij (Fin.castSucc_injective _ e)) (hc2 i j h1)
        (hc2 j i h2)
    have hiL : w (Fin.castSucc i) ≠ (w (Fin.last (m + 1))) := fun e => (Fin.castSucc_lt_last i).ne (hw.inj e)
    have hjL : w (Fin.castSucc j) ≠ (w (Fin.last (m + 1))) := fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
    by_cases hA : (BT d Q0 ks) (w (Fin.last (m + 1))) (w (Fin.castSucc i)) = 0
    · rw [(edge_unchangedS hST hsz hup ks (w (Fin.last (m + 1))) hiL hjL (Or.inl hA)).1, hBij]
    by_cases hA' : (BT d Q0 ks) (w (Fin.last (m + 1))) (w (Fin.castSucc j)) = 0
    · rw [(edge_unchangedS hST hsz hup ks (w (Fin.last (m + 1))) hiL hjL (Or.inr hA')).1, hBij]
    exfalso
    have hi' : Fin.castSucc i = 0 ∨ Fin.castSucc i = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA (nonadj_last hw (Fin.castSucc_lt_last i).ne hc.1 hc.2)
    have hj' : Fin.castSucc j = 0 ∨ Fin.castSucc j = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA' (nonadj_last hw (Fin.castSucc_lt_last j).ne hc.1 hc.2)
    have hz : ∀ x : Fin (m + 1), Fin.castSucc x = 0 → x = 0 := fun x hx =>
      Fin.castSucc_injective _ (by rw [hx, Fin.castSucc_zero])
    have hl : ∀ x : Fin (m + 1), Fin.castSucc x = (Fin.castSucc (Fin.last m)) → x = Fin.last m := fun x hx =>
      Fin.castSucc_injective _ hx
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
    · rw [hz i hi', hl j hj', finRotate_last] at h2; exact h2 rfl
    · rw [hl i hi', hz j hj', finRotate_last] at h1; exact h1 rfl
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
  · -- orientation
    have hfwd : IsFwd (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (fun j => w (Fin.castSucc j)) ↔ IsFwd (BT d Q0 ks) w := by
      unfold IsFwd
      constructor
      · intro h i
        have hl := h (Fin.last m)
        simp only [finRotate_last, Fin.castSucc_zero] at hl
        rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
        · rw [finRotate_last]
          rcases hint with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h2
          · exact absurd (hcore.1.1 hl) (not_lt.2 h1.le)
        · rw [rot_castSucc_last]; exact hcore.1.1 hl
        · rw [rot_castSucc hj, ← (away_edgeS hST hsz hup hm ks hw hj).1]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.1.2 this
        · try dsimp only
          rw [(away_edgeS hST hsz hup hm ks hw hj).1, ← rot_castSucc hj]; exact h _
    have hbwd : IsBwd (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (fun j => w (Fin.castSucc j)) ↔ IsBwd (BT d Q0 ks) w := by
      unfold IsBwd
      constructor
      · intro h i
        have hl := h (Fin.last m)
        simp only [finRotate_last, Fin.castSucc_zero] at hl
        rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
        · rw [finRotate_last]
          rcases hint with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (hcore.2.1.1 hl) (not_lt.2 h1.le)
          · exact h2
        · rw [rot_castSucc_last]; exact hcore.2.1.1 hl
        · rw [rot_castSucc hj, ← (away_edgeS hST hsz hup hm ks hw hj).1]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.2.1.2 this
        · try dsimp only
          rw [(away_edgeS hST hsz hup hm ks hw hj).1, ← rot_castSucc hj]; exact h _
    unfold expV; simp only [hfwd, hbwd]
  · -- the count
    unfold cntA
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, edgeT (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (aTS d Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.castSucc j)))
        (w (Fin.castSucc (finRotate (m + 1) (Fin.castSucc j)))) =
        ∑ j : Fin m, edgeT (BT d Q0 ks) (aTS d Q0 ks) (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      obtain ⟨e1, e2⟩ := away_edgeS hST hsz hup hm ks hw hj
      rw [rot_castSucc hj]; exact edgeT_congr e1 e2
    rw [hsum]
    simp only [finRotate_last, Fin.castSucc_zero, rot_castSucc_last]
    rw [hcore.2.2]
    ring

/-- **Sources**: mutating at a source `(w (Fin.last (m + 1))) = w last` keeps the cycle and its count, and makes `w 0`
interior. -/
theorem source_lastS {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (BT d Q0 ks) w)
    (hsrc : sourceAt (BT d Q0 ks) w (Fin.last (m + 1)))
    (hno : ¬ interiorAt (BT d Q0 ks) w 0) :
    IsChordlessCycle (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) w ∧
    expV (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) w = expV (BT d Q0 ks) w ∧
    cntA (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (aTS d Q0 (ks ++ [w (Fin.last (m + 1))])) w =
      cntA (BT d Q0 ks) (aTS d Q0 ks) w ∧
    interiorAt (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) w 0 := by
  have hBskew : IsSkew (BT d Q0 ks) := BT_skew hsz ks
  unfold sourceAt at hsrc
  rw [last_sub_one, Fin.last_add_one] at hsrc
  obtain ⟨hkP, hk0⟩ := hsrc
  have hPk : (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) < 0 := by rw [hBskew]; linarith
  have hB'kx : ∀ x, (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (w (Fin.last (m + 1))) x = -(BT d Q0 ks) (w (Fin.last (m + 1))) x := fun x => BT_mutate_row ks _ x
  have hB'xk : ∀ x, (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) x (w (Fin.last (m + 1))) = -(BT d Q0 ks) x (w (Fin.last (m + 1))) := fun x => BT_mutate_col ks _ x
  have h1L : (1 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_last]; omega
  have h10 : (1 : Fin (m + 1 + 1)) ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_zero]; omega
  have h1P : (1 : Fin (m + 1 + 1)) ≠ (Fin.castSucc (Fin.last m)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_castSucc, Fin.val_last]; omega
  have h0L : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have hn1 : (BT d Q0 ks) (w (Fin.last (m + 1))) (w 1) = 0 := nonadj_last hw h1L h10 h1P
  have hw0k : w 0 ≠ (w (Fin.last (m + 1))) := fun e => h0L (hw.inj e)
  have hw1k : w 1 ≠ (w (Fin.last (m + 1))) := fun e => h1L (hw.inj e)
  have h01 : (BT d Q0 ks) (w 0) (w 1) < 0 := by
    unfold interiorAt at hno
    rw [zero_sub_one', zero_add] at hno
    have hne : (BT d Q0 ks) (w 0) (w 1) ≠ 0 := by
      have := hw.adj 0; rwa [finRotate_apply, zero_add] at this
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (Or.inl ⟨hk0, h⟩) hno
  have hnf : ¬ IsFwd (BT d Q0 ks) w := fun h => by have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; linarith
  have hnb : ¬ IsBwd (BT d Q0 ks) w := fun h => by
    have := h (Fin.last (m + 1)); rw [finRotate_last] at this; linarith
  refine ⟨⟨hw.three, hw.inj, fun i => ?_, fun i j hij h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [finRotate_last, hB'kx]; exact neg_ne_zero.2 hk0.ne'
    · rw [rot_castSucc_last, hB'xk]; exact neg_ne_zero.2 hPk.ne
    · rw [rot_castSucc hj, (away_edgeS hST hsz hup hm ks hw hj).1]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · have hB0 := hw.chordless i j hij h1 h2
    by_cases hiL : i = Fin.last (m + 1)
    · subst hiL; rw [hB'kx, hB0, neg_zero]
    by_cases hjL : j = Fin.last (m + 1)
    · subst hjL; rw [hB'xk, hB0, neg_zero]
    have hik : w i ≠ (w (Fin.last (m + 1))) := fun e => hiL (hw.inj e)
    have hjk : w j ≠ (w (Fin.last (m + 1))) := fun e => hjL (hw.inj e)
    by_cases hA : (BT d Q0 ks) (w (Fin.last (m + 1))) (w i) = 0
    · rw [(edge_unchangedS hST hsz hup ks (w (Fin.last (m + 1))) hik hjk (Or.inl hA)).1, hB0]
    by_cases hA' : (BT d Q0 ks) (w (Fin.last (m + 1))) (w j) = 0
    · rw [(edge_unchangedS hST hsz hup ks (w (Fin.last (m + 1))) hik hjk (Or.inr hA')).1, hB0]
    have hi' : i = 0 ∨ i = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc; exact hA (nonadj_last hw hiL hc.1 hc.2)
    have hj' : j = 0 ∨ j = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc; exact hA' (nonadj_last hw hjL hc.1 hc.2)
    have hki : 0 < (BT d Q0 ks) (w (Fin.last (m + 1))) (w i) := by rcases hi' with rfl | rfl <;> assumption
    have hkj : 0 < (BT d Q0 ks) (w (Fin.last (m + 1))) (w j) := by rcases hj' with rfl | rfl <;> assumption
    rw [BT_mutate_srcpair hsz ks hik hjk hki hkj, hB0]
  · have hnf' : ¬ IsFwd (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) w := fun h => by
      have := h (Fin.last (m + 1)); rw [finRotate_last, hB'kx] at this; linarith
    have hnb' : ¬ IsBwd (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) w := fun h => by
      have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last, hB'xk] at this; linarith
    unfold expV; simp only [hnf, hnb, hnf', hnb', if_false]
  · unfold cntA
    conv_lhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, edgeT (BT d Q0 (ks ++ [w (Fin.last (m + 1))])) (aTS d Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.castSucc j)))
        (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) =
        ∑ j : Fin m, edgeT (BT d Q0 ks) (aTS d Q0 ks) (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      obtain ⟨e1, e2⟩ := away_edgeS hST hsz hup hm ks hw hj
      rw [rot_castSucc hj]; exact edgeT_congr e1 e2
    rw [hsum]
    simp only [finRotate_last, rot_castSucc_last]
    have hs := source_coreS hST hsz hup ks (w (Fin.last (m + 1))) hkP hk0
    simp only [edgeT]
    linarith
  · unfold interiorAt
    rw [zero_sub_one', zero_add]
    right
    refine ⟨by rw [hB'kx]; linarith, ?_⟩
    rw [(edge_unchangedS hST hsz hup ks (w (Fin.last (m + 1))) hw0k hw1k (Or.inr hn1)).1]; exact h01

/-- An oriented triangle has exactly one edge with `a > 0`. -/
lemma tri_orientedS (ks : List (Fin n)) {x y z : Fin n} (hxy : 0 < (BT d Q0 ks) x y)
    (hyz : 0 < (BT d Q0 ks) y z) (hzx : 0 < (BT d Q0 ks) z x) :
    (if 0 < aTS d Q0 ks x y then (1 : ℤ) else 0) + (if 0 < aTS d Q0 ks y z then 1 else 0) +
      (if 0 < aTS d Q0 ks z x then 1 else 0) = 1 := by
  obtain ⟨σ, -, key, hrg⟩ := aTS_order hST hsz hup ks
  have hp : ∀ {u v : Fin n}, 0 < (BT d Q0 ks) u v → (0 < aTS d Q0 ks u v ↔ ¬ opos σ u < opos σ v) :=
    fun {u v} h => by
      rw [key u v (ne_of_BT_pos hsz h)]
      split_ifs with ho
      · exact ⟨fun h' => by linarith, fun h' => absurd ho h'⟩
      · exact ⟨fun _ => ho, fun _ => h⟩
  refine sum3_eq_one ?_ ?_ ?_ ?_
  · by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have d1 : opos σ x < opos σ y := by
      by_contra h; exact absurd ((hp hxy).2 h) (not_lt.2 c1)
    have d2 : opos σ y < opos σ z := by
      by_contra h; exact absurd ((hp hyz).2 h) (not_lt.2 c2)
    have d3 : opos σ z < opos σ x := by
      by_contra h; exact absurd ((hp hzx).2 h) (not_lt.2 c3)
    omega
  · rintro ⟨h1, h2⟩; exact (hrg y z hyz h2).1 (hrg x y hxy h1).2
  · rintro ⟨h1, h2⟩; exact (hrg z x hzx h2).1 (hrg y z hyz h1).2
  · rintro ⟨h1, h2⟩; exact (hrg x y hxy h2).1 (hrg z x hzx h1).2

/-- **Triangles.** -/
theorem cnt_triangleS (ks : List (Fin n)) {w : Fin 3 → Fin n}
    (hw : IsChordlessCycle (BT d Q0 ks) w) :
    cntA (BT d Q0 ks) (aTS d Q0 ks) w = expV (BT d Q0 ks) w := by
  set B := (BT d Q0 ks) with hB
  have hBskew : IsSkew B := BT_skew hsz ks
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hsum : cntA B (aTS d Q0 ks) w = edgeT B (aTS d Q0 ks) (w 0) (w 1) +
      edgeT B (aTS d Q0 ks) (w 1) (w 2) + edgeT B (aTS d Q0 ks) (w 2) (w 0) := by
    unfold cntA; rw [Fin.sum_univ_three, r0, r1, r2]
  have hfwd : IsFwd B w ↔ 0 < B (w 0) (w 1) ∧ 0 < B (w 1) (w 2) ∧ 0 < B (w 2) (w 0) := by
    unfold IsFwd
    constructor
    · intro h
      exact ⟨by simpa [r0] using h 0, by simpa [r1] using h 1, by simpa [r2] using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [r0] using h0
      · simpa [r1] using h1
      · simpa [r2] using h2
  have hbwd : IsBwd B w ↔ B (w 0) (w 1) < 0 ∧ B (w 1) (w 2) < 0 ∧ B (w 2) (w 0) < 0 := by
    unfold IsBwd
    constructor
    · intro h
      exact ⟨by simpa [r0] using h 0, by simpa [r1] using h 1, by simpa [r2] using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [r0] using h0
      · simpa [r1] using h1
      · simpa [r2] using h2
  have e0 : B (w 0) (w 1) ≠ 0 := by simpa [r0] using hw.adj 0
  have e1 : B (w 1) (w 2) ≠ 0 := by simpa [r1] using hw.adj 1
  have e2 : B (w 2) (w 0) ≠ 0 := by simpa [r2] using hw.adj 2
  have sk : ∀ x y, B x y < 0 → 0 < B y x := fun x y h => by rw [hBskew]; linarith
  have hsy := aTS_symm hsz ks
  rw [hsum]
  unfold expV
  simp only [hfwd, hbwd]
  rcases lt_or_gt_of_ne e0 with h0 | h0 <;> rcases lt_or_gt_of_ne e1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne e2 with h2 | h2
  · -- backward oriented
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), if_pos ⟨h0, h1, h2⟩,
      edgeT_neg h0, edgeT_neg h1, edgeT_neg h2]
    have := tri_orientedS hST hsz hup ks (sk _ _ h2) (sk _ _ h1) (sk _ _ h0)
    rw [hsy (w 0) (w 2), hsy (w 2) (w 1), hsy (w 1) (w 0)] at this
    linear_combination -this
  · -- (−,−,+): middle `w 1`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.2 (not_lt.2 h2.le)), edgeT_neg h0, edgeT_neg h1, edgeT_pos h2]
    have := triangle_coreS hST hsz hup ks (w 1) (sk _ _ h1) (sk _ _ h0) h2
    rw [hsy (w 2) (w 1), hsy (w 1) (w 0)] at this
    linear_combination this
  · -- (−,+,−): middle `w 0`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)), edgeT_neg h0, edgeT_pos h1, edgeT_neg h2]
    have := triangle_coreS hST hsz hup ks (w 0) (sk _ _ h0) (sk _ _ h2) h1
    rw [hsy (w 1) (w 0), hsy (w 0) (w 2)] at this
    linear_combination this
  · -- (−,+,+): middle `w 2`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)), edgeT_neg h0, edgeT_pos h1, edgeT_pos h2]
    have := triangle_coreS hST hsz hup ks (w 2) h1 h2 (sk _ _ h0)
    rw [hsy (w 1) (w 0)] at this
    linear_combination -this
  · -- (+,−,−): middle `w 2`
    rw [if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_neg h1, edgeT_neg h2]
    have := triangle_coreS hST hsz hup ks (w 2) (sk _ _ h2) (sk _ _ h1) h0
    rw [hsy (w 0) (w 2), hsy (w 2) (w 1)] at this
    linear_combination this
  · -- (+,−,+): middle `w 0`
    rw [if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_neg h1, edgeT_pos h2]
    have := triangle_coreS hST hsz hup ks (w 0) h2 h0 (sk _ _ h1)
    rw [hsy (w 2) (w 1)] at this
    linear_combination -this
  · -- (+,+,−): middle `w 1`
    rw [if_neg (fun h => absurd h.2.2 (not_lt.2 h2.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_pos h1, edgeT_neg h2]
    have := triangle_coreS hST hsz hup ks (w 1) h0 h1 (sk _ _ h2)
    rw [hsy (w 0) (w 2)] at this
    linear_combination -this
  · -- forward oriented
    rw [if_pos ⟨h0, h1, h2⟩, edgeT_pos h0, edgeT_pos h1, edgeT_pos h2]
    exact tri_orientedS hST hsz hup ks h0 h1 h2

/-- **The signed count on chordless cycles** (Seven's argument with signs). -/
theorem cntA_chordlessS : ∀ (ℓ : ℕ) (ks : List (Fin n)) (w : Fin ℓ → Fin n),
    IsChordlessCycle (BT d Q0 ks) w →
      cntA (BT d Q0 ks) (aTS d Q0 ks) w = expV (BT d Q0 ks) w := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro ks w hw
  have h3 := hw.three
  rcases Nat.lt_or_ge ℓ 4 with hl | hl
  · obtain rfl : ℓ = 3 := by omega
    exact cnt_triangleS hST hsz hup ks hw
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 + 1 := ⟨ℓ - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have hred : ∀ (ks' : List (Fin n)) (v : Fin (m + 1 + 1) → Fin n),
      IsChordlessCycle (BT d Q0 ks') v → interiorAt (BT d Q0 ks') v (Fin.last (m + 1)) →
        cntA (BT d Q0 ks') (aTS d Q0 ks') v = expV (BT d Q0 ks') v := by
    intro ks' v hv hint
    obtain ⟨hc, he, hcnt⟩ := reduce_lastS hST hsz hup hm ks' hv hint
    rw [← hcnt, ← he]
    exact ih (m + 1) (by omega) _ _ hc
  have hBskew := BT_skew hsz ks
  by_cases hint : ∃ i, interiorAt (BT d Q0 ks) w i
  · obtain ⟨i, hi⟩ := hint
    have hs : interiorAt (BT d Q0 ks) (shiftW (i - Fin.last (m + 1)) w) (Fin.last (m + 1)) := by
      rw [interiorAt_shift, add_sub_cancel]; exact hi
    rw [← shiftW_cnt (i - Fin.last (m + 1)), ← shiftW_expV (i - Fin.last (m + 1))]
    exact hred ks _ (shiftW_chordless _ hw) hs
  push Not at hint
  have hsrc : ∃ i, sourceAt (BT d Q0 ks) w i := by
    have hL := hint (Fin.last (m + 1))
    unfold interiorAt at hL
    rw [last_sub_one, Fin.last_add_one] at hL
    have e1 : (BT d Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) ≠ 0 := by
      have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
    have e2 : (BT d Q0 ks) (w (Fin.last (m + 1))) (w 0) ≠ 0 := by
      have := hw.adj (Fin.last (m + 1)); rwa [finRotate_last] at this
    rcases lt_or_gt_of_ne e1 with h1 | h1
    · have h2 : 0 < (BT d Q0 ks) (w (Fin.last (m + 1))) (w 0) := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact absurd (Or.inr ⟨h1, h⟩) hL
        · exact h
      refine ⟨Fin.last (m + 1), ?_⟩
      unfold sourceAt; rw [last_sub_one, Fin.last_add_one]
      exact ⟨by rw [hBskew]; linarith, h2⟩
    · have h2 : (BT d Q0 ks) (w (Fin.last (m + 1))) (w 0) < 0 := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact h
        · exact absurd (Or.inl ⟨h1, h⟩) hL
      have h0 := hint 0
      unfold interiorAt at h0
      rw [zero_sub_one', zero_add] at h0
      have e3 : (BT d Q0 ks) (w 0) (w 1) ≠ 0 := by
        have := hw.adj 0; rwa [finRotate_apply, zero_add] at this
      have h3 : 0 < (BT d Q0 ks) (w 0) (w 1) := by
        rcases lt_or_gt_of_ne e3 with h | h
        · exact absurd (Or.inr ⟨h2, h⟩) h0
        · exact h
      refine ⟨0, ?_⟩
      unfold sourceAt; rw [zero_sub_one', zero_add]
      exact ⟨by rw [hBskew]; linarith, h3⟩
  obtain ⟨i, hi⟩ := hsrc
  set s := i - Fin.last (m + 1)
  have hv := shiftW_chordless s hw
  have hvs : sourceAt (BT d Q0 ks) (shiftW s w) (Fin.last (m + 1)) := by
    rw [sourceAt_shift, add_sub_cancel]; exact hi
  have hv0 : ¬ interiorAt (BT d Q0 ks) (shiftW s w) 0 := by
    rw [interiorAt_shift]; exact hint _
  obtain ⟨hc, he, hcnt, hint'⟩ := source_lastS hST hsz hup hm ks hv hvs hv0
  rw [← shiftW_cnt s, ← shiftW_expV s, ← hcnt, ← he]
  have hu : interiorAt (BT d Q0 (ks ++ [shiftW s w (Fin.last (m + 1))]))
      (shiftW 1 (shiftW s w)) (Fin.last (m + 1)) := by
    rw [interiorAt_shift, Fin.last_add_one]; exact hint'
  rw [← shiftW_cnt 1, ← shiftW_expV 1]
  exact hred _ _ (shiftW_chordless 1 hc) hu

end Cycles
/-! ### Sign patterns of `B^t` and `D B^t` -/

section Transfer

variable {d : Fin n → ℤ} {Q0 : Mat n}

lemma isChordlessCycle_BT (h : IsSymz d Q0) (ks : List (Fin n)) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle (seedOf Q0 ks).B w) : IsChordlessCycle (BT d Q0 ks) w where
  three := hw.three
  inj := hw.inj
  adj i := fun e => hw.adj i ((BT_zero_iff h ks _ _).1 e)
  chordless i j h1 h2 h3 := (BT_zero_iff h ks _ _).2 (hw.chordless i j h1 h2 h3)

lemma expV_BT (h : IsSymz d Q0) (ks : List (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    expV (BT d Q0 ks) w = expV (seedOf Q0 ks).B w := by
  have e1 : IsFwd (BT d Q0 ks) w ↔ IsFwd (seedOf Q0 ks).B w := by simp only [IsFwd, BT_pos_iff h]
  have e2 : IsBwd (BT d Q0 ks) w ↔ IsBwd (seedOf Q0 ks).B w := by simp only [IsBwd, BT_neg_iff h]
  unfold expV; simp only [e1, e2]

lemma wind_BT (h : IsSymz d Q0) (ks : List (Fin n)) (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    wind (seedOf Q0 ks).B o w = wind (BT d Q0 ks) o w := by
  simp only [wind, BT_pos_iff h, BT_neg_iff h]

/-- For joined vertices, `v` precedes `w` iff the vertex-indexed companion entry is nonzero. -/
lemma opos_lt_iff_companionS {B : Mat n} (h : IsSymz d B) (o : Equiv.Perm (Fin n)) {v w : Fin n}
    (hvw : B v w ≠ 0) : opos o v < opos o w ↔ companionAtS d B o (o.symm v) (o.symm w) ≠ 0 := by
  have hne : v ≠ w := by rintro rfl; exact hvw (h.diag v)
  have hne' : o.symm v ≠ o.symm w := fun h' => hne (o.symm.injective h')
  simp only [companionAtS, companionS, relabel_apply, Function.comp_apply, Equiv.apply_symm_apply,
    if_neg hne', opos]
  have hd := h.pos v
  constructor
  · intro h'; rw [if_pos (Fin.lt_def.2 h')]; exact neg_ne_zero.2 (mul_ne_zero hd.ne' hvw)
  · intro h'; by_contra h''
    rw [if_neg (fun h3 => h'' (Fin.lt_def.1 h3))] at h'; exact h' rfl

end Transfer

/-- **Seed orders lie in `Λ`, skew-symmetrizable** (staged on `STAllS`): for a seed of an upper labelled
skew-symmetrizable `Q₀`, some order making `U_t = C_tᵀ U₀ C_t` the companion `U(B^t, o)` (symmetrizer `d`) lies
in `Λ(B^t)`. This is the skew-symmetrizable case of [Ne, Thm 1.1] + [FN, Cor 14.10] (Neville–Thomas), proved by
Seven's chordless-cycle argument; their paper is not used. -/
theorem neville_fnS_st (hST : STAllS) {d : Fin n → ℤ} {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0)
    (ks : List (Fin n)) : ∃ o : Equiv.Perm (Fin n),
      (∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
        companionAtS d (seedOf Q0 ks).B o a b) ∧ InLambda (seedOf Q0 ks).B o := by
  obtain ⟨σ, hgram, key, -⟩ := aTS_order hST h hup ks
  refine ⟨σ, hgram, fun ℓ w hw => ?_⟩
  have hw' := isChordlessCycle_BT h ks hw
  have hc := cntA_chordlessS hST h hup ℓ ks w hw'
  rw [expV_BT h ks] at hc
  unfold expV at hc
  rw [← hc, wind_BT h ks]
  unfold wind cntA
  refine Finset.sum_congr rfl fun i _ => ?_
  have hBskew := BT_skew h ks
  have hxy : w i ≠ w (finRotate ℓ i) := fun e => by
    have := hw'.adj i; rw [← e] at this; have := hBskew (w i) (w i); omega
  have ho : opos σ (w i) ≠ opos σ (w (finRotate ℓ i)) := fun e =>
    hxy (σ.symm.injective (Fin.val_injective e))
  unfold edgeT
  rw [key _ _ hxy]
  split_ifs <;> omega

/-- **Theorem P, skew-symmetrizable** (corollary form; staged on `STAllS`): every order `o` in which
`U_t = C_tᵀ U₀ C_t` is the companion `U(B^t, o)` lies in `Λ(B^t)`. -/
theorem thmPS_st (hST : STAllS) {d : Fin n → ℤ} {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0)
    (ks : List (Fin n)) {o : Equiv.Perm (Fin n)}
    (hgram : ∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
      companionAtS d (seedOf Q0 ks).B o a b) : InLambda (seedOf Q0 ks).B o := by
  obtain ⟨o', hgram', hin'⟩ := neville_fnS_st hST h hup ks
  have hBt := seedB_symz h ks
  have hv : ∀ (p : Equiv.Perm (Fin n)), (∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (p a))
      ((seedOf Q0 ks).cvec (p b)) = companionAtS d (seedOf Q0 ks).B p a b) → ∀ v w,
      companionAtS d (seedOf Q0 ks).B p (p.symm v) (p.symm w) =
        bil (companionS d Q0) ((seedOf Q0 ks).cvec v) ((seedOf Q0 ks).cvec w) := by
    intro p hp v w
    have := hp (p.symm v) (p.symm w)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  intro ℓ w hw
  rw [← hin' ℓ w hw, wind_BT h ks, wind_BT h ks]
  refine wind_congr (BT_skew h ks) (fun v w hvw => ?_) w
  have hvw' : (seedOf Q0 ks).B v w ≠ 0 := fun e => hvw ((BT_zero_iff h ks v w).2 e)
  rw [opos_lt_iff_companionS hBt o hvw', opos_lt_iff_companionS hBt o' hvw', hv o hgram, hv o' hgram']

end QuiverMutation.SkewP
