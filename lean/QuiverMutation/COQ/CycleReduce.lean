import QuiverMutation.COQ.ProperMut
import QuiverMutation.SevenCycles

/-!
# Chordless cycles under proper mutation ([FN, Lemma 14.8])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

Generic (seed-free) versions of Seven's cycle reductions (`SevenCycles.lean`), with winding numbers
of linear orders in place of signed counts:

* `reduce_wind` ([FN, Lemma 14.8]): if `k = w last` is interior to a directed path along a chordless
  cycle `w` (length `≥ 4`) and `k` is linearly proper in `o`, then after the proper mutation at `k` the
  cycle without `k` is chordless in `μ_k B`, has the same orientation type, and has the same winding
  number for `moveLast o k`.
* `source_wind`: a proper mutation at a source of the cycle keeps the cycle, its type and its winding
  number, and makes the next vertex interior.
* `shiftW_wind`: winding numbers do not depend on the starting point of the cycle.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

lemma mutate_eq_of_zero {B : Mat n} (hB : IsSkew B) {k x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (h0 : B k x = 0 ∨ B k y = 0) : mutate k B x y = B x y := by
  simp only [mutate, hx, hy, or_self, if_false]
  rcases h0 with h | h
  · have h' : B x k = 0 := by rw [hB, h]; simp
    simp [h', pos]
  · simp [h, pos]

lemma mutate_path {B : Mat n} {k p q : Fin n} (hp : p ≠ k) (hq : q ≠ k) (hpk : 0 < B p k)
    (hkq : 0 < B k q) (hpq : B p q = 0) : mutate k B p q = B p k * B k q := by
  simp only [mutate, hp, hq, or_self, if_false, hpq]
  rw [show pos (B p k) = B p k from max_eq_left hpk.le, show pos (B k q) = B k q from max_eq_left hkq.le,
    show pos (-B p k) = 0 from max_eq_right (by linarith)]
  ring

lemma shiftW_wind {m : ℕ} (s : Fin (m + 1)) (B : Mat n) (o : Equiv.Perm (Fin n))
    (w : Fin (m + 1) → Fin n) : wind B o (shiftW s w) = wind B o w := by
  unfold wind shiftW
  simp only [finRotate_succ_apply]
  simp_rw [add_right_comm _ (1 : Fin (m + 1)) s]
  exact Equiv.sum_comp (Equiv.addRight s) (fun i =>
    ((if 0 < B (w i) (w (i + 1)) ∧ opos o (w (i + 1)) < opos o (w i) then 1 else 0) -
      (if B (w i) (w (i + 1)) < 0 ∧ opos o (w i) < opos o (w (i + 1)) then 1 else 0)))

lemma eta_eq_of_B_eq {B B' : Mat n} {o o' : Equiv.Perm (Fin n)} {x y : Fin n}
    (hB : B' x y = B x y) (ho : opos o' x < opos o' y ↔ opos o x < opos o y)
    (ho' : opos o' y < opos o' x ↔ opos o y < opos o x) : eta B' o' x y = eta B o x y := by
  unfold eta; rw [hB]; simp only [ho, ho']

/-- **Reduction** ([FN, Lemma 14.8]): removing an interior vertex `k = w last` of a chordless cycle by
a proper mutation at `k`. -/
theorem reduce_wind {m : ℕ} (hm : 2 ≤ m) {B : Mat n} (hB : IsSkew B) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle B w) (hint : interiorAt B w (Fin.last (m + 1))) :
    IsChordlessCycle (mutate (w (Fin.last (m + 1))) B) (fun j => w (Fin.castSucc j)) ∧
    expV (mutate (w (Fin.last (m + 1))) B) (fun j => w (Fin.castSucc j)) = expV B w ∧
    ∀ o, IsLinProperAt B o (w (Fin.last (m + 1))) →
      wind (mutate (w (Fin.last (m + 1))) B) (moveLast o (w (Fin.last (m + 1))))
        (fun j => w (Fin.castSucc j)) = wind B o w := by
  set k := w (Fin.last (m + 1)) with hk
  set P := Fin.castSucc (Fin.last m) with hP
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  unfold interiorAt at hint
  rw [last_sub_one, Fin.last_add_one, ← hk, ← hP] at hint
  have hP0 : P ≠ 0 := by
    simp only [hP, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_zero]; omega
  have hwP0 : w P ≠ w 0 := fun e => hP0 (hw.inj e)
  have hPq : B (w P) (w 0) = 0 := by
    refine hw.chordless P 0 hP0 ?_ ?_
    · rw [hP, rot_castSucc_last]; simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · rw [finRotate_succ_apply, zero_add]
      simp only [hP, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_one]; omega
  have hPk : w P ≠ k := fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  have h0k : w 0 ≠ k := fun e => by
    have := hw.inj e; simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at this; omega
  -- the new edge
  have hcore : (0 < mutate k B (w P) (w 0) ↔ 0 < B (w P) k) ∧
      (mutate k B (w P) (w 0) < 0 ↔ B (w P) k < 0) := by
    rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb := mutate_path hPk h0k h1 h2 hPq
      have hpos : 0 < mutate k B (w P) (w 0) := by rw [hb]; exact mul_pos h1 h2
      exact ⟨⟨fun _ => h1, fun _ => hpos⟩,
        ⟨fun h => absurd h (not_lt.2 hpos.le), fun h => absurd h (not_lt.2 h1.le)⟩⟩
    · have h1' : 0 < B k (w P) := by rw [hB]; linarith
      have h2' : 0 < B (w 0) k := by rw [hB]; linarith
      have hqp : B (w 0) (w P) = 0 := by rw [hB, hPq]; simp
      have hb := mutate_path h0k hPk h2' h1' hqp
      have hneg : mutate k B (w P) (w 0) < 0 := by
        rw [hB', hb]; exact neg_neg_of_pos (mul_pos h2' h1')
      exact ⟨⟨fun h => absurd h (not_lt.2 hneg.le), fun h => absurd h (not_lt.2 h1.le)⟩,
        ⟨fun _ => h1, fun _ => hneg⟩⟩
  -- edges away from `k`
  have haway : ∀ j : Fin (m + 1), j ≠ Fin.last m →
      mutate k B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) =
        B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) := by
    intro j hj
    have hjv := Fin.val_lt_last hj
    have hrv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
    apply mutate_eq_of_zero hB
    · exact fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
    · exact fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
    · by_cases hj0 : (j : ℕ) = 0
      · right
        apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero, hrv] <;> omega
      · left
        apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero] <;> omega
  have hadjP : B (w P) k ≠ 0 := by have := hw.adj P; rwa [hP, rot_castSucc_last] at this
  refine ⟨⟨by omega, hw.inj.comp (Fin.castSucc_injective _), fun j => ?_,
    fun i j hij h1 h2 => ?_⟩, ?_, ?_⟩
  · -- adjacency
    by_cases hj : j = Fin.last m
    · subst hj
      simp only [finRotate_last, Fin.castSucc_zero]
      rcases lt_or_gt_of_ne hadjP with h | h
      · exact (hcore.2.2 h).ne
      · exact (hcore.1.2 h).ne'
    · try dsimp only
      rw [haway j hj]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · -- chords
    try dsimp only
    have hc2 : ∀ i j : Fin (m + 1), j ≠ finRotate (m + 1) i →
        Fin.castSucc j ≠ finRotate (m + 1 + 1) (Fin.castSucc i) := by
      intro i j h
      by_cases hi : i = Fin.last m
      · subst hi; rw [rot_castSucc_last]; exact (Fin.castSucc_lt_last j).ne
      · rw [rot_castSucc hi]; exact fun e => h (Fin.castSucc_injective _ e)
    have hBij : B (w (Fin.castSucc i)) (w (Fin.castSucc j)) = 0 :=
      hw.chordless _ _ (fun e => hij (Fin.castSucc_injective _ e)) (hc2 i j h1) (hc2 j i h2)
    have hiL : w (Fin.castSucc i) ≠ k := fun e => (Fin.castSucc_lt_last i).ne (hw.inj e)
    have hjL : w (Fin.castSucc j) ≠ k := fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
    by_cases hA : B k (w (Fin.castSucc i)) = 0
    · rw [mutate_eq_of_zero hB hiL hjL (Or.inl hA), hBij]
    by_cases hA' : B k (w (Fin.castSucc j)) = 0
    · rw [mutate_eq_of_zero hB hiL hjL (Or.inr hA'), hBij]
    exfalso
    have hi' : Fin.castSucc i = 0 ∨ Fin.castSucc i = P := by
      by_contra hc; push Not at hc
      exact hA (nonadj_last hw (Fin.castSucc_lt_last i).ne hc.1 hc.2)
    have hj' : Fin.castSucc j = 0 ∨ Fin.castSucc j = P := by
      by_contra hc; push Not at hc
      exact hA' (nonadj_last hw (Fin.castSucc_lt_last j).ne hc.1 hc.2)
    have hz : ∀ x : Fin (m + 1), Fin.castSucc x = 0 → x = 0 := fun x hx =>
      Fin.castSucc_injective _ (by rw [hx, Fin.castSucc_zero])
    have hl : ∀ x : Fin (m + 1), Fin.castSucc x = P → x = Fin.last m := fun x hx =>
      Fin.castSucc_injective _ hx
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
    · rw [hz i hi', hl j hj', finRotate_last] at h2; exact h2 rfl
    · rw [hl i hi', hz j hj', finRotate_last] at h1; exact h1 rfl
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
  · -- orientation
    have hfwd : IsFwd (mutate k B) (fun j => w (Fin.castSucc j)) ↔ IsFwd B w := by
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
        · rw [rot_castSucc hj, ← haway j hj]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h P; rw [hP, rot_castSucc_last] at this; exact hcore.1.2 this
        · try dsimp only
          rw [haway j hj, ← rot_castSucc hj]; exact h _
    have hbwd : IsBwd (mutate k B) (fun j => w (Fin.castSucc j)) ↔ IsBwd B w := by
      unfold IsBwd
      constructor
      · intro h i
        have hl := h (Fin.last m)
        simp only [finRotate_last, Fin.castSucc_zero] at hl
        rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
        · rw [finRotate_last]
          rcases hint with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (hcore.2.1 hl) (not_lt.2 h1.le)
          · exact h2
        · rw [rot_castSucc_last]; exact hcore.2.1 hl
        · rw [rot_castSucc hj, ← haway j hj]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h P; rw [hP, rot_castSucc_last] at this; exact hcore.2.2 this
        · try dsimp only
          rw [haway j hj, ← rot_castSucc hj]; exact h _
    unfold expV; simp only [hfwd, hbwd]
  · -- the winding number
    intro o hko
    rw [wind_eq_sum_eta, wind_eq_sum_eta]
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, eta (mutate k B) (moveLast o k) (w (Fin.castSucc (Fin.castSucc j)))
        (w (Fin.castSucc (finRotate (m + 1) (Fin.castSucc j)))) =
        ∑ j : Fin m, eta B o (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      have e1 := haway _ hj
      rw [rot_castSucc hj]
      have hx : w (Fin.castSucc (Fin.castSucc j)) ≠ k := fun e =>
        (Fin.castSucc_lt_last _).ne (hw.inj e)
      have hy : w (Fin.castSucc (finRotate (m + 1) (Fin.castSucc j))) ≠ k := fun e =>
        (Fin.castSucc_lt_last _).ne (hw.inj e)
      rw [eta_moveLast_of_ne _ o hx hy]
      unfold eta; rw [e1]
    rw [hsum]
    simp only [finRotate_last, Fin.castSucc_zero, rot_castSucc_last]
    rw [eta_moveLast_of_ne _ o hPk h0k]
    -- all three wrap terms vanish
    try rw [← hk]
    try rw [← hP]
    unfold eta
    rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := hko.1 _ h1; have b := hko.2 _ h2
      have hpos := hcore.1.2 h1
      split_ifs <;> omega
    · have h1' : 0 < B k (w P) := by rw [hB]; linarith
      have h2' : 0 < B (w 0) k := by rw [hB]; linarith
      have a := hko.1 _ h2'; have b := hko.2 _ h1'
      have hneg := hcore.2.2 h1
      split_ifs <;> omega

/-- **Sources**: a proper mutation at a source `k = w last` of the cycle keeps the cycle, its type
and its winding number, and makes `w 0` interior. -/
theorem source_wind {m : ℕ} (hm : 2 ≤ m) {B : Mat n} (hB : IsSkew B) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle B w) (hsrc : sourceAt B w (Fin.last (m + 1)))
    (hno : ¬ interiorAt B w 0) :
    IsChordlessCycle (mutate (w (Fin.last (m + 1))) B) w ∧
    expV (mutate (w (Fin.last (m + 1))) B) w = expV B w ∧
    interiorAt (mutate (w (Fin.last (m + 1))) B) w 0 ∧
    ∀ o, IsLinProperAt B o (w (Fin.last (m + 1))) →
      wind (mutate (w (Fin.last (m + 1))) B) (moveLast o (w (Fin.last (m + 1)))) w = wind B o w := by
  set k := w (Fin.last (m + 1)) with hk
  set P := Fin.castSucc (Fin.last m) with hP
  unfold sourceAt at hsrc
  rw [last_sub_one, Fin.last_add_one, ← hk, ← hP] at hsrc
  obtain ⟨hkP, hk0⟩ := hsrc
  have hPk : B (w P) k < 0 := by rw [hB]; linarith
  have hB'kx : ∀ x, mutate k B k x = -B k x := fun x => mutate_apply_k_left _ _ _
  have hB'xk : ∀ x, mutate k B x k = -B x k := fun x => mutate_apply_k_right _ _ _
  have h1L : (1 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_last]; omega
  have h10 : (1 : Fin (m + 1 + 1)) ≠ 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_zero]; omega
  have h1P : (1 : Fin (m + 1 + 1)) ≠ P := by
    simp only [hP, ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_castSucc, Fin.val_last]; omega
  have h0L : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have hn1 : B k (w 1) = 0 := nonadj_last hw h1L h10 h1P
  have hw0k : w 0 ≠ k := fun e => h0L (hw.inj e)
  have hw1k : w 1 ≠ k := fun e => h1L (hw.inj e)
  have hwPk : w P ≠ k := fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  have h01 : B (w 0) (w 1) < 0 := by
    unfold interiorAt at hno
    rw [zero_sub_one', zero_add] at hno
    have hne : B (w 0) (w 1) ≠ 0 := by
      have := hw.adj 0; rwa [finRotate_succ_apply, zero_add] at this
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (Or.inl ⟨hk0, h⟩) hno
  have haway : ∀ j : Fin (m + 1), j ≠ Fin.last m →
      mutate k B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) =
        B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) := by
    intro j hj
    have hjv := Fin.val_lt_last hj
    have hrv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
    apply mutate_eq_of_zero hB
    · exact fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
    · exact fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
    · by_cases hj0 : (j : ℕ) = 0
      · right
        apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero, hrv] <;> omega
      · left
        apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          Fin.val_zero] <;> omega
  have hnf : ¬ IsFwd B w := fun h => by have := h P; rw [hP, rot_castSucc_last] at this; linarith
  have hnb : ¬ IsBwd B w := fun h => by
    have := h (Fin.last (m + 1)); rw [finRotate_last] at this; linarith
  refine ⟨⟨hw.three, hw.inj, fun i => ?_, fun i j hij h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [finRotate_last, hB'kx]; exact neg_ne_zero.2 hk0.ne'
    · rw [rot_castSucc_last, hB'xk]; exact neg_ne_zero.2 hPk.ne
    · rw [rot_castSucc hj, haway j hj]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · have hB0 := hw.chordless i j hij h1 h2
    by_cases hiL : i = Fin.last (m + 1)
    · subst hiL; rw [hB'kx, hB0, neg_zero]
    by_cases hjL : j = Fin.last (m + 1)
    · subst hjL; rw [hB'xk, hB0, neg_zero]
    have hik : w i ≠ k := fun e => hiL (hw.inj e)
    have hjk : w j ≠ k := fun e => hjL (hw.inj e)
    by_cases hA : B k (w i) = 0
    · rw [mutate_eq_of_zero hB hik hjk (Or.inl hA), hB0]
    by_cases hA' : B k (w j) = 0
    · rw [mutate_eq_of_zero hB hik hjk (Or.inr hA'), hB0]
    have hi' : i = 0 ∨ i = P := by
      by_contra hc; push Not at hc; exact hA (nonadj_last hw hiL hc.1 hc.2)
    have hj' : j = 0 ∨ j = P := by
      by_contra hc; push Not at hc; exact hA' (nonadj_last hw hjL hc.1 hc.2)
    have hki : 0 < B k (w i) := by rcases hi' with rfl | rfl <;> assumption
    have hkj : 0 < B k (w j) := by rcases hj' with rfl | rfl <;> assumption
    simp only [mutate, hik, hjk, or_self, if_false]
    rw [hB0, show pos (B (w i) k) = 0 from max_eq_right (by rw [hB]; linarith),
      show pos (-B k (w j)) = 0 from max_eq_right (by linarith)]
    ring
  · have hnf' : ¬ IsFwd (mutate k B) w := fun h => by
      have := h (Fin.last (m + 1)); rw [finRotate_last, hB'kx] at this; linarith
    have hnb' : ¬ IsBwd (mutate k B) w := fun h => by
      have := h P; rw [hP, rot_castSucc_last, hB'xk] at this; linarith
    unfold expV; simp only [hnf, hnb, hnf', hnb', if_false]
  · unfold interiorAt
    rw [zero_sub_one', zero_add]
    right
    refine ⟨by rw [hB'kx]; linarith, ?_⟩
    rw [mutate_eq_of_zero hB hw0k hw1k (Or.inr hn1)]; exact h01
  · intro o hko
    rw [wind_eq_sum_eta, wind_eq_sum_eta]
    conv_lhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, eta (mutate k B) (moveLast o k) (w (Fin.castSucc (Fin.castSucc j)))
        (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) =
        ∑ j : Fin m, eta B o (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      have e1 := haway _ hj
      rw [rot_castSucc hj]
      have hx : w (Fin.castSucc (Fin.castSucc j)) ≠ k := fun e =>
        (Fin.castSucc_lt_last _).ne (hw.inj e)
      have hy : w (Fin.castSucc (finRotate (m + 1) (Fin.castSucc j))) ≠ k := fun e =>
        (Fin.castSucc_lt_last _).ne (hw.inj e)
      rw [eta_moveLast_of_ne _ o hx hy]
      unfold eta; rw [e1]
    rw [hsum, finRotate_last, show finRotate (m + 1 + 1) (Fin.castSucc (Fin.last m)) =
      Fin.last (m + 1) from rot_castSucc_last]
    -- the two edges at `k`: all terms vanish
    have a := hko.2 _ hkP; have b := hko.2 _ hk0
    have c := moveLast_lt_k o hwPk; have d := moveLast_lt_k o hw0k
    try rw [← hk]
    try rw [← hP]
    have e1 : eta (mutate k B) (moveLast o k) (w P) k = 0 := by
      unfold eta; rw [hB'xk]; split_ifs <;> omega
    have e2 : eta (mutate k B) (moveLast o k) k (w 0) = 0 := by
      unfold eta; rw [hB'kx]; split_ifs <;> omega
    have e3 : eta B o (w P) k = 0 := by
      unfold eta; split_ifs <;> omega
    have e4 : eta B o k (w 0) = 0 := by
      unfold eta; split_ifs <;> omega
    rw [e1, e2, e3, e4]

/-- **[FN, Lemma 14.8]** (name with the paper's number for `reduce_wind`). -/
alias fn_lemma_14_8 := reduce_wind

end QuiverMutation.COQ
