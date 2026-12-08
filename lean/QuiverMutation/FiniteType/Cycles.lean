import QuiverMutation.FiniteType.Basic
import QuiverMutation.SevenCycles

/-!
# Chordless cycles of 2-finite quivers are cyclically oriented (FZFT, milestone M2)

[FZII, Lemma 8.3 and Proposition 9.7] (S. Fomin, A. Zelevinsky, *Cluster algebras II*, arXiv:math/0208229):
in a 2-finite quiver every chordless cycle is cyclically oriented (`TwoFinite.chordless_oriented`).

Proof by induction on the length. A non-oriented triangle has a vertex with one incoming and one outgoing
arrow of the triangle; mutating there creates a double arrow. A non-oriented chordless cycle of length
`≥ 4` with such an *interior* vertex `k` becomes, after mutating at `k` and deleting `k`, a non-oriented
chordless cycle one shorter (`reduce_last`, the matrix version of `SevenCycles.reduce_last`). If no vertex is
interior, the orientation alternates; mutating at a vertex (a sink or source of the cycle) keeps the cycle
chordless and non-oriented and creates an interior vertex (`flip_last`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### Entries of a mutation -/

/-- An entry away from `k` is unchanged when one of its ends is not joined to `k`. -/
lemma mutate_apply_of_nonadj {B : Mat n} (hB : IsSkew B) {k x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (h : B k x = 0 ∨ B k y = 0) : mutate k B x y = B x y := by
  have hxk : B x k = -B k x := hB k x
  unfold mutate
  rw [if_neg (by rintro (e | e) <;> contradiction)]
  rcases h with h | h
  · rw [hxk, h]; simp [pos]
  · rw [h]; simp [pos]

/-- The corner `p → k → q` with `p, q` not joined: mutation creates `b_pk b_kq` arrows `p → q`. -/
lemma mutate_corner {B : Mat n} {k p q : Fin n} (hp : p ≠ k) (hq : q ≠ k) (h1 : 0 < B p k) (h2 : 0 < B k q) :
    mutate k B p q = B p q + B p k * B k q := by
  unfold mutate
  rw [if_neg (by rintro (e | e) <;> contradiction)]
  have e1 : pos (B p k) = B p k := by unfold pos; omega
  have e2 : pos (B k q) = B k q := by unfold pos; omega
  have e3 : pos (-B p k) = 0 := by unfold pos; omega
  rw [e1, e2, e3]; ring

/-- An entry between two vertices both pointing into `k` (or both out of `k`) is unchanged. -/
lemma mutate_apply_of_same {B : Mat n} (hB : IsSkew B) {k x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (h : (0 ≤ B k x ∧ 0 ≤ B k y) ∨ (B k x ≤ 0 ∧ B k y ≤ 0)) : mutate k B x y = B x y := by
  have hxk : B x k = -B k x := hB k x
  unfold mutate
  rw [if_neg (by rintro (e | e) <;> contradiction), hxk]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : pos (-B k x) = 0 := by unfold pos; omega
    have e2 : pos (-B k y) = 0 := by unfold pos; omega
    rw [e1, e2]; ring
  · have e1 : pos (B k y) = 0 := by unfold pos; omega
    have e2 : pos (- -B k x) = 0 := by unfold pos; omega
    rw [e1, e2]; ring

/-! ### Removing an interior vertex -/

section Reduce

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- Edges of the cycle away from `w last` are unchanged by mutating at `w last`. -/
lemma away_edge' {m : ℕ} (hm : 2 ≤ m) {w : Fin (m + 1 + 1) → Fin n} (hw : IsChordlessCycle B w)
    {j : Fin (m + 1)} (hj : j ≠ Fin.last m) :
    mutate (w (Fin.last (m + 1))) B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) =
      B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) := by
  have hjv := Fin.val_lt_last hj
  have hrv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
  apply mutate_apply_of_nonadj hB
  · exact fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
  · exact fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  · by_cases hj0 : (j : ℕ) = 0
    · right
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero, hrv] <;> omega
    · left
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero] <;> omega

/-- **Reduction**: mutating at an interior vertex `w last` of a chordless cycle of length `≥ 4` and deleting
it leaves a chordless cycle, oriented iff the original one is. -/
theorem reduce_last {m : ℕ} (hm : 2 ≤ m) {w : Fin (m + 1 + 1) → Fin n} (hw : IsChordlessCycle B w)
    (hint : interiorAt B w (Fin.last (m + 1))) :
    IsChordlessCycle (mutate (w (Fin.last (m + 1))) B) (fun j => w (Fin.castSucc j)) ∧
    (IsFwd (mutate (w (Fin.last (m + 1))) B) (fun j => w (Fin.castSucc j)) ↔ IsFwd B w) ∧
    (IsBwd (mutate (w (Fin.last (m + 1))) B) (fun j => w (Fin.castSucc j)) ↔ IsBwd B w) := by
  set k := w (Fin.last (m + 1)) with hk
  set P := w (Fin.castSucc (Fin.last m)) with hP
  set q := w 0 with hq
  set B' := mutate k B with hB'
  have hB'skew : IsSkew B' := mutate_isSkew hB
  unfold interiorAt at hint
  rw [last_sub_one, Fin.last_add_one] at hint
  have hP0 : (Fin.castSucc (Fin.last m)) ≠ 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_zero]; omega
  have hPk : P ≠ k := fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  have hqk : q ≠ k := fun e => by
    have := hw.inj e
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at this; omega
  have hPq : B P q = 0 := by
    refine hw.chordless (Fin.castSucc (Fin.last m)) 0 hP0 ?_ ?_
    · rw [rot_castSucc_last]; simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · rw [finRotate_apply, zero_add]
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_one]; omega
  -- the new edge `P — q`
  have hcore : (0 < B' P q ↔ 0 < B P k) ∧ (B' P q < 0 ↔ B P k < 0) := by
    rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb : B' P q = B P k * B k q := by rw [hB', mutate_corner hPk hqk h1 h2, hPq, zero_add]
      have hpos : 0 < B' P q := by rw [hb]; exact mul_pos h1 h2
      exact ⟨⟨fun _ => h1, fun _ => hpos⟩, ⟨fun h => absurd h (not_lt.2 hpos.le),
        fun h => absurd h (not_lt.2 h1.le)⟩⟩
    · have h1' : 0 < B k P := by rw [hB]; linarith
      have h2' : 0 < B q k := by rw [hB]; linarith
      have hqP : B q P = 0 := by rw [hB, hPq]; simp
      have hb : B' q P = B q k * B k P := by rw [hB', mutate_corner hqk hPk h2' h1', hqP, zero_add]
      have hneg : B' P q < 0 := by rw [hB'skew, hb]; exact neg_neg_of_pos (mul_pos h2' h1')
      exact ⟨⟨fun h => absurd h (not_lt.2 hneg.le), fun h => absurd h (not_lt.2 h1.le)⟩,
        ⟨fun _ => h1, fun _ => hneg⟩⟩
  have hadjP : B P k ≠ 0 := by have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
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
      rw [show B' (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) = _ from
        away_edge' hB hm hw hj]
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
    · rw [hB', mutate_apply_of_nonadj hB hiL hjL (Or.inl hA), hBij]
    by_cases hA' : B k (w (Fin.castSucc j)) = 0
    · rw [hB', mutate_apply_of_nonadj hB hiL hjL (Or.inr hA'), hBij]
    exfalso
    have hi' : Fin.castSucc i = 0 ∨ Fin.castSucc i = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA (nonadj_last hw (Fin.castSucc_lt_last i).ne hc.1 hc.2)
    have hj' : Fin.castSucc j = 0 ∨ Fin.castSucc j = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA' (nonadj_last hw (Fin.castSucc_lt_last j).ne hc.1 hc.2)
    have hz : ∀ x : Fin (m + 1), Fin.castSucc x = 0 → x = 0 := fun x hx =>
      Fin.castSucc_injective _ (by rw [hx, Fin.castSucc_zero])
    have hl : ∀ x : Fin (m + 1), Fin.castSucc x = (Fin.castSucc (Fin.last m)) → x = Fin.last m :=
      fun x hx => Fin.castSucc_injective _ hx
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
    · rw [hz i hi', hl j hj', finRotate_last] at h2; exact h2 rfl
    · rw [hl i hi', hz j hj', finRotate_last] at h1; exact h1 rfl
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
  · -- forward orientation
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
      · rw [rot_castSucc hj, ← away_edge' hB hm hw hj]; exact h j
    · intro h j
      by_cases hj : j = Fin.last m
      · subst hj
        simp only [finRotate_last, Fin.castSucc_zero]
        have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.1.2 this
      · try dsimp only
        rw [show B' (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) = _ from
          away_edge' hB hm hw hj, ← rot_castSucc hj]; exact h _
  · -- backward orientation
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
      · rw [rot_castSucc hj, ← away_edge' hB hm hw hj]; exact h j
    · intro h j
      by_cases hj : j = Fin.last m
      · subst hj
        simp only [finRotate_last, Fin.castSucc_zero]
        have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.2.2 this
      · try dsimp only
        rw [show B' (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) = _ from
          away_edge' hB hm hw hj, ← rot_castSucc hj]; exact h _

/-- **Flip**: if `w last` is a sink or a source of a chordless cycle of length `≥ 4`, mutating at it negates
the two cycle edges at `w last` and changes no other entry between cycle vertices; the cycle stays
chordless. -/
theorem flip_last {m : ℕ} (hm : 2 ≤ m) {w : Fin (m + 1 + 1) → Fin n} (hw : IsChordlessCycle B w)
    (hsrc : (0 ≤ B (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) ∧ 0 ≤ B (w (Fin.last (m + 1))) (w 0)) ∨
      (B (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) ≤ 0 ∧ B (w (Fin.last (m + 1))) (w 0) ≤ 0)) :
    (∀ i j, i ≠ Fin.last (m + 1) → j ≠ Fin.last (m + 1) →
      mutate (w (Fin.last (m + 1))) B (w i) (w j) = B (w i) (w j)) ∧
    IsChordlessCycle (mutate (w (Fin.last (m + 1))) B) w := by
  set k := w (Fin.last (m + 1)) with hk
  have hkk : ∀ i, i ≠ Fin.last (m + 1) → w i ≠ k := fun i hi e => hi (hw.inj e)
  have hun : ∀ i j, i ≠ Fin.last (m + 1) → j ≠ Fin.last (m + 1) → mutate k B (w i) (w j) = B (w i) (w j) := by
    intro i j hi hj
    by_cases hA : B k (w i) = 0
    · exact mutate_apply_of_nonadj hB (hkk i hi) (hkk j hj) (Or.inl hA)
    by_cases hA' : B k (w j) = 0
    · exact mutate_apply_of_nonadj hB (hkk i hi) (hkk j hj) (Or.inr hA')
    have h0 : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    have hP : Fin.castSucc (Fin.last m) ≠ (0 : Fin (m + 1 + 1)) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_zero]; omega
    have hi' : i = 0 ∨ i = Fin.castSucc (Fin.last m) := by
      by_contra hc; push Not at hc; exact hA (nonadj_last hw hi hc.1 hc.2)
    have hj' : j = 0 ∨ j = Fin.castSucc (Fin.last m) := by
      by_contra hc; push Not at hc; exact hA' (nonadj_last hw hj hc.1 hc.2)
    apply mutate_apply_of_same hB (hkk i hi) (hkk j hj)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact Or.inl ⟨by assumption, by assumption⟩ | exact Or.inr ⟨by assumption, by assumption⟩
  have hneg : ∀ j, mutate k B k (w j) = -B k (w j) := fun j => mutate_apply_k_left k _ B
  have hneg' : ∀ i, mutate k B (w i) k = -B (w i) k := fun i => mutate_apply_k_right k _ B
  refine ⟨hun, ⟨hw.three, hw.inj, fun i => ?_, fun i j hij h1 h2 => ?_⟩⟩
  · by_cases hi : i = Fin.last (m + 1)
    · subst hi; rw [hneg]; exact neg_ne_zero.2 (hw.adj _)
    by_cases hi2 : finRotate (m + 1 + 1) i = Fin.last (m + 1)
    · rw [hi2, hneg']; have := hw.adj i; rw [hi2] at this; exact neg_ne_zero.2 this
    · rw [hun _ _ hi hi2]; exact hw.adj i
  · by_cases hi : i = Fin.last (m + 1)
    · subst hi; rw [hneg, hw.chordless _ _ hij h1 h2, neg_zero]
    by_cases hj : j = Fin.last (m + 1)
    · subst hj; rw [hneg', hw.chordless _ _ hij h1 h2, neg_zero]
    · rw [hun _ _ hi hj]; exact hw.chordless _ _ hij h1 h2

end Reduce

/-! ### The cycle lemma -/

/-- A non-oriented triangle with an interior vertex `w 2` gives a double arrow after mutating at `w 2`. -/
lemma triangle_double {B : Mat n} (hB : IsSkew B) {w : Fin 3 → Fin n} (hw : IsChordlessCycle B w)
    (hint : interiorAt B w (Fin.last 2)) (hno : ¬ (IsFwd B w ∨ IsBwd B w)) :
    2 ≤ |mutate (w 2) B (w 1) (w 0)| := by
  unfold interiorAt at hint
  have e1 : (Fin.last 2 - 1 : Fin 3) = 1 := rfl
  have e2 : (Fin.last 2 + 1 : Fin 3) = 0 := rfl
  have e3 : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [e1, e2, e3] at hint
  have h10 : w 1 ≠ w 2 := fun e => absurd (hw.inj e) (by decide)
  have h00 : w 0 ≠ w 2 := fun e => absurd (hw.inj e) (by decide)
  have hadj0 : B (w 0) (w 1) ≠ 0 := hw.adj 0
  have r0 : finRotate 3 0 = 1 := rfl
  have r1 : finRotate 3 1 = 2 := rfl
  have r2 : finRotate 3 2 = 0 := rfl
  unfold IsFwd IsBwd at hno
  push Not at hno
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hno
  rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : B (w 0) (w 1) < 0 := by
      fin_cases i
      · simp only [Fin.zero_eta, r0] at hi; omega
      · simp only [Fin.mk_one, r1] at hi; omega
      · simp only [Fin.reduceFinMk, r2] at hi; exact absurd h2 (not_lt.2 hi)
    have h10' : 0 < B (w 1) (w 0) := by rw [hB]; linarith
    rw [mutate_corner h10 h00 h1 h2]
    rw [abs_of_nonneg (by nlinarith)]
    have : 1 ≤ B (w 1) (w 2) * B (w 2) (w 0) := by nlinarith
    linarith
  · have hb : 0 < B (w 0) (w 1) := by
      fin_cases j
      · simp only [Fin.zero_eta, r0] at hj; omega
      · simp only [Fin.mk_one, r1] at hj; omega
      · simp only [Fin.reduceFinMk, r2] at hj; exact absurd h2 (not_lt.2 hj)
    have h20 : 0 < B (w 0) (w 2) := by rw [hB]; linarith
    have h21 : 0 < B (w 2) (w 1) := by rw [hB]; linarith
    have hm := mutate_corner (B := B) h00 h10 h20 h21
    have hskew' : mutate (w 2) B (w 1) (w 0) = -mutate (w 2) B (w 0) (w 1) := mutate_isSkew hB _ _
    rw [hskew', abs_neg, hm, abs_of_nonneg (by nlinarith)]
    have : 1 ≤ B (w 0) (w 2) * B (w 2) (w 1) := by nlinarith
    linarith

/-- Chordless cycles with an interior vertex, assuming the cycle lemma for shorter cycles. -/
lemma oriented_of_interior {m : ℕ}
    (ih : ∀ m' < m, ∀ {B : Mat n}, IsSkew B → TwoFinite B → ∀ {w : Fin (m' + 1 + 1) → Fin n},
      IsChordlessCycle B w → IsFwd B w ∨ IsBwd B w)
    {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle B w) {i : Fin (m + 1 + 1)} (hint : interiorAt B w i) : IsFwd B w ∨ IsBwd B w := by
  -- rotate the interior vertex to the last position
  set s : Fin (m + 1 + 1) := i + 1 with hs
  have hls : Fin.last (m + 1) + s = i := by
    rw [hs, add_comm i 1, ← add_assoc, Fin.last_add_one, zero_add]
  have hw1 := shiftW_chordless s hw
  have hint1 : interiorAt B (shiftW s w) (Fin.last (m + 1)) := by rw [interiorAt_shift, hls]; exact hint
  rw [← shiftW_fwd s, ← shiftW_bwd s]
  set w1 := shiftW s w
  by_contra hno
  have hm1 : 1 ≤ m := by have := hw.three; omega
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- a triangle
    obtain rfl : m = 1 := by omega
    have := triangle_double hB hw1 hint1 hno
    have h := h2 [w1 2] (w1 1) (w1 0)
    simp only [mutateSeq_cons, mutateSeq_nil] at h
    omega
  · obtain ⟨hc, hf, hb⟩ := reduce_last hB hm2 hw1 hint1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := ih m' (by omega) (mutate_isSkew hB) (h2.mutate _) hc
    rw [hf, hb] at this
    exact hno this

/-- **The cycle lemma** [FZII, Lemma 8.3, Prop. 9.7]: every chordless cycle of a 2-finite quiver is
cyclically oriented. -/
theorem TwoFinite.chordless_oriented {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) {ℓ : ℕ}
    {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) : IsFwd B w ∨ IsBwd B w := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 + 1 := ⟨ℓ - 2, by have := hw.three; omega⟩
  induction m using Nat.strong_induction_on generalizing B with
  | _ m ih =>
  have ih' : ∀ m' < m, ∀ {B : Mat n}, IsSkew B → TwoFinite B → ∀ {w : Fin (m' + 1 + 1) → Fin n},
      IsChordlessCycle B w → IsFwd B w ∨ IsBwd B w := fun m' hm' B hB h2 w hw => ih m' hm' hB h2 hw
  by_cases hex : ∃ i, interiorAt B w i
  · obtain ⟨i, hi⟩ := hex
    exact oriented_of_interior ih' hB h2 hw hi
  push Not at hex
  -- alternating orientation: consecutive edges have opposite signs
  have hadj : ∀ i, B (w (i - 1)) (w i) ≠ 0 := fun i => by
    have := hw.adj (i - 1); rwa [finRotate_apply, sub_add_cancel] at this
  have hadj' : ∀ i, B (w i) (w (i + 1)) ≠ 0 := fun i => by
    have := hw.adj i; rwa [finRotate_apply] at this
  have halt : ∀ i, (0 < B (w (i - 1)) (w i) ∧ B (w i) (w (i + 1)) < 0) ∨
      (B (w (i - 1)) (w i) < 0 ∧ 0 < B (w i) (w (i + 1))) := fun i => by
    have h := hex i
    unfold interiorAt at h
    push Not at h
    have a := hadj i; have b := hadj' i
    rcases lt_or_gt_of_ne a with ha | ha <;> rcases lt_or_gt_of_ne b with hb | hb
    · exact absurd (h.2 ha) (not_le.2 hb)
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact absurd (h.1 ha) (not_le.2 hb)
  have hm1 : 1 ≤ m := by have := hw.three; omega
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- a triangle cannot alternate
    exfalso
    obtain rfl : m = 1 := by omega
    have a0 := halt 0; have a1 := halt 1; have a2 := halt 2
    have e0 : (0 - 1 : Fin 3) = 2 := rfl
    have e1 : (1 - 1 : Fin 3) = 0 := rfl
    have e2 : (2 - 1 : Fin 3) = 1 := rfl
    have f0 : (0 + 1 : Fin 3) = 1 := rfl
    have f1 : (1 + 1 : Fin 3) = 2 := rfl
    have f2 : (2 + 1 : Fin 3) = 0 := rfl
    rw [e0, f0] at a0; rw [e1, f1] at a1; rw [e2, f2] at a2
    omega
  -- flip at the last vertex
  have hL1 : (Fin.last (m + 1) - 1 : Fin (m + 1 + 1)) = Fin.castSucc (Fin.last m) := last_sub_one
  have hL2 : (Fin.last (m + 1) + 1 : Fin (m + 1 + 1)) = 0 := Fin.last_add_one _
  have hsrc : (0 ≤ B (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) ∧
      0 ≤ B (w (Fin.last (m + 1))) (w 0)) ∨
      (B (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) ≤ 0 ∧
        B (w (Fin.last (m + 1))) (w 0) ≤ 0) := by
    have h := halt (Fin.last (m + 1))
    rw [hL1, hL2] at h
    rw [hB (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1)))]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨hun, hc⟩ := flip_last hB hm2 hw hsrc
  set B' := QuiverMutation.mutate (w (Fin.last (m + 1))) B
  have hlast : ∀ x : Fin (m + 1 + 1), (x : ℕ) ≤ 2 → x ≠ Fin.last (m + 1) := fun x hx e => by
    rw [Fin.ext_iff, Fin.val_last] at e; omega
  -- vertex `0` is interior in `B'`
  have h0L : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := hlast 0 (by simp)
  have h1L : (1 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := hlast 1 (by
    rw [Fin.val_one']; exact (Nat.mod_le _ _).trans (by omega))
  have h2L : (1 + 1 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := fun e => by
    have : ((1 + 1 : Fin (m + 1 + 1)) : ℕ) = 2 := by
      rw [Fin.val_add, Fin.val_one']; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1 + 1)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.ext_iff, this, Fin.val_last] at e; omega
  have hz1 : (0 - 1 : Fin (m + 1 + 1)) = Fin.last (m + 1) := zero_sub_one'
  have hint : interiorAt B' w 0 := by
    have h := halt 0
    unfold interiorAt
    rw [hz1, zero_add] at h ⊢
    have ek : B' (w (Fin.last (m + 1))) (w 0) = -B (w (Fin.last (m + 1))) (w 0) :=
      mutate_apply_k_left _ _ B
    rw [ek, hun 0 1 h0L h1L]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  have hor := oriented_of_interior ih' (mutate_isSkew hB) (h2.mutate _) hc hint
  -- but the edges `0 → 1` and `1 → 2` of `B'` still have opposite signs
  have h := halt 1
  rw [sub_self] at h
  have e01 : B' (w 0) (w 1) = B (w 0) (w 1) := hun 0 1 h0L h1L
  have e12 : B' (w 1) (w (1 + 1)) = B (w 1) (w (1 + 1)) := hun 1 (1 + 1) h1L h2L
  have r0 : finRotate (m + 1 + 1) 0 = 1 := by rw [finRotate_apply, zero_add]
  have r1 : finRotate (m + 1 + 1) 1 = 1 + 1 := finRotate_apply _
  rcases hor with hf | hf
  · have a : 0 < B' (w 0) (w (finRotate (m + 1 + 1) 0)) := hf 0
    have b : 0 < B' (w 1) (w (finRotate (m + 1 + 1) 1)) := hf 1
    rw [r0, e01] at a; rw [r1, e12] at b
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · have a : B' (w 0) (w (finRotate (m + 1 + 1) 0)) < 0 := hf 0
    have b : B' (w 1) (w (finRotate (m + 1 + 1) 1)) < 0 := hf 1
    rw [r0, e01] at a; rw [r1, e12] at b
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

end FiniteType

end QuiverMutation
