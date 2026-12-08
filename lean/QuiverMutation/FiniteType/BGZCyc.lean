import QuiverMutation.FiniteType.BGZMut

/-!
# BGZ, part 4: mutation keeps chordless cycles cyclically oriented (FZFT, Theorem 3)

[BGZ, Lemmas 4.1, 4.4] (arXiv:math/0411341), skew-symmetric case. Let `B` have all chordless cycles cyclically
oriented and a positive quasi-Cartan companion, and let `B' = μ_k B` (so `B = μ_k B'`, and `B'` has the
positive companion of `PosComp.mutate`). A non-oriented chordless cycle `Z'` of `B'` is impossible:
* `k` on `Z'` (`case_on`): if `k` has an incoming and an outgoing arrow of `Z'`, mutating back at `k` gives a
  double arrow (triangle, `triangle_double`) or a shorter non-oriented chordless cycle of `B`
  (`reduce_last`); if `k` is a sink or a source of `Z'`, `Z'` stays a non-oriented chordless cycle of `B`
  (`flip_last`).
* `k` off `Z'`: see `BGZWheel.lean`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- All chordless cycles are cyclically oriented. -/
def CyclesOriented (B : Mat n) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → IsFwd B w ∨ IsBwd B w

/-- A vertex where the two cycle edges point in opposite directions along the cycle blocks orientation. -/
lemma not_oriented_of_turn {B : Mat n} {m : ℕ} {w : Fin (m + 1) → Fin n} (i : Fin (m + 1))
    (h : (0 < B (w (i - 1)) (w i) ∧ B (w i) (w (i + 1)) < 0) ∨
      (B (w (i - 1)) (w i) < 0 ∧ 0 < B (w i) (w (i + 1)))) : ¬ (IsFwd B w ∨ IsBwd B w) := by
  have r1 : finRotate (m + 1) (i - 1) = i := by rw [finRotate_apply, sub_add_cancel]
  have r2 : finRotate (m + 1) i = i + 1 := finRotate_apply _
  rintro (hf | hb)
  · have a := hf (i - 1); have b := hf i
    rw [r1] at a; rw [r2] at b
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · have a := hb (i - 1); have b := hb i
    rw [r1] at a; rw [r2] at b
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Case 1: `k` lies on a non-oriented chordless cycle of `B'`.** Then `μ_k B'` has a double arrow or a
non-oriented chordless cycle. -/
theorem case_on {B' : Mat n} (hB' : IsSkew B') {k : Fin n} (hco : CyclesOriented (mutate k B'))
    (hle : ∀ i j, |mutate k B' i j| ≤ 1) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B' w)
    (hno : ¬ (IsFwd B' w ∨ IsBwd B' w)) (hk : ∃ i, w i = k) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 + 1 := ⟨ℓ - 2, by have := hw.three; omega⟩
  obtain ⟨i0, hi0⟩ := hk
  -- rotate `k` to the last position
  set s : Fin (m + 1 + 1) := i0 + 1 with hs
  have hls : Fin.last (m + 1) + s = i0 := by
    rw [hs, add_comm i0 1, ← add_assoc, Fin.last_add_one, zero_add]
  have hw1 := shiftW_chordless s hw
  have hno1 : ¬ (IsFwd B' (shiftW s w) ∨ IsBwd B' (shiftW s w)) := by
    rw [shiftW_fwd, shiftW_bwd]; exact hno
  set w1 := shiftW s w with hw1def
  have hlast : w1 (Fin.last (m + 1)) = k := by rw [hw1def, shiftW, hls, hi0]
  have hm1 : 1 ≤ m := by have := hw.three; omega
  have hL1 : (Fin.last (m + 1) - 1 : Fin (m + 1 + 1)) = Fin.castSucc (Fin.last m) := last_sub_one
  have hL2 : (Fin.last (m + 1) + 1 : Fin (m + 1 + 1)) = 0 := Fin.last_add_one _
  by_cases hint : interiorAt B' w1 (Fin.last (m + 1))
  · rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · obtain rfl : m = 1 := by omega
      have := triangle_double hB' hw1 hint hno1
      have h2 : w1 2 = k := hlast
      rw [h2] at this
      have := hle (w1 1) (w1 0); omega
    · obtain ⟨hc, hf, hb⟩ := reduce_last hB' hm2 hw1 hint
      rw [hlast] at hc hf hb
      have := hco _ _ hc
      rw [hf, hb] at this
      exact hno1 this
  · -- `k` is a sink or a source of the cycle
    have hadjP : B' (w1 (Fin.castSucc (Fin.last m))) k ≠ 0 := by
      have := hw1.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last, hlast] at this
    have hadjq : B' k (w1 0) ≠ 0 := by
      have := hw1.adj (Fin.last (m + 1)); rwa [finRotate_last, hlast] at this
    unfold interiorAt at hint
    rw [hL1, hL2, hlast] at hint
    push Not at hint
    have hturn : (0 < B' (w1 (Fin.castSucc (Fin.last m))) k ∧ B' k (w1 0) < 0) ∨
        (B' (w1 (Fin.castSucc (Fin.last m))) k < 0 ∧ 0 < B' k (w1 0)) := by
      rcases lt_or_gt_of_ne hadjP with h1 | h1 <;> rcases lt_or_gt_of_ne hadjq with h2 | h2
      · exact absurd (hint.2 h1) (not_le.2 h2)
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd (hint.1 h1) (not_le.2 h2)
    have hsrc : (0 ≤ B' (w1 (Fin.last (m + 1))) (w1 (Fin.castSucc (Fin.last m))) ∧
        0 ≤ B' (w1 (Fin.last (m + 1))) (w1 0)) ∨
        (B' (w1 (Fin.last (m + 1))) (w1 (Fin.castSucc (Fin.last m))) ≤ 0 ∧
          B' (w1 (Fin.last (m + 1))) (w1 0) ≤ 0) := by
      rw [hlast, hB' (w1 (Fin.castSucc (Fin.last m))) k]
      rcases hturn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    -- in `μ_k B'` the cycle is chordless and `k` still turns
    have hc : IsChordlessCycle (mutate k B') w1 := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : m = 1 := by omega
        refine ⟨hw1.three, hw1.inj, fun i => ?_, fun i j hij h1 h2 => by fin_cases i <;> fin_cases j <;>
          simp_all [finRotate_apply]⟩
        have h2k : w1 2 = k := hlast
        have hne01 : w1 0 ≠ k := fun e => absurd (hw1.inj (e.trans h2k.symm)) (by decide)
        have hne11 : w1 1 ≠ k := fun e => absurd (hw1.inj (e.trans h2k.symm)) (by decide)
        fin_cases i
        · show mutate k B' (w1 0) (w1 1) ≠ 0
          rw [mutate_apply_of_same hB' hne01 hne11]
          · exact hw1.adj 0
          · have e1 : (Fin.castSucc (Fin.last 1) : Fin 3) = 1 := rfl
            rw [e1, hlast] at hsrc
            rcases hsrc with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨b, a⟩
            · exact Or.inr ⟨b, a⟩
        · show mutate k B' (w1 1) (w1 2) ≠ 0
          have r1 : finRotate (1 + 1 + 1) 1 = 2 := rfl
          rw [h2k, mutate_apply_k_right]
          exact neg_ne_zero.2 (by have := hw1.adj 1; rwa [r1, h2k] at this)
        · show mutate k B' (w1 2) (w1 0) ≠ 0
          have r2 : finRotate (1 + 1 + 1) 2 = 0 := rfl
          rw [h2k, mutate_apply_k_left]
          exact neg_ne_zero.2 (by have := hw1.adj 2; rwa [r2, h2k] at this)
      · have := (flip_last hB' hm2 hw1 hsrc).2
        rwa [hlast] at this
    have := hco _ _ hc
    refine not_oriented_of_turn (B := mutate k B') (Fin.last (m + 1)) ?_ this
    rw [hL1, hL2, hlast, mutate_apply_k_right, mutate_apply_k_left]
    rcases hturn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith

end FiniteType

end QuiverMutation
