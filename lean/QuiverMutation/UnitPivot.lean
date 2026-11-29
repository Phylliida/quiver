import QuiverMutation.UnitBlockCycle
import QuiverMutation.UnitRad
import QuiverMutation.UnitUnique

/-!
# The pivot companion

When the final source game blocks at `p`, the algorithm distinguishes `π = p` instead. The explicit matrix
`Dmat B π` (Cartan signs `-|b_ab|` off `π`, the row `b_πj` of `B` at `π`) is then an admissible companion
(`pivot_admissible`), hence equal to the true companion up to simultaneous sign changes (`pivot_aT`).

Hypotheses at the block: `B` is acyclic off `π` (a ranking `r`), the true companion `S` is positive semidefinite
with `RadAt S π`, and there is a nonzero isotropic `x₀` on whose support `π` is a sink (`block_radical`).

Proof of admissibility, chordless cycle `w` by chordless cycle:
* `w` avoids `π`: it lies in the acyclic part, so it is not oriented, so it supports an isotropic vector
  vanishing at `π` (`blocking_radical`), contradicting `RadAt S π`;
* `w` through `π`, oriented: exactly one of the two `π`-edges of `w` has `D > 0` (the outgoing one);
* `w` through `π`, not oriented: its isotropic vector has the support of `x₀` (`RadAt.supp`), on which `π` is a
  sink, so no edge of `w` has `D > 0`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The pivot companion: Cartan signs off `π`, the row of `B` at `π`. -/
def Dmat (B : Mat n) (π : Fin n) : Mat n := fun a b =>
  if a = b then 2 else if a = π then B π b else if b = π then B π a else -|B a b|

lemma Dmat_symm {B : Mat n} (hB : IsSkew B) (π a b : Fin n) : Dmat B π a b = Dmat B π b a := by
  unfold Dmat
  by_cases hab : a = b
  · rw [hab]
  rw [if_neg hab, if_neg (Ne.symm hab)]
  by_cases ha : a = π
  · rw [if_pos ha, if_neg (fun h => hab (ha.trans h.symm)), if_pos ha]
  · rw [if_neg ha]
    by_cases hb : b = π
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb, if_neg ha, hB a b, abs_neg]

lemma Dmat_left {B : Mat n} {π b : Fin n} (hb : π ≠ b) : Dmat B π π b = B π b := by
  unfold Dmat; rw [if_neg hb, if_pos rfl]

lemma Dmat_right {B : Mat n} {π a : Fin n} (ha : a ≠ π) : Dmat B π a π = B π a := by
  unfold Dmat; rw [if_neg ha, if_neg ha, if_pos rfl]

lemma Dmat_pos {B : Mat n} {π a b : Fin n} (hab : a ≠ b) (h : 0 < Dmat B π a b) :
    (a = π ∧ 0 < B π b) ∨ (b = π ∧ 0 < B π a) := by
  unfold Dmat at h; rw [if_neg hab] at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨h2, h⟩
  · exact absurd h (not_lt.2 (neg_nonpos.2 (abs_nonneg _)))

lemma cyc_ne {B : Mat n} (hB : IsSkew B) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) (i : Fin ℓ) :
    w i ≠ w (finRotate ℓ i) := fun h => hw.adj i (by
  rw [h]; have := hB (w (finRotate ℓ i)) (w (finRotate ℓ i)); omega)

/-- A cycle in a part of `B` with a ranking is not oriented. -/
lemma not_oriented_of_rank {B : Mat n} {P : Fin n → Prop} (r : Fin n → ℕ)
    (hr : ∀ a b, P a → P b → 0 < B a b → r a < r b) (hB : IsSkew B) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle B w) (hP : ∀ i, P (w i)) : ¬ (IsFwd B w ∨ IsBwd B w) := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, by have := hw.three; omega⟩, Finset.mem_univ _⟩
  rintro (hf | hb)
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => r (w i)) hne
    have := hr _ _ (hP i) (hP _) (hf i)
    have := hi (finRotate ℓ i) (Finset.mem_univ _); omega
  · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => r (w i)) hne
    have := hr (w (finRotate ℓ i)) (w i) (hP _) (hP i) (by rw [hB]; have := hb i; omega)
    have := hi (finRotate ℓ i) (Finset.mem_univ _); omega

/-- **The pivot companion is admissible.** -/
theorem pivot_admissible {S B : Mat n} (hB : IsSkew B) (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {π : Fin n} (hrad : RadAt S π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b)
    {x0 : Vec n} (hx0 : x0 ≠ 0) (hq0 : bil S x0 x0 = 0) (hsink : ∀ j, x0 j ≠ 0 → B π j ≤ 0) :
    Admissible (Dmat B π) B := by
  classical
  refine ⟨fun i => by simp [Dmat], fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · unfold Dmat; rw [if_neg hij]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2, hB, abs_neg]
    · rw [abs_neg, abs_abs]
  set F := Finset.univ.filter fun i => 0 < Dmat B π (w i) (w (finRotate ℓ i))
  by_cases hπ : ∃ i0, w i0 = π
  swap
  · push Not at hπ
    have hno := not_oriented_of_rank r hr hB hw hπ
    obtain ⟨x, hx, hq, hsupp⟩ := blocking_radical hadm hsym hB hpsd hw hno
    refine absurd (hrad x hx hq) (not_not.2 ?_)
    by_contra h
    obtain ⟨i, hi⟩ := (hsupp π).1 h
    exact hπ i hi
  obtain ⟨i0, hi0⟩ := hπ
  by_cases ho : IsFwd B w ∨ IsBwd B w
  · rw [iff_true_intro ho, iff_true]
    rcases ho with hf | hb
    · have hF : F = {i0} := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases Dmat_pos (cyc_ne hB hw i) h with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact hw.inj (h1.trans hi0.symm)
          · have := hf i; rw [h1, hB] at this; omega
        · rintro rfl
          rw [hi0, Dmat_left (hi0 ▸ cyc_ne hB hw i)]
          have := hf i; rwa [hi0] at this
      rw [hF, Finset.card_singleton]; exact odd_one
    · set i1 := (finRotate ℓ).symm i0
      have hi1 : finRotate ℓ i1 = i0 := Equiv.apply_symm_apply _ _
      have hF : F = {i1} := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases Dmat_pos (cyc_ne hB hw i) h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · have := hb i; rw [h1] at this; omega
          · have : finRotate ℓ i = i0 := hw.inj (h1.trans hi0.symm)
            rw [← hi1] at this; exact (finRotate ℓ).injective this
        · rintro rfl
          have hne := cyc_ne hB hw i1
          rw [hi1, hi0] at hne
          rw [hi1, hi0, Dmat_right hne]
          have := hb i1; rw [hi1, hi0] at this; rw [hB]; omega
      rw [hF, Finset.card_singleton]; exact odd_one
  · rw [iff_false_intro ho, iff_false]
    obtain ⟨x, hx, hq, hsupp⟩ := blocking_radical hadm hsym hB hpsd hw ho
    have hs : ∀ i, B π (w i) ≤ 0 := fun i =>
      hsink _ (hrad.supp hsym hpsd hx0 hq0 hq ((hsupp (w i)).2 ⟨i, rfl⟩))
    have hF : F = ∅ := Finset.filter_eq_empty_iff.2 fun i _ h => by
      rcases Dmat_pos (cyc_ne hB hw i) h with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact absurd (hs _) (not_le.2 h2)
      · exact absurd (hs _) (not_le.2 h2)
    rw [hF, Finset.card_empty]; exact Nat.not_odd_zero

/-- **The true companion is the pivot companion up to simultaneous sign changes.** -/
theorem pivot_aT {S B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) (hadm : Admissible S B)
    (hsym : ∀ i j, S i j = S j i) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {π : Fin n} (hrad : RadAt S π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b)
    {x0 : Vec n} (hx0 : x0 ≠ 0) (hq0 : bil S x0 x0 = 0) (hsink : ∀ j, x0 j ≠ 0 → B π j ≤ 0) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S i j = ε i * ε j * Dmat B π i j :=
  admissible_unique hB hconn (pivot_admissible hB hadm hsym hpsd hrad r hr hx0 hq0 hsink) hadm
    (Dmat_symm hB π) hsym

end QuiverMutation
