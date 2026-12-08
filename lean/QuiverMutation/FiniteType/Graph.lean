import QuiverMutation.FiniteType.Cycles
import QuiverMutation.UnitBlockCycle

/-!
# Graph lemmas for 2-finite quivers (FZFT, milestone M2)

* `chordless_of_two_nbrs`: a vertex `v` with two distinct neighbours joined by a path avoiding `v` lies on a
  chordless cycle (take the shortest such path);
* `chordless_of_not_isAcyclic`: a quiver whose underlying graph (`CKFin.ugraph`) is not a forest has a
  chordless cycle;
* `not_oriented_of_isAcyclic`: in an acyclic quiver no cycle is cyclically oriented;
* consequences for acyclic 2-finite quivers: their graph is a forest (`forest_of_twoFinite_acyclic`) and a
  vertex has at most one neighbour in any connected vertex set avoiding it (`unique_nbr_of_twoFinite_acyclic`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- `f 0 — f 1 — ⋯ — f k` is an (undirected) path of `B` inside `H`. -/
def IsUPathIn (B : Mat n) (H : Fin n → Prop) (f : ℕ → Fin n) (k : ℕ) : Prop :=
  (∀ i ≤ k, H (f i)) ∧ ∀ i < k, B (f i) (f (i + 1)) ≠ 0

namespace IsUPathIn

variable {B : Mat n} {H : Fin n → Prop} {f : ℕ → Fin n} {k : ℕ}

/-- The prefix `f 0 — ⋯ — f i`. -/
lemma prefix_ (h : IsUPathIn B H f k) {i : ℕ} (hi : i ≤ k) : IsUPathIn B H f i :=
  ⟨fun m hm => h.1 m (by omega), fun m hm => h.2 m (by omega)⟩

/-- Cutting out the stretch strictly between positions `i` and `j`, given an edge `f i — f j`. -/
lemma shortcut (h : IsUPathIn B H f k) {i j : ℕ} (hij : i < j) (hj : j ≤ k) (hB : B (f i) (f j) ≠ 0) :
    IsUPathIn B H (fun m => if m ≤ i then f m else f (m + (j - i - 1))) (k - (j - i - 1)) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · beta_reduce
    split_ifs
    · exact h.1 _ (by omega)
    · exact h.1 _ (by omega)
  · beta_reduce
    by_cases h1 : m + 1 ≤ i
    · rw [if_pos (by omega), if_pos h1]; exact h.2 m (by omega)
    by_cases h2 : m = i
    · subst h2; rw [if_pos le_rfl, if_neg (by omega), show m + 1 + (j - m - 1) = j by omega]; exact hB
    rw [if_neg (by omega), if_neg h1, show m + 1 + (j - i - 1) = m + (j - i - 1) + 1 by omega]
    exact h.2 _ (by omega)

/-- Cutting out a repetition `f i = f j`. -/
lemma cut (h : IsUPathIn B H f k) {i j : ℕ} (hij : i < j) (hj : j ≤ k) (he : f i = f j) :
    IsUPathIn B H (fun m => if m ≤ i then f m else f (m + (j - i))) (k - (j - i)) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · beta_reduce
    split_ifs
    · exact h.1 _ (by omega)
    · exact h.1 _ (by omega)
  · beta_reduce
    by_cases h1 : m + 1 ≤ i
    · rw [if_pos (by omega), if_pos h1]; exact h.2 m (by omega)
    by_cases h2 : m = i
    · subst h2
      rw [if_pos le_rfl, if_neg (by omega), show m + 1 + (j - m) = j + 1 by omega, he]
      exact h.2 j (by omega)
    rw [if_neg (by omega), if_neg h1, show m + 1 + (j - i) = m + (j - i) + 1 by omega]
    exact h.2 _ (by omega)

end IsUPathIn

/-- **Two neighbours joined by a path close a chordless cycle.** If `v ∉ H` is joined to the two distinct
ends of a path inside `H`, then `B` has a chordless cycle with vertices in `{v} ∪ H` through `v`. -/
theorem chordless_of_two_nbrs {B : Mat n} (hB : IsSkew B) {H : Fin n → Prop} {v : Fin n} (hv : ¬ H v)
    (hblk : ∃ k f, IsUPathIn B H f k ∧ f 0 ≠ f k ∧ B v (f 0) ≠ 0 ∧ B v (f k) ≠ 0) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w ∧ (∀ i, w i = v ∨ H (w i)) ∧ ∃ i, w i = v := by
  classical
  let P : ℕ → Prop := fun k => ∃ f, IsUPathIn B H f k ∧ f 0 ≠ f k ∧ B v (f 0) ≠ 0 ∧ B v (f k) ≠ 0
  have hP : ∃ k, P k := hblk
  obtain ⟨f, hf, hne, hf0, hfk⟩ := Nat.find_spec hP
  set k := Nat.find hP with hk
  have hmin : ∀ k' < k, ¬ P k' := fun k' h => Nat.find_min hP h
  have hk1 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact absurd (by rw [h]) hne
    · exact h
  -- `f` is injective on `[0, k]`
  have hinj : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j := fun i j hi hj he => by
    by_contra hne'
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi he.symm (Ne.symm hne') (by omega)
    have hc := hf.cut hlt hj he
    have hend : (if k - (j - i) ≤ i then f (k - (j - i)) else f (k - (j - i) + (j - i))) = f k := by
      split_ifs with h
      · rw [show k - (j - i) = i by omega, he, show j = k by omega]
      · rw [show k - (j - i) + (j - i) = k by omega]
    refine hmin (k - (j - i)) (by omega) ⟨_, hc, ?_, ?_, ?_⟩
    · rw [hend]; simp only [Nat.zero_le, if_true]; exact hne
    · simp only [Nat.zero_le, if_true]; exact hf0
    · rw [hend]; exact hfk
  -- interior vertices are not joined to `v`
  have hint : ∀ i, 0 < i → i < k → B v (f i) = 0 := fun i hi0 hik => by
    by_contra hne'
    exact hmin i hik ⟨f, hf.prefix_ hik.le, fun e => by have := hinj 0 i (by omega) (by omega) e; omega,
      hf0, hne'⟩
  -- no chords along the path
  have hchord : ∀ i j, i + 2 ≤ j → j ≤ k → B (f i) (f j) = 0 := fun i j hij hj => by
    by_contra hpos
    have hs := hf.shortcut (show i < j by omega) hj hpos
    refine hmin (k - (j - i - 1)) (by omega) ⟨_, hs, ?_, ?_, ?_⟩
    · simp only [Nat.zero_le, if_true]
      rw [if_neg (by omega), show k - (j - i - 1) + (j - i - 1) = k by omega]; exact hne
    · simp only [Nat.zero_le, if_true]; exact hf0
    · rw [if_neg (by omega), show k - (j - i - 1) + (j - i - 1) = k by omega]; exact hfk
  -- the cycle `f 0, …, f k, v`
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m + 1 + 1 := by omega
  let w : Fin (m + 1 + 1 + 1) → Fin n := fun i => if i.val ≤ k then f i.val else v
  have hw_le : ∀ i : Fin (m + 1 + 1 + 1), i.val ≤ k → w i = f i.val := fun i h => if_pos h
  have hw_last : ∀ i : Fin (m + 1 + 1 + 1), ¬ i.val ≤ k → w i = v := fun i h => if_neg h
  have hrot := rot_val' hm1
  have hvv : B v v = 0 := by have := hB v v; omega
  have hcyc : IsChordlessCycle B w := by
    refine ⟨by omega, fun i j he => ?_, fun i => ?_, fun i j hij hj hi => ?_⟩
    · apply Fin.ext
      by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
      · rw [hw_le i hi, hw_le j hj] at he; exact hinj _ _ hi hj he
      · rw [hw_le i hi, hw_last j hj] at he; exact absurd (he ▸ hf.1 _ hi) hv
      · rw [hw_last i hi, hw_le j hj] at he; exact absurd (he ▸ hf.1 _ hj) hv
      · have := i.isLt; have := j.isLt; omega
    · have hr' := hrot i
      by_cases h1 : i.val < k
      · rw [if_neg (by omega)] at hr'
        rw [hw_le i (by omega), hw_le _ (by omega), hr']; exact hf.2 _ h1
      by_cases h2 : i.val = k
      · rw [if_neg (by omega)] at hr'
        rw [hw_le i (by omega), hw_last _ (by omega), h2, hB]; exact neg_ne_zero.2 hfk
      · rw [if_pos (by have := i.isLt; omega)] at hr'
        rw [hw_last i (by omega), hw_le _ (by omega), hr']; exact hf0
    · have hri := hrot i; have hrj := hrot j
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hj' : j.val ≠ (finRotate _ i).val := fun h => hj (Fin.ext h)
      have hi' : i.val ≠ (finRotate _ j).val := fun h => hi (Fin.ext h)
      by_cases hik : i.val ≤ k <;> by_cases hjk : j.val ≤ k
      · rw [hw_le i hik, hw_le j hjk]
        rw [if_neg (by omega)] at hri hrj
        rcases lt_or_gt_of_ne hij' with h | h
        · exact hchord _ _ (by omega) hjk
        · rw [hB, hchord _ _ (by omega) hik, neg_zero]
      · rw [hw_le i hik, hw_last j hjk]
        rw [if_neg (by omega)] at hri
        rw [if_pos (by have := j.isLt; omega)] at hrj
        rw [hB, hint _ (by omega) (by omega), neg_zero]
      · rw [hw_last i hik, hw_le j hjk]
        rw [if_neg (by omega)] at hrj
        rw [if_pos (by have := i.isLt; omega)] at hri
        exact hint _ (by omega) (by omega)
      · have := i.isLt; have := j.isLt; omega
  refine ⟨_, w, hcyc, fun i => ?_, ⟨Fin.last _, hw_last _ (by simp; omega)⟩⟩
  by_cases h : i.val ≤ k
  · rw [hw_le i h]; exact Or.inr (hf.1 _ h)
  · exact Or.inl (hw_last i h)

/-- **A non-forest has a chordless cycle.** -/
theorem chordless_of_not_isAcyclic {B : Mat n} (hB : IsSkew B) (h : ¬ (CKFin.ugraph B).IsAcyclic) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w := by
  classical
  unfold SimpleGraph.IsAcyclic at h
  push Not at h
  obtain ⟨v, c, hc⟩ := h
  have hm3 : 3 ≤ c.length := hc.three_le_length
  set m := c.length with hmdef
  have hinj : ∀ a b : ℕ, a < m → b < m → c.getVert a = c.getVert b → a = b := by
    intro a b ha hb hab
    exact hc.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) hab
  have hadj : ∀ a : ℕ, a < m → B (c.getVert a) (c.getVert (a + 1)) ≠ 0 := fun a ha =>
    (CKFin.ugraph_adj_iff hB).1 (c.adj_getVert_succ ha)
  have hfm : c.getVert m = v := by simp [hmdef]
  have hf0 : c.getVert 0 = v := by simp
  -- the path `c₁, …, c_{m-1}` avoids `v = c₀` and joins two neighbours of `v`
  obtain ⟨ℓ, w, hw, -⟩ := chordless_of_two_nbrs hB (H := fun x => x ≠ v) (v := v) (by simp)
    ⟨m - 2, fun i => c.getVert (i + 1), ⟨fun i hi e => by
      simp only at e
      have := hinj (i + 1) 0 (by omega) (by omega) (by rw [e, hf0]); omega,
      fun i hi => by have := hadj (i + 1) (by omega); simpa only [add_assoc] using this⟩,
      fun e => by have := hinj 1 (m - 2 + 1) (by omega) (by omega) (by simpa using e); omega,
      by have := hadj 0 (by omega); rwa [hf0] at this,
      by
        have := hadj (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega, hfm] at this
        show B v (c.getVert (m - 2 + 1)) ≠ 0
        rw [hB, show m - 2 + 1 = m - 1 by omega]; exact neg_ne_zero.2 this⟩
  exact ⟨ℓ, w, hw⟩

/-- **In an acyclic quiver no cycle is cyclically oriented.** -/
theorem not_oriented_of_isAcyclic {B : Mat n} (hB : IsSkew B) (ha : IsAcyclic B) {ℓ : ℕ}
    {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) : ¬ (IsFwd B w ∨ IsBwd B w) := by
  obtain ⟨σ, hσ⟩ := ha
  -- arrows increase the position `σ⁻¹`
  have hinc : ∀ x y, 0 < B x y → (σ.symm x : ℕ) < σ.symm y := fun x y hxy => by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hσ (σ.symm y) (σ.symm x) hlt
      simp only [relabel_apply, Equiv.apply_symm_apply] at this
      rw [hB] at this; omega
    · have : x = y := σ.symm.injective (Fin.ext heq.symm)
      subst this; have := hB x x; omega
  have hsum : ∑ i, ((σ.symm (w (finRotate ℓ i)) : ℕ) : ℤ) = ∑ i, ((σ.symm (w i) : ℕ) : ℤ) :=
    Equiv.sum_comp (finRotate ℓ) (fun i => ((σ.symm (w i) : ℕ) : ℤ))
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, by have := hw.three; omega⟩, by simp⟩
  rintro (hf | hb)
  · have : ∑ i, ((σ.symm (w i) : ℕ) : ℤ) < ∑ i, ((σ.symm (w (finRotate ℓ i)) : ℕ) : ℤ) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => by have := hinc _ _ (hf i); omega
    omega
  · have : ∑ i, ((σ.symm (w (finRotate ℓ i)) : ℕ) : ℤ) < ∑ i, ((σ.symm (w i) : ℕ) : ℤ) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => by
        have := hinc _ _ (by rw [hB]; linarith [hb i]); omega
    omega

/-- **An acyclic 2-finite quiver has a forest as underlying graph.** -/
theorem forest_of_twoFinite_acyclic {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (ha : IsAcyclic B) :
    (CKFin.ugraph B).IsAcyclic := by
  by_contra h
  obtain ⟨ℓ, w, hw⟩ := chordless_of_not_isAcyclic hB h
  exact not_oriented_of_isAcyclic hB ha hw (h2.chordless_oriented hB hw)

/-- **In an acyclic 2-finite quiver a vertex `v ∉ H` has no two distinct neighbours joined by a path in
`H`.** -/
theorem no_two_nbrs_of_twoFinite_acyclic {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (ha : IsAcyclic B)
    {H : Fin n → Prop} {v : Fin n} (hv : ¬ H v) {k : ℕ} {f : ℕ → Fin n} (hf : IsUPathIn B H f k)
    (h0 : B v (f 0) ≠ 0) (hk : B v (f k) ≠ 0) : f 0 = f k := by
  by_contra hne
  obtain ⟨ℓ, w, hw, -, -⟩ := chordless_of_two_nbrs hB hv ⟨k, f, hf, hne, h0, hk⟩
  exact not_oriented_of_isAcyclic hB ha hw (h2.chordless_oriented hB hw)

end FiniteType

end QuiverMutation
