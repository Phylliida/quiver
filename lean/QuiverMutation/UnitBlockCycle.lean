import QuiverMutation.UnitBlock

/-!
# A blocked source game closes a non-oriented chordless cycle

Setting of the source game: `H` is a vertex set on which `B` is acyclic (witnessed by a ranking `r` that
increases along arrows), `v ∉ H` is the distinguished vertex and `z_i = b_vi`. Suppose `p ∈ H` has `z_p > 0`, no
strict `H`-ancestor of `p` has `z > 0`, but some strict `H`-ancestor has `z < 0`.

Take a shortest directed `H`-path `q = f 0 → ⋯ → f k = p` with `z_q < 0` (`block_cycle`). Its interior has
`z = 0` (a negative interior vertex would give a shorter path, a positive one is excluded), it has no chords
(a forward chord shortens it, a backward chord closes a directed cycle), and `q → v → p` closes it into a
chordless cycle. The cycle is not oriented: `q → f 1` is forward and `v → p` is backward. The only cycle vertex
with `z > 0` is `p`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `f 0 → f 1 → ⋯ → f k` is a directed path of `B` inside `H`. -/
def IsPathIn (B : Mat n) (H : Fin n → Prop) (f : ℕ → Fin n) (k : ℕ) : Prop :=
  (∀ i ≤ k, H (f i)) ∧ ∀ i < k, 0 < B (f i) (f (i + 1))

namespace IsPathIn

variable {B : Mat n} {H : Fin n → Prop} {f : ℕ → Fin n} {k : ℕ}

/-- The tail `f i → ⋯ → f k`. -/
lemma tail (h : IsPathIn B H f k) {i : ℕ} (hi : i ≤ k) : IsPathIn B H (fun m => f (m + i)) (k - i) :=
  ⟨fun m hm => h.1 _ (by omega), fun m hm => by
    have := h.2 (m + i) (by omega); rwa [show m + i + 1 = m + 1 + i by omega] at this⟩

/-- The path with the stretch strictly between positions `i` and `j` cut out, given an arrow `f i → f j`. -/
lemma shortcut (h : IsPathIn B H f k) {i j : ℕ} (hij : i < j) (hj : j ≤ k) (hB : 0 < B (f i) (f j)) :
    IsPathIn B H (fun m => if m ≤ i then f m else f (m + (j - i - 1))) (k - (j - i - 1)) := by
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

/-- A ranking that increases along arrows increases along paths. -/
lemma rank_lt (h : IsPathIn B H f k) {r : Fin n → ℕ} (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : r (f i) < r (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := hr _ _ (h.1 j (by omega)) (h.1 (j + 1) hj) (h.2 j (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
    · exact (ih hlt (by omega)).trans hstep
    · exact hstep

end IsPathIn

/-- **The ancestor cycle.** A vertex `p` with `z_p > 0` and a strict `H`-ancestor with `z ≠ 0` lies on a
non-oriented chordless cycle through `v`, made of `v` and a shortest path `q ⇝ p` from a nonzero vertex; the
cycle vertices with `z ≠ 0` are `p` and `q`. -/
theorem ancestor_cycle {B : Mat n} (hB : IsSkew B) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hblk : ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ B v (f 0) ≠ 0) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w ∧ ¬ (IsFwd B w ∨ IsBwd B w) ∧
      (∀ i, w i = v ∨ H (w i)) ∧ (∃ i, w i = v) ∧ (∃ i, w i = p) ∧ (∀ i, B p (w i) ≤ 0) ∧
      ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ ∀ i, B v (w i) ≠ 0 → w i = p ∨ w i = f 0 := by
  classical
  let P : ℕ → Prop := fun k => ∃ f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ B v (f 0) ≠ 0
  have hP : ∃ k, P k := hblk
  obtain ⟨f, hf, hk1, hfk, hf0⟩ := Nat.find_spec hP
  set k := Nat.find hP with hk
  have hmin : ∀ k' < k, ¬ P k' := fun k' h => Nat.find_min hP h
  have hvv : B v v = 0 := by have := hB v v; omega
  -- the ranking increases along `f`, so `f` is injective on `[0, k]`
  have hinj : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j := fun i j hi hj he => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hf.rank_lt hr h hj; rw [he] at this; omega
    · have := hf.rank_lt hr h hi; rw [he] at this; omega
  -- interior vertices are not joined to `v`
  have hint : ∀ i, 0 < i → i < k → B v (f i) = 0 := fun i hi0 hik => by
    have ht := hf.tail (i := i) (by omega)
    have hend : (fun m => f (m + i)) (k - i) = p := by simp only; rw [Nat.sub_add_cancel (by omega)]; exact hfk
    by_contra hne
    exact hmin (k - i) (by omega) ⟨_, ht, by omega, hend, by simpa using hne⟩
  -- no chords along the path
  have hchord : ∀ i j, i + 2 ≤ j → j ≤ k → B (f i) (f j) = 0 := fun i j hij hj => by
    rcases lt_trichotomy (B (f i) (f j)) 0 with hneg | h0 | hpos
    · have h1 := hf.rank_lt hr (show i < j by omega) hj
      have h2 := hr _ _ (hf.1 j hj) (hf.1 i (by omega)) (by rw [hB]; omega)
      omega
    · exact h0
    · have hs := hf.shortcut (show i < j by omega) hj hpos
      refine absurd ⟨_, hs, by omega, ?_, ?_⟩ (hmin (k - (j - i - 1)) (by omega))
      · rw [if_neg (by omega), show k - (j - i - 1) + (j - i - 1) = k by omega]; exact hfk
      · rw [if_pos (Nat.zero_le _)]; exact hf0
  -- the cycle `f 0, …, f k, v`
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m + 1 + 1 := by omega
  let w : Fin (m + 1 + 1 + 1) → Fin n := fun i => if i.val ≤ k then f i.val else v
  have hw_le : ∀ i : Fin (m + 1 + 1 + 1), i.val ≤ k → w i = f i.val := fun i h => if_pos h
  have hw_last : ∀ i : Fin (m + 1 + 1 + 1), ¬ i.val ≤ k → w i = v := fun i h => if_neg h
  have hrot := rot_val' hm1
  have hpv : B p v < 0 := by rw [hB]; omega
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
        rw [hw_le i (by omega), hw_le _ (by omega), hr']; exact (hf.2 _ h1).ne'
      by_cases h2 : i.val = k
      · rw [if_neg (by omega)] at hr'
        rw [hw_le i (by omega), hw_last _ (by omega), h2, hfk]; exact hpv.ne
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
  refine ⟨_, w, hcyc, ?_, fun i => ?_, ⟨Fin.last _, hw_last _ (by simp; omega)⟩,
    ⟨⟨k, by omega⟩, by rw [hw_le _ le_rfl]; exact hfk⟩, fun i => ?_, k, f, hf, hk1, hfk, fun i hi => ?_⟩
  · rintro (hfw | hbw)
    · have h := hfw ⟨k, by omega⟩
      have hr' := hrot ⟨k, by omega⟩
      rw [if_neg (by simp; omega)] at hr'
      rw [hw_le _ le_rfl, hw_last _ (by simp only [hr']; omega)] at h
      simp only at h; rw [hfk] at h; exact absurd h (not_lt.2 hpv.le)
    · have h := hbw 0
      have hr' := hrot 0
      rw [if_neg (by simp)] at hr'
      rw [hw_le _ (by simp), hw_le _ (by simp only [hr']; simp; omega)] at h
      simp only [Fin.val_zero] at h
      rw [show (finRotate (m + 1 + 1 + 1) 0).val = 1 from hr'.trans (by simp)] at h
      exact absurd (hf.2 0 (by omega)) (not_lt.2 h.le)
  · by_cases h : i.val ≤ k
    · rw [hw_le i h]; exact Or.inr (hf.1 _ h)
    · exact Or.inl (hw_last i h)
  · by_cases h : i.val ≤ k
    · rw [hw_le i h]
      rcases lt_or_eq_of_le h with hlt | heq
      · rw [hB]
        by_cases h1 : i.val + 1 = k
        · have := hf.2 i.val (by omega); rw [h1, hfk] at this; linarith
        · rw [← hfk, hchord _ _ (by omega) le_rfl, neg_zero]
      · rw [heq, hfk]; have := hB p p; omega
    · rw [hw_last i h]; exact hpv.le
  · by_cases h : i.val ≤ k
    · rw [hw_le i h] at hi ⊢
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · rw [h0]; exact Or.inr rfl
      rcases lt_or_eq_of_le h with hlt | heq
      · exact absurd (hint _ h0 hlt) hi
      · rw [heq]; exact Or.inl hfk
    · rw [hw_last i h] at hi; exact absurd hvv hi

/-- **The blocking graph lemma.** If moreover no strict `H`-ancestor of `p` has `z > 0`, the only cycle vertex
with `z > 0` is `p`. -/
theorem block_cycle {B : Mat n} (hB : IsSkew B) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hanc : ∀ k f, IsPathIn B H f k → 0 < k → f k = p → B v (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B H f k ∧ f k = p ∧ B v (f 0) < 0) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w ∧ ¬ (IsFwd B w ∨ IsBwd B w) ∧
      (∀ i, w i = v ∨ H (w i)) ∧ (∃ i, w i = v) ∧ (∃ i, w i = p) ∧ (∀ i, B p (w i) ≤ 0) ∧
      ∀ i, 0 < B v (w i) → w i = p := by
  obtain ⟨k, f, hf, hfk, hf0⟩ := hblk
  have hk : 0 < k := by
    by_contra h0
    rw [show k = 0 by omega] at hfk; rw [hfk] at hf0; exact absurd hf0 (not_lt.2 hzp.le)
  obtain ⟨ℓ, w, hw, hno, hmem, hv', hp', hsink, k', f', hf', hk', hfk', hz⟩ :=
    ancestor_cycle hB hv r hr hzp ⟨k, f, hf, hk, hfk, hf0.ne⟩
  refine ⟨ℓ, w, hw, hno, hmem, hv', hp', hsink, fun i hi => ?_⟩
  rcases hz i hi.ne' with h | h
  · exact h
  · rw [h] at hi; exact absurd (hanc k' f' hf' hk' hfk') (not_le.2 hi)

/-- **A block in a positive semidefinite admissible companion.** The cycle of `block_cycle` supports an
isotropic vector `x ≠ 0` with `x_v ≠ 0`, `x_p ≠ 0`, support in `{v} ∪ H`, and `p` the only support vertex
with `z > 0`; `p` is a sink on the support. -/
theorem block_radical {S B : Mat n} (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i) (hB : IsSkew B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hanc : ∀ k f, IsPathIn B H f k → 0 < k → f k = p → B v (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B H f k ∧ f k = p ∧ B v (f 0) < 0) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ x v ≠ 0 ∧ x p ≠ 0 ∧ (∀ j, x j ≠ 0 → j = v ∨ H j) ∧
      (∀ j, x j ≠ 0 → B p j ≤ 0) ∧ ∀ j, x j ≠ 0 → 0 < B v j → j = p := by
  obtain ⟨ℓ, w, hw, hno, hmem, ⟨iv, hiv⟩, ⟨ip, hip⟩, hsink, hpos⟩ := block_cycle hB hv r hr hzp hanc hblk
  obtain ⟨x, hx, hq, hsupp⟩ := blocking_radical hadm hsym hB hpsd hw hno
  refine ⟨x, hx, hq, (hsupp v).2 ⟨iv, hiv⟩, (hsupp p).2 ⟨ip, hip⟩, fun j hj => ?_, fun j hj => ?_,
    fun j hj hz => ?_⟩
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hmem i
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hsink i
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi] at hz ⊢; exact hpos i hz

/-- **The ancestor radical.** In a positive semidefinite admissible companion, a vertex `p` with `z_p > 0` and a
strict `H`-ancestor with `z ≠ 0` lies in the support of an isotropic vector `x ≠ 0` with `x_v ≠ 0` and support
in `{v} ∪ H`. -/
theorem ancestor_radical {S B : Mat n} (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i) (hB : IsSkew B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hblk : ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ B v (f 0) ≠ 0) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ x v ≠ 0 ∧ x p ≠ 0 ∧ ∀ j, x j ≠ 0 → j = v ∨ H j := by
  obtain ⟨ℓ, w, hw, hno, hmem, ⟨iv, hiv⟩, ⟨ip, hip⟩, -, -⟩ := ancestor_cycle hB hv r hr hzp hblk
  obtain ⟨x, hx, hq, hsupp⟩ := blocking_radical hadm hsym hB hpsd hw hno
  refine ⟨x, hx, hq, (hsupp v).2 ⟨iv, hiv⟩, (hsupp p).2 ⟨ip, hip⟩, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hmem i

end QuiverMutation
