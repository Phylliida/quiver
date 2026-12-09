import QuiverMutation.Restoring.Defs

/-!
# Normalization with a record of the moves (RESTO)

Tang's Lemma 4.1 (`Tang.normalize`, `Tang.normalize_strict`) only returns the endpoint of the normalized
word. Here the same proof is redone while recording the elementary moves:

* `Step B`: cancel `k k`, or swap adjacent `k j` when the current matrix (`gmutateSeq u B`) has `B k j = 0`;
  `Moves B` is the equivalence relation they generate (words read from the matrix `B`).
* `bubble_moves`, `normalize_moves`, `normalize_strict_moves`: as in `Tang/Normalize.lean`, plus
  `Moves s.B ks ks'`.
* `moves_nil_of_loop`: a word that returns a strict source to itself (matrix and vector) is move-equivalent to
  the empty word.
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

section General

variable {ι : Type*} [DecidableEq ι]

/-- One elementary move on words read from the matrix `B`. -/
inductive Step (B : Matrix ι ι ℤ) : List ι → List ι → Prop
  | cancel (u u' : List ι) (k : ι) : Step B (u ++ k :: k :: u') (u ++ u')
  | comm (u u' : List ι) (k j : ι) (h : gmutateSeq u B k j = 0) :
      Step B (u ++ k :: j :: u') (u ++ j :: k :: u')

/-- Move-equivalence of words read from `B`. -/
def Moves (B : Matrix ι ι ℤ) : List ι → List ι → Prop := Relation.EqvGen (Step B)

lemma Moves.refl' (B : Matrix ι ι ℤ) (w : List ι) : Moves B w w := Relation.EqvGen.refl w

lemma Moves.symm' {B : Matrix ι ι ℤ} {w w' : List ι} (h : Moves B w w') : Moves B w' w :=
  Relation.EqvGen.symm _ _ h

lemma Moves.trans' {B : Matrix ι ι ℤ} {w w' w'' : List ι} (h : Moves B w w') (h' : Moves B w' w'') :
    Moves B w w'' := Relation.EqvGen.trans _ _ _ h h'

lemma Moves.of_step {B : Matrix ι ι ℤ} {w w' : List ι} (h : Step B w w') : Moves B w w' :=
  Relation.EqvGen.rel _ _ h

lemma Step.append_right {B : Matrix ι ι ℤ} {w w' : List ι} (h : Step B w w') (x : List ι) :
    Step B (w ++ x) (w' ++ x) := by
  cases h with
  | cancel u u' k => simpa using Step.cancel (B := B) u (u' ++ x) k
  | comm u u' k j hz => simpa using Step.comm (B := B) u (u' ++ x) k j hz

lemma Moves.append_right {B : Matrix ι ι ℤ} {w w' : List ι} (h : Moves B w w') (x : List ι) :
    Moves B (w ++ x) (w' ++ x) := by
  induction h with
  | rel a b h => exact Moves.of_step (h.append_right x)
  | refl a => exact Moves.refl' B _
  | symm a b _ ih => exact ih.symm'
  | trans a b c _ _ ih ih' => exact ih.trans' ih'

lemma Step.append_left {B : Matrix ι ι ℤ} (p : List ι) {w w' : List ι} (h : Step (gmutateSeq p B) w w') :
    Step B (p ++ w) (p ++ w') := by
  cases h with
  | cancel u u' k => simpa using Step.cancel (B := B) (p ++ u) u' k
  | comm u u' k j hz =>
    have hz' : gmutateSeq (p ++ u) B k j = 0 := by rw [gmutateSeq_append]; exact hz
    simpa using Step.comm (B := B) (p ++ u) u' k j hz'

lemma Moves.append_left {B : Matrix ι ι ℤ} (p : List ι) {w w' : List ι} (h : Moves (gmutateSeq p B) w w') :
    Moves B (p ++ w) (p ++ w') := by
  induction h with
  | rel a b h => exact Moves.of_step (h.append_left p)
  | refl a => exact Moves.refl' B _
  | symm a b _ ih => exact ih.symm'
  | trans a b c _ _ ih ih' => exact ih.trans' ih'

/-- Forward elementary moves may cancel adjoining equal indices. -/
def Reduces (B : Matrix ι ι ℤ) : List ι → List ι → Prop := Relation.ReflTransGen (Step B)

lemma Reduces.refl' (B : Matrix ι ι ℤ) (w : List ι) : Reduces B w w := .refl

lemma Reduces.trans' {B : Matrix ι ι ℤ} {w w' w'' : List ι}
    (h : Reduces B w w') (h' : Reduces B w' w'') : Reduces B w w'' :=
  Relation.ReflTransGen.trans h h'

lemma Reduces.of_step {B : Matrix ι ι ℤ} {w w' : List ι} (h : Step B w w') : Reduces B w w' :=
  Relation.ReflTransGen.single h

lemma Reduces.moves {B : Matrix ι ι ℤ} {w w' : List ι} (h : Reduces B w w') : Moves B w w' := by
  induction h with
  | refl => exact Moves.refl' B _
  | tail _ hstep ih => exact ih.trans' (Moves.of_step hstep)

lemma Reduces.append_right {B : Matrix ι ι ℤ} {w w' : List ι} (h : Reduces B w w') (x : List ι) :
    Reduces B (w ++ x) (w' ++ x) := by
  induction h with
  | refl => exact Reduces.refl' B _
  | tail _ hstep ih => exact ih.trans' (Reduces.of_step (hstep.append_right x))

end General

section Normalize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bubble lemma with moves** (cf. `Tang.bubble`). -/
theorem bubble_reduces {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) :
    ∀ (pre : List ι) (k : ι), NonDecPath act pre s → act k →
      budget (s.run pre).B (s.run pre).v k < 2 * (s.run pre).v k →
      ∃ pre', pre'.length + 1 = pre.length ∧ (∀ x ∈ pre', act x) ∧ s.run pre' = s.run (pre ++ [k]) ∧
        Reduces s.B (pre ++ [k]) pre' := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro k _ hk hdec
    exact absurd (hb k hk) (by unfold Inc; simp only [St.run_nil] at hdec; omega)
  | append_singleton pre₀ j ih =>
    intro k hpath hk hdec
    rw [NonDecPath.append_iff, NonDecPath.singleton_iff] at hpath
    obtain ⟨hpre, hj, hincj⟩ := hpath
    set σ' := s.run pre₀ with hσ'
    have hgood' : Good act σ' := hs.run hpre.active
    have hnn' : ∀ i, 0 ≤ σ'.v i := hpre.nonneg hnn
    have hrun : s.run (pre₀ ++ [j]) = σ'.mut j := St.run_concat _ _ _
    rw [hrun] at hdec
    by_cases hjk : j = k
    · subst hjk
      refine ⟨pre₀, by simp, hpre.active, ?_, ?_⟩
      · rw [St.run_append, hrun, St.run_cons, St.run_nil, St.mut_mut hgood' hj]
      · have := Reduces.of_step (Step.cancel (B := s.B) pre₀ [] j)
        simpa using this
    · have hgood : Good act (σ'.mut j) := hgood'.mut hj
      have hnnσ : ∀ i, 0 ≤ (σ'.mut j).v i := St.nonneg_mut hnn' hincj
      have hni : budget (σ'.mut j).B (σ'.mut j).v j ≤ 2 * (σ'.mut j).v j := by
        have := St.excess_mut hgood' hj; unfold Inc at hincj; linarith
      have hz : (σ'.mut j).B k j = 0 := crit_pair hgood hnnσ hk hj hdec hni
      have hzt : σ'.B k j = 0 := by
        have : (σ'.mut j).B k j = -σ'.B k j := by simp
        linarith
      have hdec' : budget σ'.B σ'.v k < 2 * σ'.v k := by
        have e1 := St.budget_mut_of_zero (s := σ') hjk hzt
        have e2 := St.mut_v_of_ne (Ne.symm hjk) σ'
        rw [e1, e2] at hdec; exact hdec
      obtain ⟨pre₀', hlen, hact, hrun', hmv⟩ := ih k hpre hk hdec'
      refine ⟨pre₀' ++ [j], by simp [hlen], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · simp at hx; exact hx ▸ hj
      · rw [St.run_concat, hrun', St.run_concat, St.run_append, hrun,
          St.mut_comm hgood'.skew (Ne.symm hjk) hzt]
        rfl
      · have hjk0 : gmutateSeq pre₀ s.B j k = 0 := by
          rw [← St.run_B, ← hσ', hgood'.skew k j, hzt, neg_zero]
        have h1 : Reduces s.B (pre₀ ++ [j] ++ [k]) (pre₀ ++ [k] ++ [j]) := by
          have := Reduces.of_step (Step.comm (B := s.B) pre₀ [] j k hjk0)
          simpa using this
        exact h1.trans' (hmv.append_right [j])

/-- **Lemma 4.1 (non-strict) with moves.** -/
theorem normalize_reduces {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks ∧ Reduces s.B ks ks' := by
  induction hn : ks.length using Nat.strong_induction_on generalizing ks with
  | _ n ih =>
    rcases nonDec_or_split ks s hks with h | ⟨pre, k, post, heq, hp, hd⟩
    · exact ⟨ks, h, rfl, Reduces.refl' _ _⟩
    · have hk : act k := hks k (by simp [heq])
      obtain ⟨pre', hlen, hact, hrun, hmv⟩ := bubble_reduces hs hnn hb pre k hp hk hd
      have hks' : ∀ x ∈ pre' ++ post, act x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · exact hks x (by simp [heq, hx])
      have hlt : (pre' ++ post).length < n := by
        rw [← hn, heq]; simp; omega
      obtain ⟨ks', hp', hrun', hmv'⟩ := ih _ hlt (pre' ++ post) hks' rfl
      refine ⟨ks', hp', ?_, ?_⟩
      · rw [hrun', St.run_append, hrun, heq, ← St.run_append]
        simp
      · have h1 : Reduces s.B ks (pre' ++ post) := by
          have := hmv.append_right post
          rw [heq]; simpa using this
        exact h1.trans' hmv'

/-- **Lemma 4.1 (strict) with moves.** -/
theorem normalize_strict_reduces {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) : ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks ∧ Reduces s.B ks ks' := by
  obtain ⟨ks', hp, hrun, hmv⟩ := normalize_reduces hs hnn (fun k hk => le_of_lt (hb k hk)) ks hks
  exact ⟨ks', hp.strictPath hs hnn (fun i hi => ⟨hpos i hi, ne_of_gt (hb i hi)⟩), hrun, hmv⟩

/-- A word returning a strict source state to itself is move-equivalent to the empty word. -/
theorem reduces_nil_of_loop {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) (hloop : (s.run ks).v = s.v) : Reduces s.B ks [] := by
  obtain ⟨ks', hp, hrun, hmv⟩ := normalize_strict_reduces hs hnn hpos hb ks hks
  have hsum := hp.sum_add_length_le
  rw [hrun, hloop] at hsum
  have hlen : ks'.length = 0 := by
    have : (ks'.length : ℤ) ≤ 0 := by linarith
    omega
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  exact hmv

/-- **Bubble lemma with moves** (cf. `Tang.bubble`). -/
theorem bubble_moves {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (pre : List ι) (k : ι) (hp : NonDecPath act pre s) (hk : act k)
    (hdec : budget (s.run pre).B (s.run pre).v k < 2 * (s.run pre).v k) :
    ∃ pre', pre'.length + 1 = pre.length ∧ (∀ x ∈ pre', act x) ∧ s.run pre' = s.run (pre ++ [k]) ∧
      Moves s.B (pre ++ [k]) pre' := by
  obtain ⟨pre', hlen, hact, hrun, hred⟩ := bubble_reduces hs hnn hb pre k hp hk hdec
  exact ⟨pre', hlen, hact, hrun, hred.moves⟩

/-- **Lemma 4.1 (non-strict) with moves.** -/
theorem normalize_moves {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks ∧ Moves s.B ks ks' := by
  obtain ⟨ks', hp, hrun, hred⟩ := normalize_reduces hs hnn hb ks hks
  exact ⟨ks', hp, hrun, hred.moves⟩

/-- **Lemma 4.1 (strict) with moves.** -/
theorem normalize_strict_moves {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) : ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks ∧ Moves s.B ks ks' := by
  obtain ⟨ks', hp, hrun, hred⟩ := normalize_strict_reduces hs hnn hpos hb ks hks
  exact ⟨ks', hp, hrun, hred.moves⟩

/-- A word returning a strict source state to itself is move-equivalent to the empty word. -/
theorem moves_nil_of_loop {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) (hloop : (s.run ks).v = s.v) : Moves s.B ks [] :=
  (reduces_nil_of_loop hs hnn hpos hb ks hks hloop).moves

end Normalize

/-- A word that fixes the vector of a strict source reduces to the empty word by forward moves. -/
theorem reduces_nil_of_tr {n : ℕ} {P : Mat n} {v : Vec n} (hP : IsStrictSource P v) {w : List (Fin n)}
    (hv : tr P w v = v) : Reduces P w [] :=
  reduces_nil_of_loop (act := allAct) (s := ⟨P, v⟩) hP.good hP.nonneg (fun i _ => hP.pos i)
    (fun k _ => hP.sInc k) w (allAct_mem w) (by rw [run_eq]; exact hv)

/-- For a strict source `(P, v)`, a word whose kernel transport fixes `v` is move-equivalent to `[]`. -/
theorem moves_nil_of_tr {n : ℕ} {P : Mat n} {v : Vec n} (hP : IsStrictSource P v) {w : List (Fin n)}
    (hv : tr P w v = v) : Moves P w [] :=
  (reduces_nil_of_tr hP hv).moves

end Restoring
