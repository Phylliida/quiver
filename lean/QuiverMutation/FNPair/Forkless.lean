import QuiverMutation.FNPair.Fork
import QuiverMutation.ReflClass

/-!
# Forkless parts of mutation classes

Consequences of Warkentin's Lemma 2.5 (`warkentin_lemma_2_5`), for arbitrary `n`:

* `mutateSeq_mem_or_fork` (**forkless closure**): let `S` be a set of skew quivers such that for
  every `s ∈ S` and every vertex `k`, either `μ_k(s) ∈ S` or `μ_k(s)` is a fork with point of
  return `k`. Then every quiver reached from an element of `S` by mutations lies in `S` or is a fork.
  (Reduce the mutation word; along a reduced word a fork is only ever mutated at vertices other than
  its point of return, so it stays a fork.)
* `not_mutationAcyclic_of_forkless`: if moreover no element of `S` is acyclic, then no element of
  `S` is mutation-acyclic (forks are never acyclic).
* `relabel_mem_of_mutEquiv_forkless`: a non-fork mutation equivalent to `s ∈ S` is a relabelling of
  an element of `S`.
* `IsForkAt.mutClass_infinite`: the mutation class of a fork is infinite (the number of arrows
  strictly increases along fork mutations).
* `ForkCheck`: a decidable sufficient condition for `IsForkAt` (heights = in-degrees), for use with
  `decide` on concrete quivers.
-/

namespace QuiverMutation

namespace FNPair

variable {n : ℕ}

/-! ### Relabelling -/

lemma IsForkAt.relabel {B : Mat n} {r : Fin n} (h : IsForkAt B r) (π : Equiv.Perm (Fin n)) :
    IsForkAt (QuiverMutation.relabel π B) (π.symm r) := by
  obtain ⟨ha, hna, hF1, ⟨hi, hhi⟩, ⟨ho, hho⟩⟩ := h
  refine ⟨fun i j hij => ?_, ?_, fun i j hi' hj' => ?_, ⟨hi ∘ π, fun i j h1 h2 h3 => ?_⟩,
    ⟨ho ∘ π, fun i j h1 h2 h3 => ?_⟩⟩
  · simp only [relabel_apply]; exact ha _ _ (π.injective.ne hij)
  · rwa [isAcyclic_relabel_iff]
  · simp only [relabel_apply, Equiv.apply_symm_apply] at hi' hj' ⊢
    exact hF1 _ _ hi' hj'
  · simp only [relabel_apply, Equiv.apply_symm_apply] at h1 h2 h3
    exact hhi _ _ h1 h2 h3
  · simp only [relabel_apply, Equiv.apply_symm_apply] at h1 h2 h3
    exact hho _ _ h1 h2 h3

lemma IsFork.of_relabel {B : Mat n} (π : Equiv.Perm (Fin n))
    (h : IsFork (QuiverMutation.relabel π B)) : IsFork B := by
  obtain ⟨r, hr⟩ := h
  have := hr.relabel π.symm
  rw [relabel_symm] at this
  exact ⟨_, this⟩

/-! ### Reduced mutation words -/

/-- Push a mutation onto a stack (most recent first), cancelling `μ_k μ_k = id`. -/
def push (l : List (Fin n)) (k : Fin n) : List (Fin n) :=
  match l with
  | k' :: l' => if k' = k then l' else k :: k' :: l'
  | [] => [k]

/-- No two consecutive letters are equal. -/
def Reduced : List (Fin n) → Prop
  | k :: k' :: l => k ≠ k' ∧ Reduced (k' :: l)
  | _ => True

lemma Reduced.tail {k : Fin n} {l : List (Fin n)} (h : Reduced (k :: l)) : Reduced l := by
  match l, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

lemma reduced_push {l : List (Fin n)} (h : Reduced l) (k : Fin n) : Reduced (push l k) := by
  match l, h with
  | [], _ => trivial
  | k' :: l', h =>
    simp only [push]
    split_ifs with hk
    · exact h.tail
    · exact ⟨Ne.symm hk, h⟩

/-- The quiver reached from `B` along the stack `l` (most recent mutation first). -/
def along (B : Mat n) (l : List (Fin n)) : Mat n := mutateSeq l.reverse B

lemma along_nil (B : Mat n) : along B [] = B := rfl

lemma along_cons (B : Mat n) (k : Fin n) (l : List (Fin n)) :
    along B (k :: l) = mutate k (along B l) := by
  simp [along, mutateSeq_append]

lemma along_push (B : Mat n) (l : List (Fin n)) (k : Fin n) :
    along B (push l k) = mutate k (along B l) := by
  match l with
  | [] => simp [push, along]
  | k' :: l' =>
    simp only [push]
    split_ifs with hk
    · subst hk; rw [along_cons, mutate_mutate]
    · rw [along_cons]

lemma mutateSeq_along (B : Mat n) (ks l : List (Fin n)) :
    mutateSeq ks (along B l) = along B (ks.foldl push l) := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => rw [mutateSeq_cons, ← along_push, ih, List.foldl_cons]

lemma reduced_foldl_push (ks : List (Fin n)) {l : List (Fin n)} (h : Reduced l) :
    Reduced (ks.foldl push l) := by
  induction ks generalizing l with
  | nil => exact h
  | cons k ks ih => exact ih (reduced_push h k)

/-! ### Forkless closure -/

section Closure

variable {S : Set (Mat n)} (hS : ∀ s ∈ S, IsSkew s)
  (hstep : ∀ s ∈ S, ∀ k, mutate k s ∈ S ∨ IsForkAt (mutate k s) k)
include hS hstep

lemma along_mem_or_fork {B : Mat n} (hB : B ∈ S) :
    ∀ l : List (Fin n), Reduced l →
      along B l ∈ S ∨ ∃ k l', l = k :: l' ∧ IsForkAt (along B l) k
  | [], _ => Or.inl hB
  | k :: l, hl => by
    rw [along_cons]
    rcases along_mem_or_fork hB l hl.tail with h | ⟨k', l', rfl, hF⟩
    · rcases hstep _ h k with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨k, l, rfl, h'⟩
    · have hkk : k ≠ k' := hl.1
      have hsk : IsSkew (along B (k' :: l')) := mutateSeq_isSkew _ (hS B hB)
      exact Or.inr ⟨k, k' :: l', rfl, (warkentin_lemma_2_5 hsk hF hkk).1⟩

/-- **Forkless closure.** If every one-step mutation of an element of `S` stays in `S` or is a
fork with point of return the mutated vertex, then every quiver mutation-reachable from `S` lies in
`S` or is a fork. -/
theorem mutateSeq_mem_or_fork {B : Mat n} (hB : B ∈ S) (ks : List (Fin n)) :
    mutateSeq ks B ∈ S ∨ IsFork (mutateSeq ks B) := by
  have e : mutateSeq ks B = along B (ks.foldl push []) := mutateSeq_along B ks []
  rw [e]
  rcases along_mem_or_fork hS hstep hB _ (reduced_foldl_push ks (l := []) trivial) with h | ⟨k, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, h⟩

/-- If no element of a forkless-closed set `S` is acyclic, no element of `S` is
mutation-acyclic. -/
theorem not_mutationAcyclic_of_forkless (hacyc : ∀ s ∈ S, ¬ IsAcyclic s) {B : Mat n}
    (hB : B ∈ S) : ¬ MutationAcyclic B := by
  rintro ⟨ks, hks⟩
  rcases mutateSeq_mem_or_fork hS hstep hB ks with h | h
  · exact hacyc _ h hks
  · exact h.not_isAcyclic hks

/-- A non-fork that is mutation equivalent to an element of a forkless-closed set `S` is a
relabelling of an element of `S`. -/
theorem relabel_mem_of_mutEquiv_forkless {B C : Mat n} (hB : B ∈ S) (hC : ¬ IsFork C)
    (h : MutEquiv B C) : ∃ π : Equiv.Perm (Fin n), QuiverMutation.relabel π C ∈ S := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨π, ?_⟩
  rcases mutateSeq_mem_or_fork hS hstep hB ks with h | h
  · rwa [hks] at h
  · rw [hks] at h
    exact absurd (h.of_relabel π) hC

end Closure

/-! ### Forks are mutation-infinite -/

/-- The labelled mutation class of `B`. -/
def MutClass (B : Mat n) : Set (Mat n) := {C | ∃ ks : List (Fin n), mutateSeq ks B = C}

lemma IsForkAt.exists_ne {B : Mat n} {r : Fin n} (hF : IsForkAt B r) (hs : IsSkew B)
    (r' : Fin n) : ∃ k, k ≠ r' := by
  obtain ⟨i, hi⟩ := ((isForkAt_iff hs r).1 hF).has_in
  have hir : i ≠ r := ne_of_pos hs hi
  by_cases h : i = r'
  · exact ⟨r, fun e => hir (h.trans e.symm)⟩
  · exact ⟨i, h⟩

/-- **Forks are mutation-infinite** [Warkentin, Lemma 2.5]: the labelled mutation class of a skew
fork is infinite. -/
theorem IsForkAt.mutClass_infinite {B : Mat n} {r : Fin n} (hs : IsSkew B) (hF : IsForkAt B r) :
    (MutClass B).Infinite := by
  classical
  have hne : ∀ r' : Fin n, ∃ k, k ≠ r' := hF.exists_ne hs
  let other : Fin n → Fin n := fun r' => Classical.choose (hne r')
  have hother : ∀ r', other r' ≠ r' := fun r' => Classical.choose_spec (hne r')
  let seq : ℕ → Mat n × Fin n := fun m =>
    Nat.rec (B, r) (fun _ p => (mutate (other p.2) p.1, other p.2)) m
  have hseq : ∀ m, seq (m + 1) = (mutate (other (seq m).2) (seq m).1, other (seq m).2) :=
    fun m => rfl
  have inv : ∀ m, IsSkew (seq m).1 ∧ IsForkAt (seq m).1 (seq m).2 ∧ (seq m).1 ∈ MutClass B := by
    intro m
    induction m with
    | zero => exact ⟨hs, hF, ⟨[], rfl⟩⟩
    | succ m ih =>
      obtain ⟨h1, h2, ks, hks⟩ := ih
      rw [hseq]
      refine ⟨mutate_isSkew h1, (warkentin_lemma_2_5 h1 h2 (hother _)).1, ks ++ [other (seq m).2],
        ?_⟩
      rw [mutateSeq_append, hks]
      rfl
  have hmono : StrictMono fun m => arrowCount (seq m).1 := by
    apply strictMono_nat_of_lt_succ
    intro m
    obtain ⟨h1, h2, _⟩ := inv m
    rw [hseq]
    exact (warkentin_lemma_2_5 h1 h2 (hother _)).2
  refine Set.infinite_of_injective_forall_mem (f := fun m => (seq m).1) ?_ (fun m => (inv m).2.2)
  intro a b hab
  exact hmono.injective (congrArg arrowCount hab)

/-- The mutation class of a skew fork is infinite even up to relabelling of vertices. -/
theorem IsForkAt.mutEquivClass_infinite {B : Mat n} {r : Fin n} (hs : IsSkew B)
    (hF : IsForkAt B r) : {C | MutEquiv B C}.Infinite :=
  (hF.mutClass_infinite hs).mono fun C hC => by
    obtain ⟨ks, hks⟩ := hC
    exact ⟨ks, 1, by rw [hks]; rfl⟩

/-! ### Decidable checks for concrete quivers -/

/-- In-degree of `j` inside the full subquiver on `{x | p x}`. -/
def indegOn (B : Mat n) (p : Fin n → Prop) [DecidablePred p] (j : Fin n) : ℤ :=
  ((Finset.univ.filter fun i => p i ∧ 0 < B i j).card : ℤ)

/-- A decidable sufficient condition for `IsForkAt B r` (heights of (F2) = in-degrees). -/
def ForkCheck (B : Mat n) (r : Fin n) : Prop :=
  IsSkew B ∧ Abundant B ∧ (∃ i, 0 < B i r) ∧ (∃ j, 0 < B r j) ∧
    (∀ i j, 0 < B i r → 0 < B r j → B i r < B j i ∧ B r j < B j i) ∧
    (∀ i j, 0 < B i r → 0 < B j r → 0 < B i j →
      indegOn B (fun x => 0 < B x r) i < indegOn B (fun x => 0 < B x r) j) ∧
    (∀ i j, 0 < B r i → 0 < B r j → 0 < B i j →
      indegOn B (fun x => 0 < B r x) i < indegOn B (fun x => 0 < B r x) j)

instance (B : Mat n) (r : Fin n) : Decidable (ForkCheck B r) := by
  unfold ForkCheck Abundant; infer_instance

lemma ForkCheck.isForkAt {B : Mat n} {r : Fin n} (h : ForkCheck B r) : IsForkAt B r := by
  obtain ⟨hs, ha, hin, hout, hF1, h2, h3⟩ := h
  exact (isForkAt_iff hs r).2 ⟨ha, hin, hout, hF1, ⟨_, h2⟩, ⟨_, h3⟩⟩

/-- The part of the fork condition that does not involve (F2). -/
def ForkCore (B : Mat n) (r : Fin n) : Prop :=
  (∃ i, 0 < B i r) ∧ (∃ j, 0 < B r j) ∧
    (∀ i j, 0 < B i r → 0 < B r j → B i r < B j i ∧ B r j < B j i)

instance (B : Mat n) (r : Fin n) : Decidable (ForkCore B r) := by
  unfold ForkCore; infer_instance

lemma not_isFork_of_not_forkCore {B : Mat n} (hs : IsSkew B) (h : ∀ r, ¬ ForkCore B r) :
    ¬ IsFork B := by
  rintro ⟨r, hr⟩
  obtain ⟨_, h1, h2, h3, _, _⟩ := (isForkAt_iff hs r).1 hr
  exact h r ⟨h1, h2, h3⟩

/-- An oriented `3`-cycle (decidable witness of non-acyclicity). -/
def HasCycle3 (B : Mat n) : Prop := ∃ a b c, 0 < B a b ∧ 0 < B b c ∧ 0 < B c a

instance (B : Mat n) : Decidable (HasCycle3 B) := by unfold HasCycle3; infer_instance

lemma HasCycle3.not_isAcyclic {B : Mat n} (hs : IsSkew B) (h : HasCycle3 B) : ¬ IsAcyclic B := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := h
  exact not_isAcyclic_of_cycle3 hs h1 h2 h3

/-- Forkless closure for a finite list, with decidable hypotheses: every element is skew, has an
oriented `3`-cycle, and each of its one-step mutations is in the list or passes `ForkCheck` at the
mutated vertex. -/
def ForklessClosed (L : List (Mat n)) : Prop :=
  ∀ s ∈ L, IsSkew s ∧ HasCycle3 s ∧ ∀ k, mutate k s ∈ L ∨ ForkCheck (mutate k s) k

instance (L : List (Mat n)) : Decidable (ForklessClosed L) := by
  unfold ForklessClosed; infer_instance

lemma ForklessClosed.skew {L : List (Mat n)} (h : ForklessClosed L) :
    ∀ s ∈ {s | s ∈ L}, IsSkew s := fun s hs => (h s hs).1

lemma ForklessClosed.step {L : List (Mat n)} (h : ForklessClosed L) :
    ∀ s ∈ {s | s ∈ L}, ∀ k, mutate k s ∈ {s | s ∈ L} ∨ IsForkAt (mutate k s) k := by
  intro s hs k
  rcases (h s hs).2.2 k with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'.isForkAt

/-- Elements of a forkless-closed list are not mutation-acyclic. -/
theorem ForklessClosed.not_mutationAcyclic {L : List (Mat n)} (h : ForklessClosed L) {B : Mat n}
    (hB : B ∈ L) : ¬ MutationAcyclic B :=
  not_mutationAcyclic_of_forkless h.skew h.step
    (fun s hs => (h s hs).2.1.not_isAcyclic (h s hs).1) hB

end FNPair

end QuiverMutation
