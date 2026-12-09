import QuiverMutation.SignCoherence.Main

/-!
# Burcroff–Neville Conjecture 7.2 (eventual sign coherence) is false

[BN] A. Burcroff, S. Neville, *Asymptotic sign coherence*, arXiv:2605.12865, §7, Conjecture 7.2 ("Eventual sign
coherence, equivalent to [GN, Conjecture 2.3]"):

> Let `Q` be a connected quiver with at least one frozen vertex and `M` a reduced (weakly) balanced and monotone
> mutation sequence. There exists `T` such that `Q^{(j)}_M` is sign-coherent for all `j > T`.

Definitions as in [BN, §2]: quivers are skew-symmetric integer matrices with a set of frozen vertices (arrows between
frozen vertices are ignored); `M = m₁ m₂ ⋯` is a sequence of mutable vertices, `Q^{(j)} = μ_{m_j} ⋯ μ_{m_1} Q`;
`M` is *reduced* if `m_i ≠ m_{i+1}`, *weakly balanced* if every mutable vertex occurs infinitely often, *monotone* if
every mutation increases the minimum number of mutations needed to return `Q^{(i)}` to `Q` (labelled quivers);
a mutable vertex adjacent to a frozen vertex is *red* (*green*) if all arrows between it and the frozen vertices point
towards (away from) it, and a quiver is *sign-coherent* if all mutable vertices are red or green.

* `BNConj72`: the conjecture, with BN's definitions (`IsSignCoherentBN`); `BNConj72Weak`: the weaker statement with
  "sign-coherent" relaxed to "no mutable vertex has arrows both to and from frozen vertices" (`IsSignCoherentWeak`);
  `BNConj72 → BNConj72Weak`.
* `not_BNConj72Weak`, `not_BNConj72`: both are false. The counterexample is the 16 + 2 vertex quiver
  `SignCoherence.escB` (two frozen rows `a`, `−a`) with `M = (1, …, 16)^∞`: it is connected, `M` is reduced and
  balanced, `M` is monotone even on the mutable part (`SignCoherence.monotone`), and at every time `4m` some mutable
  vertex has an arrow from one frozen vertex and an arrow to the other.
-/

namespace QuiverMutation.BN72

open QuiverMutation SignCoherence

variable {N : ℕ}

/-- The underlying graph of `B` (an edge `x — y` iff `B x y ≠ 0`) is connected. -/
def QConnected (B : Mat N) : Prop := ∀ i j, Relation.ReflTransGen (fun x y => B x y ≠ 0) i j

/-- `Q^{(j)}_M`: `B` mutated at `m_1, …, m_j` (0-based: `M 0, …, M (j - 1)`). -/
def traj (B : Mat N) (M : ℕ → Fin N) (j : ℕ) : Mat N := mutateSeq ((List.range j).map M) B

/-- Reduced: no vertex is mutated twice in a row. -/
def SeqReduced (M : ℕ → Fin N) : Prop := ∀ t, M t ≠ M (t + 1)

/-- Weakly balanced: every mutable vertex is mutated infinitely often. -/
def WeaklyBalanced (mv : Fin N → Prop) (M : ℕ → Fin N) : Prop := ∀ i, mv i → ∀ T, ∃ t, T ≤ t ∧ M t = i

/-- Two quivers agree up to the (ignored) arrows between frozen vertices. -/
def SameQuiver (mv : Fin N → Prop) (B B' : Mat N) : Prop := ∀ i j, mv i ∨ mv j → B i j = B' i j

/-- Monotone: `Q^{(j)}` is at distance exactly `j` from `Q` in the labelled mutation graph (mutations at mutable
vertices; quivers compared up to arrows between frozen vertices), i.e. every word of mutable vertices taking `Q` to
`Q^{(j)}` has at least `j` letters. Since the distance changes by at most `1` per mutation and starts at `0`, this is
equivalent to BN's "every mutation increases the distance to `Q`". -/
def SeqMonotone (mv : Fin N → Prop) (B : Mat N) (M : ℕ → Fin N) : Prop :=
  ∀ j (w : List (Fin N)), (∀ k ∈ w, mv k) → SameQuiver mv (mutateSeq w B) (traj B M j) → j ≤ w.length

/-- BN Def. 2.4: a mutable vertex `i` adjacent to a frozen vertex is red (all arrows between `i` and the frozen
vertices point towards `i`, i.e. `b_{iu} ≤ 0`) or green (`b_{iu} ≥ 0`); a quiver is sign-coherent if all its mutable
vertices are. -/
def IsSignCoherentBN (mv : Fin N → Prop) (B : Mat N) : Prop :=
  ∀ i, mv i → (∃ u, ¬ mv u ∧ B i u ≠ 0) ∧ ((∀ u, ¬ mv u → B i u ≤ 0) ∨ (∀ u, ¬ mv u → 0 ≤ B i u))

/-- The weaker notion: no mutable vertex has arrows both to and from frozen vertices. -/
def IsSignCoherentWeak (mv : Fin N → Prop) (B : Mat N) : Prop :=
  ∀ i, mv i → (∀ u, ¬ mv u → B i u ≤ 0) ∨ (∀ u, ¬ mv u → 0 ≤ B i u)

lemma IsSignCoherentBN.weak {mv : Fin N → Prop} {B : Mat N} (h : IsSignCoherentBN mv B) :
    IsSignCoherentWeak mv B := fun i hi => (h i hi).2

/-- **Burcroff–Neville, Conjecture 7.2** (eventual sign coherence). -/
def BNConj72 : Prop :=
  ∀ (N : ℕ) (B : Mat N) (mv : Fin N → Prop), IsSkew B → (∃ u, ¬ mv u) → QConnected B →
    ∀ M : ℕ → Fin N, (∀ t, mv (M t)) → SeqReduced M → WeaklyBalanced mv M → SeqMonotone mv B M →
      ∃ T, ∀ j, T < j → IsSignCoherentBN mv (traj B M j)

/-- Conjecture 7.2 with the weaker notion of sign coherence (implied by `BNConj72`). -/
def BNConj72Weak : Prop :=
  ∀ (N : ℕ) (B : Mat N) (mv : Fin N → Prop), IsSkew B → (∃ u, ¬ mv u) → QConnected B →
    ∀ M : ℕ → Fin N, (∀ t, mv (M t)) → SeqReduced M → WeaklyBalanced mv M → SeqMonotone mv B M →
      ∃ T, ∀ j, T < j → IsSignCoherentWeak mv (traj B M j)

lemma BNConj72.weak (h : BNConj72) : BNConj72Weak := by
  intro N B mv hB hu hc M hM hr hw hm
  obtain ⟨T, hT⟩ := h N B mv hB hu hc M hM hr hw hm
  exact ⟨T, fun j hj => (hT j hj).weak⟩

/-! ### The counterexample -/

/-- Mutable vertices of `escB`: `0, …, 15`; frozen: `16`, `17`. -/
def escMut (x : Fin 18) : Prop := x.val < 16

/-- The sequence `(1, …, 16)^∞` inside `Fin 18`. -/
def escM (t : ℕ) : Fin 18 := emb (escSeq t)

lemma traj_esc (j : ℕ) : traj escB escM j = escB_t j := rfl

lemma esc_connected : QConnected escB := by
  have hsymm : ∀ x y : Fin 18, escB x y ≠ 0 → escB y x ≠ 0 := by
    intro x y h
    rw [escB_skew x y]; exact neg_ne_zero.2 h
  -- every vertex is joined to `0`
  have h0 : ∀ i : Fin 18, Relation.ReflTransGen (fun x y => escB x y ≠ 0) i 0 := by
    intro i
    fin_cases i
    · exact .refl
    all_goals first
      | exact .single (by decide)
      | exact .head (b := 16) (by decide) (.single (by decide))
      | exact .head (b := 4) (by decide) (.head (b := 16) (by decide) (.single (by decide)))
  intro i j
  refine (h0 i).trans ?_
  have := h0 j
  exact Relation.ReflTransGen.symmetric (fun x y => hsymm x y) this

/-- A word of mutable vertices of `Fin 18` comes from a word in `Fin 16`. -/
lemma exists_word16 (w : List (Fin 18)) (hw : ∀ k ∈ w, escMut k) : ∃ w' : List (Fin 16), w = w'.map emb := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons k w ih =>
    obtain ⟨w', hw'⟩ := ih fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')
    have hk : k.val < 16 := hw k List.mem_cons_self
    refine ⟨⟨k.val, hk⟩ :: w', ?_⟩
    rw [List.map_cons, ← hw']
    congr 1

lemma esc_monotone : SeqMonotone escMut escB escM := by
  intro j w hw hs
  obtain ⟨w', rfl⟩ := exists_word16 w hw
  have h : mutateSeq w' (mutPart escB) = mutPart (escB_t j) := by
    rw [← mutPart_mutateSeq]
    funext i i'
    exact hs (emb i) (emb i') (Or.inl (by simp [escMut, emb]))
  rw [List.length_map]
  exact SignCoherence.monotone j w' h

/-- **Burcroff–Neville Conjecture 7.2 is false**, even with the weaker notion of sign coherence. -/
theorem not_BNConj72Weak : ¬ BNConj72Weak := by
  intro h
  have hred : SeqReduced escM := fun t he => escSeq_reduced t (Fin.castLE_injective (by norm_num) he)
  have hbal : WeaklyBalanced escMut escM := by
    intro i hi T
    refine ⟨16 * T + i.val, by omega, ?_⟩
    have := escSeq_balanced ⟨i.val, hi⟩ T
    simp only [escM, this]
    rfl
  obtain ⟨T, hT⟩ := h 18 escB escMut escB_skew ⟨16, by simp [escMut]⟩ esc_connected escM
    (fun t => by simp [escM, escMut, emb]) hred hbal esc_monotone
  obtain ⟨i, hi1, hi2⟩ := not_signCoherent (T + 1)
  have hsk := mutateSeq_isSkew (escWord (4 * (T + 1))) escB_skew
  rcases hT (4 * (T + 1)) (by omega) (emb i) (by simp [escMut, emb]) with hc | hc
  · have := hc 17 (by simp [escMut])
    rw [traj_esc, show escB_t (4 * (T + 1)) (emb i) 17 = -escB_t (4 * (T + 1)) 17 (emb i) from hsk _ _] at this
    omega
  · have := hc 16 (by simp [escMut])
    rw [traj_esc, show escB_t (4 * (T + 1)) (emb i) 16 = -escB_t (4 * (T + 1)) 16 (emb i) from hsk _ _] at this
    omega

/-- **Burcroff–Neville Conjecture 7.2 is false.** -/
theorem not_BNConj72 : ¬ BNConj72 := fun h => not_BNConj72Weak h.weak

end QuiverMutation.BN72
