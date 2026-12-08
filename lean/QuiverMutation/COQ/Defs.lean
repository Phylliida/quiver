import QuiverMutation.Wiggle

/-!
# Cyclically ordered quivers: definitions

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026;
theorem numbers refer to this version).

**Model.** A quiver is a skew-symmetric `B : Mat n` on the labelled vertex set `Fin n`. A linear
ordering of the vertices is `o : Equiv.Perm (Fin n)`: position `a` holds vertex `o a`, and `opos o v`
is the position of `v` (`Wiggle.lean`). A cyclic ordering [FN, Def 2.1] is a linear ordering up to
rotation (`rot`, moving the first vertex to the end), so a COQ `(Q, σ)` [FN, Def 2.2] is represented
by `(B, o)` for any linear ordering `o` compatible with `σ`.

* `CycOrd o a b c`: `a, b, c` appear clockwise in the cyclic ordering of `o`.
* `IsProperAt B o j` [FN, Def 5.1, 5.2]: every oriented path `i → j → k` makes a right turn at `j`.
* `IsLinProperAt B o j` [FN, Rem 5.8]: in the linear ordering, `In(j)` precedes `j` and `Out(j)`
  follows `j`.
* `WMove`, `WEquiv` [FN, Def 2.3, 2.5]: rotations and exchanges of adjacent vertices not joined by an
  arrow; `WEquiv B o o'` says that the COQs `(B, o)` and `(B, o')` are wiggle equivalent.
* `ProperInClass` [FN, Def 5.4], `IsProperCOQ` [FN, Def 11.1].
* `moveLast o k`: `k` moved to the end of the linear ordering.
* `PMStep`, `PMClass` [FN, Def 6.1, 6.7]: a proper mutation at `k`, with the canonical new ordering
  (`k` moved clockwise past all of `Out(k)` and none of `In(k)`), or a wiggle/rotation; the proper
  mutation class is the reflexive-transitive closure.
* `TotallyProper` [FN, Def 14.1], `IsTotallyProperQuiver` [FN, Def 14.20].
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### Linear orders from injective keys -/

/-- The rank of `v` for a key function: the number of vertices with a smaller key. -/
def keyRank (f : Fin n → ℕ) (v : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun u => f u < f v).card, by
    have hsub : (Finset.univ.filter fun u => f u < f v) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩
      have hv : v ∈ (Finset.univ.filter fun u => f u < f v) := by rw [h]; exact Finset.mem_univ v
      simp at hv
    simpa using Finset.card_lt_card hsub⟩

lemma keyRank_lt_of_lt (f : Fin n → ℕ) {v w : Fin n} (h : f v < f w) :
    keyRank f v < keyRank f w := by
  show (Finset.univ.filter fun u => f u < f v).card < (Finset.univ.filter fun u => f u < f w).card
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
  · have : v ∈ (Finset.univ.filter fun u => f u < f w) := by simp [h]
    rw [← he] at this; simp at this

lemma keyRank_injective {f : Fin n → ℕ} (hf : Function.Injective f) :
    Function.Injective (keyRank f) := by
  intro v w h
  by_contra hvw
  have hne : f v ≠ f w := fun e => hvw (hf e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (keyRank_lt_of_lt f hlt).ne
  · exact absurd h (keyRank_lt_of_lt f hlt).ne'

/-- The linear order whose positions are the ranks of an injective key function. -/
noncomputable def ofKey (f : Fin n → ℕ) (hf : Function.Injective f) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (keyRank f) ((Finite.injective_iff_bijective).1 (keyRank_injective hf))).symm

lemma opos_ofKey (f : Fin n → ℕ) (hf : Function.Injective f) (v : Fin n) :
    opos (ofKey f hf) v = (keyRank f v).val := by
  simp [opos, ofKey]

lemma opos_ofKey_lt_iff (f : Fin n → ℕ) (hf : Function.Injective f) (v w : Fin n) :
    opos (ofKey f hf) v < opos (ofKey f hf) w ↔ f v < f w := by
  rw [opos_ofKey, opos_ofKey]
  constructor
  · intro h
    by_contra h'
    rcases lt_or_eq_of_le (not_lt.1 h') with h'' | h''
    · exact absurd h (not_lt.2 (keyRank_lt_of_lt f h'').le)
    · rw [hf h''] at h; exact lt_irrefl _ h
  · exact fun h => keyRank_lt_of_lt f h

/-- Two linear orders with the same comparisons are equal. -/
lemma eq_of_opos_iff {o o' : Equiv.Perm (Fin n)}
    (h : ∀ v w, opos o v < opos o w ↔ opos o' v < opos o' w) : o = o' := by
  apply eq_of_invCount_zero
  unfold invCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨v, w⟩ - ⟨h1, h2⟩
  dsimp only at h1 h2
  have := (h v w).1 h1
  omega

lemma opos_injective' (o : Equiv.Perm (Fin n)) {v w : Fin n} (h : v ≠ w) : opos o v ≠ opos o w :=
  fun e => h (opos_injective o e)

/-! ### Cyclic orderings, right turns, proper vertices -/

/-- `a, b, c` appear in this clockwise order in the cyclic ordering of `o`. -/
def CycOrd (o : Equiv.Perm (Fin n)) (a b c : Fin n) : Prop :=
  (opos o a < opos o b ∧ opos o b < opos o c) ∨ (opos o b < opos o c ∧ opos o c < opos o a) ∨
    (opos o c < opos o a ∧ opos o a < opos o b)

/-- **[FN, Def 5.1, 5.2]** Vertex `j` is proper in the COQ `(B, o)`: every oriented path
`i → j → k` makes a right turn at `j`, i.e. the cyclic ordering is `(…, i, …, j, …, k, …)`. -/
def IsProperAt (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ i k, 0 < B i j → 0 < B j k → CycOrd o i j k

/-- [FN, Rem 5.8] In the linear ordering `o`, every `i ∈ In(j)` precedes `j` and every `k ∈ Out(j)`
follows `j`. -/
def IsLinProperAt (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  (∀ i, 0 < B i j → opos o i < opos o j) ∧ (∀ k, 0 < B j k → opos o j < opos o k)

/-- Rotation: the first vertex of the linear order moves to the end. -/
def rot (o : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := (finRotate n).trans o

/-- One move: a rotation (same cyclic ordering) or a wiggle [FN, Def 2.3], the exchange of two
adjacent vertices not joined by an arrow. -/
def WMove (B : Mat n) (o o2 : Equiv.Perm (Fin n)) : Prop := o2 = rot o ∨ SwapStep B o o2

/-- **[FN, Def 2.5]** Wiggle equivalence of the COQs `(B, o)` and `(B, o')`. -/
def WEquiv (B : Mat n) (o o' : Equiv.Perm (Fin n)) : Prop := Relation.ReflTransGen (WMove B) o o'

/-- **[FN, Def 5.4]** `j` is proper in the wiggle equivalence class of `(B, o)`. -/
def ProperInClass (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∃ o', WEquiv B o o' ∧ IsProperAt B o' j

/-- **[FN, Def 11.1]** The COQ `(B, o)` is proper: every vertex is proper in its wiggle class. -/
def IsProperCOQ (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop := ∀ j, ProperInClass B o j

/-- The key function of `moveLast`. -/
def moveLastKey (o : Equiv.Perm (Fin n)) (k : Fin n) (v : Fin n) : ℕ :=
  if v = k then n else opos o v

lemma moveLastKey_injective (o : Equiv.Perm (Fin n)) (k : Fin n) :
    Function.Injective (moveLastKey o k) := by
  intro v w h
  unfold moveLastKey at h
  have hv := opos_lt o v; have hw := opos_lt o w
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · omega
  · omega
  · exact opos_injective o h

/-- `k` moved to the end of the linear order `o`, the other vertices keeping their order. -/
noncomputable def moveLast (o : Equiv.Perm (Fin n)) (k : Fin n) : Equiv.Perm (Fin n) :=
  ofKey (moveLastKey o k) (moveLastKey_injective o k)

lemma moveLast_lt_iff (o : Equiv.Perm (Fin n)) (k v w : Fin n) :
    opos (moveLast o k) v < opos (moveLast o k) w ↔ moveLastKey o k v < moveLastKey o k w :=
  opos_ofKey_lt_iff _ _ v w

lemma moveLast_lt_iff_of_ne (o : Equiv.Perm (Fin n)) {k v w : Fin n} (hv : v ≠ k) (hw : w ≠ k) :
    opos (moveLast o k) v < opos (moveLast o k) w ↔ opos o v < opos o w := by
  rw [moveLast_lt_iff]; simp [moveLastKey, hv, hw]

lemma moveLast_lt_k (o : Equiv.Perm (Fin n)) {k v : Fin n} (hv : v ≠ k) :
    opos (moveLast o k) v < opos (moveLast o k) k := by
  rw [moveLast_lt_iff]; simp [moveLastKey, hv, opos_lt]

/-- **[FN, Def 6.1, 6.7]** One step of the proper mutation class, on linear representatives:
* a proper mutation at `k`, where the representative `o` has `In(k)` before `k` before `Out(k)`; the
  new ordering keeps the other vertices and moves `k` clockwise past all of `Out(k)` and none of
  `In(k)` (to the end of the linear order; FN's other placements are wiggle equivalent);
* a rotation or wiggle. -/
inductive PMStep : Mat n × Equiv.Perm (Fin n) → Mat n × Equiv.Perm (Fin n) → Prop
  | mutation (B : Mat n) (o : Equiv.Perm (Fin n)) (k : Fin n) (hk : IsLinProperAt B o k) :
      PMStep (B, o) (mutate k B, moveLast o k)
  | wig (B : Mat n) (o o' : Equiv.Perm (Fin n)) (h : WMove B o o') : PMStep (B, o) (B, o')

/-- **[FN, Def 6.7]** `q` lies in the proper mutation equivalence class of `p`: it is obtained from
`p` by repeated proper mutations and wiggles. -/
def PMClass (p q : Mat n × Equiv.Perm (Fin n)) : Prop := Relation.ReflTransGen PMStep p q

/-- **[FN, Def 14.1]** The COQ `(B, o)` is totally proper: every COQ in its proper mutation class
is proper. -/
def TotallyProper (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀ q, PMClass (B, o) q → IsProperCOQ q.1 q.2

/-- **[FN, Def 14.20]** The quiver `B` is totally proper: it has a totally proper cyclic ordering. -/
def IsTotallyProperQuiver (B : Mat n) : Prop := ∃ o, TotallyProper B o

end QuiverMutation.COQ
