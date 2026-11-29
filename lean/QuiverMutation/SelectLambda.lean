import QuiverMutation.WindingOrder

/-!
# A computable element of `Λ(B)` (Proposition `windingorder`, all steps)

`WindingOrder.lean` proves step (3) of Proposition `windingorder` (sorting by `Y mod N`) assuming a cochain `κ`
with the right periods on all chordless cycles. Here the whole procedure is made computable and proved, for a
connected skew `B` with `Λ(B) ≠ ∅`:

* **Step (2), periods.** `cwTgt B T v₀` is the winding target of the closed walk `v₀ :: T` (`T` ends at `v₀`):
  split at a repeated vertex or at a chord (`findDup`, `findChord`) and recurse; on a chordless cycle take the
  `Λ(B)` target. For every `o ∈ Λ(B)` it equals the sum of the wrap cochain `η_o` along the walk
  (`wsum_eta_cwTgt`; same splitting as `closed_walk_zero`). Instead of the rational solve of the writeup
  (audit fix 5) we use walks from a root: breadth-first search (`bfs`, `bfs_walk`) gives a walk `r ⇝ v` of
  length `≤ n` for every `v`, and `κ(u,v) = cwTgt(r ⇝ u → v ⇝ r)` (`kap`). Then `κ = η_o + δ(Pot)` on joined
  pairs (`kap_eq`), so `κ` has the periods of `Λ(B)` (`kap_period`).
* **Step (3), solving the difference constraints.** A Bellman–Ford iteration with early stop (`bfIter`) finds a
  solution of `Y_j ≤ Y_i + w(i,j)` (joined `i, j`) whenever one exists with `Y ≤ 0` and `Σ (-Y) ≤` fuel
  (`bfIter_feasible`: the potential `Σ (d - Y)` drops in every non-final round). The fuel `2n·n·Σ|w|` suffices
  because the walks of the search have length `≤ n` (`walk_spread`).
* **Sorting.** `sortBy key` is a computable linear order by `(key, index)` (`opos_sortBy_lt`), and
  `windingorder_sound_of` is `windingorder_sound` for any order sorted by `Y mod N`.

Headline: `lambdaOrder_inLambda : IsSkew B → IsConnected B → (∃ o, InLambda B o) → InLambda B (lambdaOrder B r)`.
-/

namespace QuiverMutation

namespace Sel

open Matrix

variable {n : ℕ}

/-! ### Memoization

Vectors and matrices are functions, so iterated constructions (search rounds, Bellman–Ford rounds, matrix
products) would recompute earlier stages on every evaluation. `memo` stores the values in an array; it is the
identity (`memo_eq`), so it only affects evaluation. -/

/-- The values of `f` computed once into an array. -/
def memo {α : Type*} (f : Fin n → α) : Fin n → α :=
  let a := Array.ofFn f
  fun j => a[j.val]'(by simp [a])

@[simp] lemma memo_eq {α : Type*} (f : Fin n → α) : memo f = f := funext fun j => by simp [memo]

/-- `memo` for matrices. -/
def memo2 {α : Type*} (M : Fin n → Fin n → α) : Fin n → Fin n → α := memo fun i => memo (M i)

@[simp] lemma memo2_eq {α : Type*} (M : Fin n → Fin n → α) : memo2 M = M := by simp [memo2]

/-! ### Searching decompositions of lists -/

/-- All decompositions `L = A ++ x :: R`. -/
def splits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: L => ([], x, L) :: (splits L).map fun p => (x :: p.1, p.2.1, p.2.2)

lemma mem_splits {α : Type*} : ∀ (L A : List α) (x : α) (R : List α),
    (A, x, R) ∈ splits L ↔ L = A ++ x :: R
  | [], A, x, R => by simp [splits]
  | y :: L, A, x, R => by
    simp only [splits, List.mem_cons, Prod.mk.injEq, List.mem_map]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨A', x', R'⟩, hmem, he1, he2, he3⟩)
      · simp
      · simp only at he1 he2 he3
        subst he1 he2 he3
        rw [(mem_splits L A' x' R').1 hmem]; simp
    · intro h
      cases A with
      | nil =>
        left; simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
      | cons a A' =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨⟨A', x, R⟩, (mem_splits L A' x R).2 h.2, by rw [h.1], rfl, rfl⟩

/-- A repeated vertex: `L = A ++ x :: (M ++ x :: Z)`. -/
def findDup (L : List (Fin n)) : Option (List (Fin n) × List (Fin n) × List (Fin n) × Fin n) :=
  ((splits L).flatMap fun p => (splits p.2.2).filterMap fun q =>
    if q.2.1 = p.2.1 then some (p.1, q.1, q.2.2, p.2.1) else none).head?

lemma findDup_some {L : List (Fin n)} {A M Z : List (Fin n)} {x : Fin n}
    (h : findDup L = some (A, M, Z, x)) : L = A ++ x :: (M ++ x :: Z) := by
  have hm := List.mem_of_mem_head? h
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hm
  obtain ⟨⟨A', x', R'⟩, hp, ⟨M', y', Z'⟩, hq, hyx, he⟩ := hm
  simp only [Prod.mk.injEq] at he hyx
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  subst hyx
  rw [(mem_splits _ _ _ _).1 hp, (mem_splits R' _ _ _).1 hq]

lemma findDup_none {L : List (Fin n)} (h : findDup L = none) : L.Nodup := by
  by_contra hnd
  obtain ⟨A, M, Z, x, hL⟩ := dup_decomp hnd
  have : ((splits L).flatMap fun p => (splits p.2.2).filterMap fun q =>
      if q.2.1 = p.2.1 then some (p.1, q.1, q.2.2, p.2.1) else none) ≠ [] := by
    apply List.ne_nil_of_mem (a := (A, M, Z, x))
    simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨(A, x, M ++ x :: Z), (mem_splits _ _ _ _).2 hL, (M, x, Z), (mem_splits _ _ _ _).2 rfl,
      rfl, rfl⟩
  exact this (List.head?_eq_none_iff.1 h)

/-- A chord: `L = A ++ a :: (M ++ b :: Z)` with `M ≠ []`, `A ≠ [] ∨ Z ≠ []` and `a, b` joined. -/
def findChord (B : Mat n) (L : List (Fin n)) :
    Option (List (Fin n) × List (Fin n) × List (Fin n) × Fin n × Fin n) :=
  ((splits L).flatMap fun p => (splits p.2.2).filterMap fun q =>
    if q.1 ≠ [] ∧ (p.1 ≠ [] ∨ q.2.2 ≠ []) ∧ B p.2.1 q.2.1 ≠ 0 then
      some (p.1, q.1, q.2.2, p.2.1, q.2.1) else none).head?

lemma findChord_some {B : Mat n} {L A M Z : List (Fin n)} {a b : Fin n}
    (h : findChord B L = some (A, M, Z, a, b)) :
    L = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0 := by
  have hm := List.mem_of_mem_head? h
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hm
  obtain ⟨⟨A', a', R'⟩, hp, ⟨M', b', Z'⟩, hq, hc, he⟩ := hm
  simp only [Prod.mk.injEq] at he hc
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  refine ⟨?_, hc⟩
  rw [(mem_splits _ _ _ _).1 hp, (mem_splits R' _ _ _).1 hq]

lemma findChord_none {B : Mat n} {L : List (Fin n)} (h : findChord B L = none) :
    ¬ ∃ A M Z : List (Fin n), ∃ a b : Fin n,
      L = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0 := by
  rintro ⟨A, M, Z, a, b, hL, hM, hAZ, hab⟩
  have : ((splits L).flatMap fun p => (splits p.2.2).filterMap fun q =>
      if q.1 ≠ [] ∧ (p.1 ≠ [] ∨ q.2.2 ≠ []) ∧ B p.2.1 q.2.1 ≠ 0 then
        some (p.1, q.1, q.2.2, p.2.1, q.2.1) else none) ≠ [] := by
    apply List.ne_nil_of_mem (a := (A, M, Z, a, b))
    simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨(A, a, M ++ b :: Z), (mem_splits _ _ _ _).2 hL, (M, b, Z), (mem_splits _ _ _ _).2 rfl,
      ⟨hM, hAZ, hab⟩, rfl⟩
  exact this (List.head?_eq_none_iff.1 h)

/-! ### Step (2): the winding target of a closed walk -/

-- the match hypotheses `hd`, `hc` are used in the termination proof
set_option linter.unusedVariables false in
/-- **The winding target of the closed walk `v₀ :: T`** (`T` ends at `v₀`): split at a repeated vertex or at
a chord and recurse; a chordless cycle gets its `Λ(B)` target `windTarget`. -/
def cwTgt (B : Mat n) : List (Fin n) → Fin n → ℤ
  | [], _ => 0
  | t :: T', v0 =>
    match hd : findDup (t :: T') with
    | some (A, M, Z, x) => cwTgt B (M ++ [x]) x + cwTgt B (A ++ x :: Z) v0
    | none =>
      if T'.length < 2 then 0 else
      match hc : findChord B (t :: T') with
      | some (A, M, Z, a, b) => cwTgt B (M ++ [b, a]) a + cwTgt B (A ++ a :: b :: Z) v0
      | none => windTarget B (fun i : Fin (T'.length + 1) => (t :: T').get i)
termination_by T _ => T.length
decreasing_by
  · have h := congrArg List.length (findDup_some hd)
    simp only [List.length_cons, List.length_append, List.length_nil] at h ⊢; omega
  · have h := congrArg List.length (findDup_some hd)
    simp only [List.length_cons, List.length_append] at h ⊢; omega
  · obtain ⟨h0, -, hAZ, -⟩ := findChord_some hc
    have h := congrArg List.length h0
    have hAZ' : 1 ≤ A.length + Z.length := by
      rcases hAZ with h' | h'
      · have := List.length_pos_iff.2 h'; omega
      · have := List.length_pos_iff.2 h'; omega
    simp only [List.length_cons, List.length_append, List.length_nil] at h ⊢; omega
  · obtain ⟨h0, hM, -, -⟩ := findChord_some hc
    have h := congrArg List.length h0
    have := List.length_pos_iff.2 hM
    simp only [List.length_cons, List.length_append] at h ⊢; omega

/-- **`cwTgt` is the wrap sum of any `o ∈ Λ(B)`** along a closed walk. -/
theorem wsum_eta_cwTgt {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (ho : InLambda B o) :
    ∀ (T : List (Fin n)) (v0 : Fin n), (v0 :: T).IsChain (fun a b => B a b ≠ 0) →
      (T = [] ∨ T.getLast? = some v0) → wsum (eta B o) (v0 :: T) = cwTgt B T v0 := by
  intro T
  induction hT : T.length using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro v0 hch hcl
  set f := eta B o with hfdef
  have hf : ∀ v w, f w v = -f v w := eta_anti hB o
  have hf0 : ∀ v, f v v = 0 := fun v => by have := hf v v; omega
  rcases T with _ | ⟨t, T⟩
  · simp [cwTgt]
  have hl : (t :: T).getLast? = some v0 := by
    rcases hcl with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    · exact h
  have hlast : (t :: T).getLast (List.cons_ne_nil _ _) = v0 := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl; exact Option.some.inj hl
  obtain ⟨hlink, hchC⟩ := List.isChain_cons_cons.1 hch
  simp only [List.length_cons] at hT
  rw [cwTgt]
  split
  · -- a repeated vertex
    rename_i A M Z x hd
    have hC := findDup_some hd
    have hlen := congrArg List.length hC
    simp only [List.length_cons, List.length_append] at hlen
    rw [hC] at hch hl ⊢
    have hch' : ((v0 :: A) ++ x :: (M ++ x :: Z)).IsChain (fun a b => B a b ≠ 0) := hch
    rw [List.isChain_split] at hch'
    obtain ⟨hcA, hcM⟩ := hch'
    have hcM' : ((x :: M) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
    rw [List.isChain_split] at hcM'
    obtain ⟨hcM1, hcZ⟩ := hcM'
    have h1 : wsum f (x :: (M ++ [x])) = cwTgt B (M ++ [x]) x :=
      ih (M ++ [x]).length (by simp; omega) (M ++ [x]) rfl x hcM1 (Or.inr (by simp))
    have h2 : wsum f (v0 :: (A ++ x :: Z)) = cwTgt B (A ++ x :: Z) v0 := by
      refine ih (A ++ x :: Z).length (by simp; omega) (A ++ x :: Z) rfl v0 ?_ (Or.inr ?_)
      · have : ((v0 :: A) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcA, hcZ⟩
        exact this
      · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, ← List.cons_append,
          List.getLast?_append_cons]
    have e1 : wsum f (v0 :: (A ++ x :: (M ++ x :: Z))) =
        wsum f ((v0 :: A) ++ [x]) + wsum f ((x :: M) ++ [x]) + wsum f (x :: Z) := by
      rw [show v0 :: (A ++ x :: (M ++ x :: Z)) = (v0 :: A) ++ x :: (M ++ x :: Z) from rfl,
        wsum_split f (v0 :: A) x (M ++ x :: Z),
        show x :: (M ++ x :: Z) = (x :: M) ++ x :: Z from rfl, wsum_split f (x :: M) x Z]; ring
    have e3 : wsum f (v0 :: (A ++ x :: Z)) = wsum f ((v0 :: A) ++ [x]) + wsum f (x :: Z) := by
      rw [show v0 :: (A ++ x :: Z) = (v0 :: A) ++ x :: Z from rfl, wsum_split f (v0 :: A) x Z]
    rw [e1, ← h1, ← h2, e3]
    have : wsum f (x :: (M ++ [x])) = wsum f ((x :: M) ++ [x]) := rfl
    rw [this]; ring
  · -- no repeated vertex
    rename_i hd
    have hnd := findDup_none hd
    split_ifs with hT2
    · rcases T with _ | ⟨u, T⟩
      · simp only [List.getLast_singleton] at hlast; subst hlast; simp [hf0]
      rcases T with _ | ⟨u2, T⟩
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
        have := hf u t; simp only [wsum_cons_cons, wsum_single]; linarith
      · simp at hT2
    · split
      · -- a chord
        rename_i A M Z a b hc
        obtain ⟨hC, hM, hAZ, hab⟩ := findChord_some hc
        have hlen := congrArg List.length hC
        simp only [List.length_cons, List.length_append] at hlen
        have hMpos : 1 ≤ M.length := List.length_pos_iff.2 hM
        have hAZpos : 1 ≤ A.length + Z.length := by
          rcases hAZ with h | h
          · have := List.length_pos_iff.2 h; omega
          · have := List.length_pos_iff.2 h; omega
        rw [hC] at hch hl ⊢
        have hch' : ((v0 :: A) ++ a :: ((a :: M).tail ++ b :: Z)).IsChain
            (fun a b => B a b ≠ 0) := hch
        rw [List.isChain_split] at hch'
        obtain ⟨hcA, hcM⟩ := hch'
        have hcM' : ((a :: M) ++ b :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
        rw [List.isChain_split] at hcM'
        obtain ⟨hcM1, hcZ⟩ := hcM'
        have hba : B b a ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hab
        have h1 : wsum f (a :: (M ++ [b, a])) = cwTgt B (M ++ [b, a]) a := by
          refine ih (M ++ [b, a]).length (by simp; omega) (M ++ [b, a]) rfl a ?_ (Or.inr (by simp))
          have : ((a :: M) ++ b :: [a]).IsChain (fun a b => B a b ≠ 0) := by
            rw [List.isChain_split]; exact ⟨hcM1, List.isChain_pair.2 hba⟩
          exact this
        have h2 : wsum f (v0 :: (A ++ a :: b :: Z)) = cwTgt B (A ++ a :: b :: Z) v0 := by
          refine ih (A ++ a :: b :: Z).length (by simp; omega) (A ++ a :: b :: Z) rfl v0 ?_
            (Or.inr ?_)
          · have : ((v0 :: A) ++ a :: b :: Z).IsChain (fun a b => B a b ≠ 0) := by
              rw [List.isChain_split, List.isChain_cons_cons]; exact ⟨hcA, hab, hcZ⟩
            exact this
          · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, List.getLast?_cons_cons,
              ← List.cons_append, List.getLast?_append_cons]
        have e1 : wsum f (v0 :: (A ++ a :: (M ++ b :: Z))) =
            wsum f ((v0 :: A) ++ [a]) + wsum f ((a :: M) ++ [b]) + wsum f (b :: Z) := by
          rw [show v0 :: (A ++ a :: (M ++ b :: Z)) = (v0 :: A) ++ a :: (M ++ b :: Z) from rfl,
            wsum_split f (v0 :: A) a (M ++ b :: Z),
            show a :: (M ++ b :: Z) = (a :: M) ++ b :: Z from rfl, wsum_split f (a :: M) b Z]; ring
        have e2 : wsum f (a :: (M ++ [b, a])) = wsum f ((a :: M) ++ [b]) + f b a := by
          rw [show a :: (M ++ [b, a]) = (a :: M) ++ b :: [a] from rfl, wsum_split f (a :: M) b [a]]
          simp
        have e3 : wsum f (v0 :: (A ++ a :: b :: Z)) =
            wsum f ((v0 :: A) ++ [a]) + f a b + wsum f (b :: Z) := by
          rw [show v0 :: (A ++ a :: b :: Z) = (v0 :: A) ++ a :: b :: Z from rfl,
            wsum_split f (v0 :: A) a (b :: Z), wsum_cons_cons]; ring
        rw [e1, ← h1, ← h2, e2, e3]; have := hf a b; linarith
      · -- a chordless cycle
        rename_i hc
        have hcc := chordless_of_list hB hnd (by omega) hchC (by rw [hlast]; exact hlink)
          (findChord_none hc)
        have hw := ho _ _ hcc
        rw [wind_eq_sum_eta, cyc_sum, hlast] at hw
        rw [windTarget, ← hw, wsum_cons_cons]; ring

/-! ### Walks from a root: breadth-first search -/

/-- One round of breadth-first search: a vertex not reached yet gets the walk of its first reached
neighbour, extended by itself. -/
def bfsStep (B : Mat n) (P : Fin n → Option (List (Fin n))) (v : Fin n) : Option (List (Fin n)) :=
  match P v with
  | some p => some p
  | none => (List.finRange n).findSome? fun u => if B u v ≠ 0 then (P u).map (· ++ [v]) else none

/-- `k` rounds of breadth-first search from `r`. -/
def bfs (B : Mat n) (r : Fin n) : ℕ → Fin n → Option (List (Fin n))
  | 0 => fun v => if v = r then some [] else none
  | k + 1 => memo (bfsStep B (bfs B r k))

/-- `r :: p` is a walk of the underlying graph ending at `v`. -/
def IsWalkTo (B : Mat n) (r v : Fin n) (p : List (Fin n)) : Prop :=
  (r :: p).IsChain (fun a b => B a b ≠ 0) ∧ (r :: p).getLast (List.cons_ne_nil _ _) = v

lemma bfs_sound (B : Mat n) (r : Fin n) :
    ∀ k v p, bfs B r k v = some p → IsWalkTo B r v p ∧ p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v p h
    simp only [bfs] at h
    split_ifs at h with hv
    · cases h; subst hv; exact ⟨⟨List.isChain_singleton _, rfl⟩, le_rfl⟩
  | succ k ih =>
    intro v p h
    simp only [bfs, bfsStep, memo_eq] at h
    split at h
    · rename_i p' hp'
      cases h
      obtain ⟨hw, hl⟩ := ih v p hp'
      exact ⟨hw, by omega⟩
    · obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
      split_ifs at hu with huv
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 hu
      obtain ⟨⟨hc, hlast⟩, hlen⟩ := ih u p' hp'
      refine ⟨⟨?_, ?_⟩, by simp; omega⟩
      · rw [← List.cons_append, List.isChain_append]
        refine ⟨hc, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]; exact huv
      · simp

lemma bfs_mono (B : Mat n) (r : Fin n) (k : ℕ) (v : Fin n) (h : (bfs B r k v).isSome) :
    (bfs B r (k + 1) v).isSome := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp only [bfs, bfsStep, memo_eq, hp, Option.isSome_some]

lemma bfs_card (B : Mat n) (r : Fin n) (hconn : IsConnected B) :
    ∀ k, min (k + 1) n ≤ (Finset.univ.filter fun v => (bfs B r k v).isSome).card := by
  intro k
  induction k with
  | zero =>
    have : r ∈ Finset.univ.filter fun v => (bfs B r 0 v).isSome := by simp [bfs]
    have := Finset.card_pos.2 ⟨r, this⟩
    omega
  | succ k ih =>
    set R := Finset.univ.filter fun v => (bfs B r k v).isSome
    set R' := Finset.univ.filter fun v => (bfs B r (k + 1) v).isSome
    have hsub : R ⊆ R' := fun v hv => by
      simp only [R, R', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact bfs_mono B r k v hv
    by_cases hall : ∀ v, (bfs B r k v).isSome
    · have : R' = Finset.univ := Finset.eq_univ_of_forall fun v => by
        simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]; exact bfs_mono B r k v (hall v)
      rw [this, Finset.card_univ, Fintype.card_fin]; omega
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    have hr : (bfs B r k r).isSome := by
      clear ih hsub hv
      induction k with
      | zero => simp [bfs]
      | succ k ihk => exact bfs_mono B r k r ihk
    -- an edge leaving the reached set
    have hedge : ∃ u w, (bfs B r k u).isSome ∧ ¬ (bfs B r k w).isSome ∧ B u w ≠ 0 := by
      have hpath := hconn r v
      clear ih hsub R R'
      induction hpath with
      | refl => exact absurd hr hv
      | tail hab hbc ihp =>
        rename_i b c
        by_cases hb : (bfs B r k b).isSome
        · exact ⟨b, c, hb, by simpa using hv, hbc⟩
        · exact ihp (by simpa using hb)
    obtain ⟨u, w, hu, hw, huw⟩ := hedge
    have hw' : (bfs B r (k + 1) w).isSome := by
      have hnone : bfs B r k w = none := by simpa using hw
      simp only [bfs, bfsStep, memo_eq, hnone]
      rw [List.findSome?_isSome_iff]
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hu
      exact ⟨u, List.mem_finRange u, by simp [huw, hp]⟩
    have hss : R ⊂ R' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => ?_⟩
      have : w ∈ R' := by simp [R', hw']
      rw [← he] at this
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hw this
    have := Finset.card_lt_card hss
    omega

lemma bfs_all (B : Mat n) (r : Fin n) (hconn : IsConnected B) (v : Fin n) :
    (bfs B r n v).isSome := by
  have h := bfs_card B r hconn n
  have hle : (Finset.univ.filter fun v => (bfs B r n v).isSome).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have heq : (Finset.univ.filter fun v => (bfs B r n v).isSome) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have : v ∈ Finset.univ.filter fun v => (bfs B r n v).isSome := by rw [heq]; exact Finset.mem_univ v
  simpa using this

/-- The walk from `r` to `v` found by the search (`[]` if none). -/
def walk (B : Mat n) (r v : Fin n) : List (Fin n) := (bfs B r n v).getD []

lemma walk_spec (B : Mat n) (r : Fin n) (hconn : IsConnected B) (v : Fin n) :
    IsWalkTo B r v (walk B r v) ∧ (walk B r v).length ≤ n := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (bfs_all B r hconn v)
  have : walk B r v = p := by simp [walk, hp]
  rw [this]; exact bfs_sound B r n v p hp

/-! ### The cochain `κ` -/

/-- `κ₀(u,v)`: the target of the closed walk `r ⇝ u → v ⇝ r`. -/
def kap0 (B : Mat n) (r u v : Fin n) : ℤ := cwTgt B (walk B r u ++ (r :: walk B r v).reverse) r

/-- **The cochain `κ`**: `κ₀` made antisymmetric. -/
def kap (B : Mat n) (r u v : Fin n) : ℤ :=
  if u < v then kap0 B r u v else if v < u then -kap0 B r v u else 0

lemma kap_anti (B : Mat n) (r : Fin n) (u v : Fin n) : kap B r v u = -kap B r u v := by
  unfold kap
  rcases lt_trichotomy u v with h | rfl | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h]
  · simp
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h, neg_neg]

/-- On joined pairs, `κ₀ = η_o + δ(Pot)` for every `o ∈ Λ(B)`. -/
lemma kap0_eq {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) {o : Equiv.Perm (Fin n)}
    (ho : InLambda B o) (r : Fin n) {u v : Fin n} (huv : B u v ≠ 0) :
    kap0 B r u v = wsum (eta B o) (r :: walk B r u) + eta B o u v -
      wsum (eta B o) (r :: walk B r v) := by
  set f := eta B o
  have hf : ∀ v w, f w v = -f v w := eta_anti hB o
  obtain ⟨⟨hcu, hlu⟩, -⟩ := walk_spec B r hconn u
  obtain ⟨⟨hcv, hlv⟩, -⟩ := walk_spec B r hconn v
  set Y := (r :: walk B r v).reverse with hY
  have hYne : Y ≠ [] := by simp [hY]
  have hYhead : Y.head hYne = v := by simp only [hY, List.head_reverse]; exact hlv
  have hYlast : Y.getLast hYne = r := by simp [hY]
  obtain ⟨y, Y', hYc⟩ : ∃ y Y', Y = y :: Y' := List.exists_cons_of_ne_nil hYne
  have hyv : y = v := by rw [← hYhead]; simp [hYc]
  have hsymm : ∀ a b, B a b ≠ 0 → B b a ≠ 0 := fun a b h => by rw [hB]; exact neg_ne_zero.2 h
  have h := wsum_eta_cwTgt hB ho (walk B r u ++ Y) r ?_ ?_
  · unfold kap0
    rw [← h, ← List.cons_append, hYc, wsum_split, wsum_append_single f y _ (List.cons_ne_nil _ _),
      hlu, ← hYc, hY, wsum_reverse f hf, hyv]
    ring
  · have hcY : Y.IsChain (fun a b => B a b ≠ 0) := by
      rw [hY, List.isChain_reverse]; exact hcv.imp fun a b h => hsymm a b h
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hcu, hcY, fun x hx z hz => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlu, Option.mem_some_iff] at hx
    rw [hYc, List.head?_cons, Option.mem_some_iff] at hz
    rw [← hx, ← hz, hyv]; exact huv
  · right
    rw [List.getLast?_append, List.getLast?_eq_some_getLast hYne, hYlast]; rfl

lemma kap_eq {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) {o : Equiv.Perm (Fin n)}
    (ho : InLambda B o) (r : Fin n) {u v : Fin n} (huv : B u v ≠ 0) :
    kap B r u v = wsum (eta B o) (r :: walk B r u) + eta B o u v -
      wsum (eta B o) (r :: walk B r v) := by
  have hvu : B v u ≠ 0 := by rw [hB]; exact neg_ne_zero.2 huv
  have hne := ne_of_joined hB huv
  unfold kap
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h]; exact kap0_eq hB hconn ho r huv
  · rw [if_neg (not_lt.2 h.le), if_pos h, kap0_eq hB hconn ho r hvu, eta_anti hB o u v]; ring

/-- **Step (2) of Proposition `windingorder`**: `κ` has the periods of `Λ(B)` on all chordless cycles. -/
theorem kap_period {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) (hΛ : ∃ o, InLambda B o)
    (r : Fin n) : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
      period (kap B r) w = windTarget B w := by
  obtain ⟨o, ho⟩ := hΛ
  intro ℓ w hw
  set P : Fin n → ℤ := fun x => wsum (eta B o) (r :: walk B r x)
  have e : period (kap B r) w =
      wind B o w + ∑ i, (-(P (w (finRotate ℓ i))) - -(P (w i))) := by
    rw [period, wind_eq_sum_eta, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kap_eq hB hconn ho r (hw.adj i)]; ring
  rw [e, sum_rot_sub (fun i => -(P (w i))), add_zero, ho ℓ w hw, windTarget]

/-! ### Step (3): Bellman–Ford for difference constraints -/

lemma foldl_min_le_init {ι : Type*} (c : ι → Prop) [DecidablePred c] (g : ι → ℤ) :
    ∀ (l : List ι) (a : ℤ), l.foldl (fun acc i => if c i then min acc (g i) else acc) a ≤ a
  | [], a => le_rfl
  | i :: l, a => by
    simp only [List.foldl_cons]
    refine (foldl_min_le_init c g l _).trans ?_
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

lemma foldl_min_le_mem {ι : Type*} (c : ι → Prop) [DecidablePred c] (g : ι → ℤ) :
    ∀ (l : List ι) (a : ℤ) (i : ι), i ∈ l → c i →
      l.foldl (fun acc i => if c i then min acc (g i) else acc) a ≤ g i
  | [], a, i, hi, _ => absurd hi (List.not_mem_nil)
  | j :: l, a, i, hi, hc => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hi with rfl | hi
    · refine (foldl_min_le_init c g l _).trans ?_
      rw [if_pos hc]; exact min_le_right _ _
    · exact foldl_min_le_mem c g l _ i hi hc

lemma le_foldl_min {ι : Type*} (c : ι → Prop) [DecidablePred c] (g : ι → ℤ) (m : ℤ) :
    ∀ (l : List ι) (a : ℤ), m ≤ a → (∀ i ∈ l, c i → m ≤ g i) →
      m ≤ l.foldl (fun acc i => if c i then min acc (g i) else acc) a
  | [], a, ha, _ => ha
  | j :: l, a, ha, hg => by
    simp only [List.foldl_cons]
    refine le_foldl_min c g m l _ ?_ fun i hi hc => hg i (List.mem_cons_of_mem _ hi) hc
    split_ifs with hj
    · exact le_min ha (hg j List.mem_cons_self hj)
    · exact ha

/-- One Bellman–Ford round for the constraints `Y_j ≤ Y_i + w(i,j)` over joined pairs. -/
def bfRound (B : Mat n) (w : Fin n → Fin n → ℤ) (d : Fin n → ℤ) (j : Fin n) : ℤ :=
  (List.finRange n).foldl (fun acc i => if B i j ≠ 0 then min acc (d i + w i j) else acc) (d j)

/-- Bellman–Ford rounds with early stop. -/
def bfIter (B : Mat n) (w : Fin n → Fin n → ℤ) : ℕ → (Fin n → ℤ) → (Fin n → ℤ)
  | 0, d => d
  | k + 1, d => let d' := memo (bfRound B w d); if d' = d then d else bfIter B w k d'

lemma bfRound_le (B : Mat n) (w : Fin n → Fin n → ℤ) (d : Fin n → ℤ) (j : Fin n) :
    bfRound B w d j ≤ d j := foldl_min_le_init _ _ _ _

lemma bfRound_le_edge (B : Mat n) (w : Fin n → Fin n → ℤ) (d : Fin n → ℤ) {i j : Fin n}
    (h : B i j ≠ 0) : bfRound B w d j ≤ d i + w i j :=
  foldl_min_le_mem _ (fun i => d i + w i j) _ _ i (List.mem_finRange i) h

lemma le_bfRound (B : Mat n) (w : Fin n → Fin n → ℤ) {Y d : Fin n → ℤ}
    (hY : ∀ i j, B i j ≠ 0 → Y j ≤ Y i + w i j) (hd : ∀ j, Y j ≤ d j) (j : Fin n) :
    Y j ≤ bfRound B w d j :=
  le_foldl_min _ _ _ _ _ (hd j) fun i _ hc => by have := hY i j hc; have := hd i; linarith

/-- **Bellman–Ford finds a solution**: if `Y ≤ d` solves the constraints and `Σ (d - Y) ≤ k`, then `k`
rounds from `d` end at a solution. -/
theorem bfIter_feasible (B : Mat n) (w : Fin n → Fin n → ℤ) {Y : Fin n → ℤ}
    (hY : ∀ i j, B i j ≠ 0 → Y j ≤ Y i + w i j) :
    ∀ (k : ℕ) (d : Fin n → ℤ), (∀ j, Y j ≤ d j) → ∑ j, (d j - Y j) ≤ k →
      ∀ i j, B i j ≠ 0 → bfIter B w k d j ≤ bfIter B w k d i + w i j := by
  intro k
  induction k with
  | zero =>
    intro d hd hsum i j hij
    have h0 : ∀ j, d j = Y j := by
      intro j
      have hnn : ∀ x ∈ (Finset.univ : Finset (Fin n)), 0 ≤ d x - Y x := fun x _ => by
        have := hd x; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm (by exact_mod_cast hsum) (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)
      linarith
    simp only [bfIter, h0]; exact hY i j hij
  | succ k ih =>
    intro d hd hsum i j hij
    simp only [bfIter, memo_eq]
    split_ifs with hfix
    · have := bfRound_le_edge B w d (j := j) hij
      rw [hfix] at this; exact this
    · refine ih _ (le_bfRound B w hY hd) ?_ i j hij
      obtain ⟨x, hx⟩ : ∃ x, bfRound B w d x ≠ d x := by
        by_contra h; push Not at h; exact hfix (funext h)
      have hlt : bfRound B w d x < d x := lt_of_le_of_ne (bfRound_le B w d x) hx
      have hle : ∑ j, (bfRound B w d j - Y j) < ∑ j, (d j - Y j) :=
        Finset.sum_lt_sum (fun j _ => by have := bfRound_le B w d j; linarith)
          ⟨x, Finset.mem_univ x, by linarith⟩
      push_cast at hsum ⊢; linarith

/-- Along a walk, a solution changes by at most `W` per step. -/
lemma walk_spread {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n → ℤ} {Y : Fin n → ℤ}
    (hY : ∀ i j, B i j ≠ 0 → Y j ≤ Y i + w i j) {W : ℤ} (hW : ∀ i j, |w i j| ≤ W) :
    ∀ (p : List (Fin n)) (a : Fin n), (a :: p).IsChain (fun a b => B a b ≠ 0) →
      |Y ((a :: p).getLast (List.cons_ne_nil _ _)) - Y a| ≤ p.length * W
  | [], a, _ => by simp
  | b :: p, a, h => by
    obtain ⟨hab, hc⟩ := List.isChain_cons_cons.1 h
    have ih := walk_spread hB hY hW p b hc
    rw [List.getLast_cons_cons]
    have hba : B b a ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hab
    have h1 := hY a b hab
    have h2 := hY b a hba
    have h3 := (abs_le.1 (hW a b)).2
    have h4 := (abs_le.1 (hW b a)).2
    have hstep : |Y b - Y a| ≤ W := abs_le.2 ⟨by linarith, by linarith⟩
    calc |Y ((b :: p).getLast (List.cons_ne_nil _ _)) - Y a|
        ≤ |Y ((b :: p).getLast (List.cons_ne_nil _ _)) - Y b| + |Y b - Y a| := abs_sub_le _ _ _
      _ ≤ p.length * W + W := add_le_add ih hstep
      _ = ((b :: p).length : ℤ) * W := by simp; ring

/-! ### A computable sort -/

/-- `u` comes before `v` when sorting by `(key, index)`. -/
def keyLt (key : Fin n → ℤ) (u v : Fin n) : Prop := key u < key v ∨ (key u = key v ∧ u < v)

instance (key : Fin n → ℤ) (u v : Fin n) : Decidable (keyLt key u v) := by
  unfold keyLt; infer_instance

lemma keyLt_trans {key : Fin n → ℤ} {u v w : Fin n} (h1 : keyLt key u v) (h2 : keyLt key v w) :
    keyLt key u w := by
  unfold keyLt at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

lemma keyLt_irrefl {key : Fin n → ℤ} {v : Fin n} : ¬ keyLt key v v := by unfold keyLt; simp

lemma keyLt_total {key : Fin n → ℤ} {u v : Fin n} (h : u ≠ v) : keyLt key u v ∨ keyLt key v u := by
  unfold keyLt
  rcases lt_trichotomy (key u) (key v) with h1 | h1 | h1
  · left; left; exact h1
  · rcases lt_or_gt_of_ne h with h2 | h2
    · left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1.symm, h2⟩
  · right; left; exact h1

/-- The rank of `v` when sorting by `(key, index)`. -/
def rank (key : Fin n → ℤ) (v : Fin n) : ℕ := (Finset.univ.filter fun u => keyLt key u v).card

lemma rank_lt (key : Fin n → ℤ) (v : Fin n) : rank key v < n := by
  have hss : (Finset.univ.filter fun u => keyLt key u v) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩
    have : v ∈ Finset.univ.filter fun u => keyLt key u v := by rw [h]; exact Finset.mem_univ v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact keyLt_irrefl this
  have := Finset.card_lt_card hss
  simpa [rank] using this

lemma rank_lt_rank {key : Fin n → ℤ} {u v : Fin n} (h : keyLt key u v) : rank key u < rank key v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact keyLt_trans hx h
  · have : u ∈ Finset.univ.filter fun x => keyLt key x v := by simpa using h
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact keyLt_irrefl this

/-- The rank as an element of `Fin n`. -/
def rankFin (key : Fin n → ℤ) (v : Fin n) : Fin n := ⟨rank key v, rank_lt key v⟩

lemma rankFin_injective (key : Fin n → ℤ) : Function.Injective (rankFin key) := by
  intro u v h
  by_contra hne
  have h' : rank key u = rank key v := congrArg Fin.val h
  rcases keyLt_total (key := key) hne with h1 | h1
  · have := rank_lt_rank h1; omega
  · have := rank_lt_rank h1; omega

lemma rankFin_bijective (key : Fin n → ℤ) : Function.Bijective (rankFin key) :=
  Finite.injective_iff_bijective.1 (rankFin_injective key)

/-- **Sorting by `(key, index)`** (computable): position `a` holds the vertex of rank `a`. -/
def sortBy (key : Fin n → ℤ) : Equiv.Perm (Fin n) :=
  (Equiv.mk (rankFin key) (Fintype.bijInv (rankFin_bijective key))
    (Fintype.leftInverse_bijInv _) (Fintype.rightInverse_bijInv _)).symm

lemma opos_sortBy (key : Fin n → ℤ) (v : Fin n) : opos (sortBy key) v = rank key v := rfl

lemma opos_sortBy_lt {key : Fin n → ℤ} {u v : Fin n} (h : key u < key v) :
    opos (sortBy key) u < opos (sortBy key) v := by
  rw [opos_sortBy, opos_sortBy]; exact rank_lt_rank (Or.inl h)

/-! ### Step (3) for any order sorted by `Y mod N` -/

/-- **Proposition `windingorder`**, soundness of step (3), for any order `o` that sorts the vertices by
`Y mod N` (the proof of `windingorder_sound`, with `opos_sortOrder_lt` replaced by the hypothesis). -/
theorem windingorder_sound_of {B : Mat n} (hB : IsSkew B) (κ : Fin n → Fin n → ℤ)
    (hanti : ∀ v w, κ w v = -κ v w)
    (hper : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → period κ w = windTarget B w)
    {N : ℤ} (hN : 0 < N) (Y : Fin n → ℤ)
    (hY : ∀ u v, 0 < B u v → 1 ≤ Y v - Y u + N * κ u v ∧ Y v - Y u + N * κ u v ≤ N - 1)
    (o : Equiv.Perm (Fin n)) (hkey : ∀ u v, Y u % N < Y v % N → opos o u < opos o v) :
    InLambda B o := by
  set q : Fin n → ℤ := fun v => Y v / N
  have hx0 : ∀ v, 0 ≤ Y v % N := fun v => Int.emod_nonneg _ hN.ne'
  have hxN : ∀ v, Y v % N < N := fun v => Int.emod_lt_of_pos _ hN
  have hYd : ∀ v, Y v = Y v % N + N * q v := fun v => (Int.emod_add_mul_ediv (Y v) N).symm
  have harrow : ∀ u v, 0 < B u v → eta B o u v = κ u v + q v - q u := by
    intro u v huv
    obtain ⟨h1, h2⟩ := hY u v huv
    set m := q v - q u + κ u v with hm
    have hexp : Y v - Y u + N * κ u v = (Y v % N - Y u % N) + N * m := by
      rw [hm]; linear_combination hYd v - hYd u
    rw [hexp] at h1 h2
    have hm0 : 0 ≤ m := by
      by_contra hneg; push Not at hneg
      have : N * m ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      have := hx0 u; have := hx0 v; have := hxN u; have := hxN v; linarith
    have hm1 : m ≤ 1 := by
      by_contra hbig; push Not at hbig
      have : N * 2 ≤ N * m := mul_le_mul_of_nonneg_left (by omega) hN.le
      have := hx0 u; have := hx0 v; have := hxN u; have := hxN v; linarith
    unfold eta
    simp only [huv, true_and, not_lt_of_gt huv, false_and, if_false, sub_zero]
    rcases (show m = 0 ∨ m = 1 by omega) with h0 | h0
    · rw [h0, mul_zero, add_zero] at h1
      have := hkey u v (by omega)
      rw [if_neg (by omega)]; omega
    · rw [h0, mul_one] at h2
      have := hkey v u (by omega)
      rw [if_pos this]; omega
  have hjoined : ∀ u v, B u v ≠ 0 → eta B o u v = κ u v + q v - q u := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · have hvu : 0 < B v u := by rw [hB]; linarith
      rw [eta_anti hB o, harrow v u hvu, hanti v u]; ring
    · exact harrow u v h
  intro ℓ w hw
  rw [wind_eq_sum_eta, ← windTarget, ← hper ℓ w hw]
  have e : ∑ i, eta B o (w i) (w (finRotate ℓ i)) =
      period κ w + ∑ i, (q (w (finRotate ℓ i)) - q (w i)) := by
    rw [period, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hjoined _ _ (hw.adj i)]; ring
  rw [e, sum_rot_sub (fun i => q (w i)), add_zero]

/-! ### The computable element of `Λ(B)` -/

/-- The weights of step (3): `Y_j ≤ Y_i + w(i,j)` on joined pairs encodes `1 ≤ Y_v - Y_u + Nκ_uv ≤ N - 1`
on the arrows `u → v`. -/
def windW (B : Mat n) (κ : Fin n → Fin n → ℤ) (N : ℤ) (i j : Fin n) : ℤ :=
  if 0 < B i j then N - 1 - N * κ i j else -(N * κ i j) - 1

lemma windW_of {B : Mat n} (hB : IsSkew B) {κ : Fin n → Fin n → ℤ} (hanti : ∀ v w, κ w v = -κ v w)
    {N : ℤ} {Y : Fin n → ℤ}
    (h : ∀ u v, 0 < B u v → 1 ≤ Y v - Y u + N * κ u v ∧ Y v - Y u + N * κ u v ≤ N - 1) :
    ∀ i j, B i j ≠ 0 → Y j ≤ Y i + windW B κ N i j := by
  intro i j hij
  unfold windW
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [if_neg (not_lt.2 hlt.le)]
    have hji : 0 < B j i := by rw [hB]; linarith
    have := (h j i hji).1
    rw [hanti i j] at this; linarith
  · rw [if_pos hgt]
    have := (h i j hgt).2; linarith

lemma of_windW {B : Mat n} (hB : IsSkew B) {κ : Fin n → Fin n → ℤ} (hanti : ∀ v w, κ w v = -κ v w)
    {N : ℤ} {Y : Fin n → ℤ} (h : ∀ i j, B i j ≠ 0 → Y j ≤ Y i + windW B κ N i j) :
    ∀ u v, 0 < B u v → 1 ≤ Y v - Y u + N * κ u v ∧ Y v - Y u + N * κ u v ≤ N - 1 := by
  intro u v huv
  have hvu : B v u < 0 := by rw [hB]; linarith
  have h1 := h u v huv.ne'
  have h2 := h v u hvu.ne
  unfold windW at h1 h2
  rw [if_pos huv] at h1
  rw [if_neg (not_lt.2 hvu.le), hanti u v] at h2
  constructor <;> linarith

/-- Fuel for Bellman–Ford: `2n · n · Σ |w|`. -/
def bfFuel (w : Fin n → Fin n → ℤ) : ℕ := 2 * n * (n * (∑ i, ∑ j, |w i j|).toNat)

/-- **A computable element of `Λ(B)`** (Proposition `windingorder`): `κ` from closed-walk targets, Bellman–Ford
for the constraints, and the sort by `Y mod (n+1)`. -/
def lambdaOrder (B : Mat n) (r : Fin n) : Equiv.Perm (Fin n) :=
  let w := memo2 (windW B (memo2 (kap B r)) ((n : ℤ) + 1))
  let Y := memo (bfIter B w (bfFuel w) 0)
  sortBy (memo fun v => Y v % ((n : ℤ) + 1))

lemma lambdaOrder_eq (B : Mat n) (r : Fin n) : lambdaOrder B r =
    sortBy fun v => bfIter B (windW B (kap B r) ((n : ℤ) + 1))
      (bfFuel (windW B (kap B r) ((n : ℤ) + 1))) 0 v % ((n : ℤ) + 1) := by
  simp only [lambdaOrder, memo_eq, memo2_eq]

/-- **Proposition `windingorder`, all steps**: for connected skew `B` with `Λ(B) ≠ ∅`, the computable
`lambdaOrder B r` lies in `Λ(B)`. -/
theorem lambdaOrder_inLambda {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (hΛ : ∃ o, InLambda B o) (r : Fin n) : InLambda B (lambdaOrder B r) := by
  rw [lambdaOrder_eq]
  obtain ⟨o, ho⟩ := hΛ
  set κ := kap B r
  have hper := kap_period hB hconn ⟨o, ho⟩ r
  have hanti : ∀ v w, κ w v = -κ v w := fun v w => kap_anti B r v w
  obtain ⟨Ys, hYs⟩ := windingorder_complete hB ho κ hanti hper
  set N : ℤ := (n : ℤ) + 1 with hNdef
  have hN : 0 < N := by positivity
  set w := windW B κ N with hwdef
  have hfeas : ∀ i j, B i j ≠ 0 → Ys j ≤ Ys i + w i j :=
    windW_of hB hanti (N := N) (fun u v huv => by
      have := hYs u v huv; constructor <;> linarith [this.1, this.2])
  set W : ℤ := ∑ i, ∑ j, |w i j| with hWdef
  have hW : ∀ i j, |w i j| ≤ W := fun i j =>
    (Finset.single_le_sum (f := fun j => |w i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |w i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the spread of `Ys` from the root
  have hspread : ∀ j, |Ys j - Ys r| ≤ n * W := by
    intro j
    obtain ⟨⟨hc, hl⟩, hlen⟩ := walk_spec B r hconn j
    have := walk_spread hB hfeas hW _ r hc
    rw [hl] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hW0)
  -- the normalized solution
  set Y0 : Fin n → ℤ := fun j => Ys j - Ys r - n * W
  have hY0 : ∀ i j, B i j ≠ 0 → Y0 j ≤ Y0 i + w i j := fun i j h => by
    have := hfeas i j h; simp only [Y0]; linarith
  have hY0le : ∀ j, Y0 j ≤ (0 : Fin n → ℤ) j := fun j => by
    have := (abs_le.1 (hspread j)).2; simp only [Y0, Pi.zero_apply]; linarith
  have hsum : ∑ j, ((0 : Fin n → ℤ) j - Y0 j) ≤ (bfFuel w : ℤ) := by
    have hterm : ∀ j, (0 : Fin n → ℤ) j - Y0 j ≤ 2 * (n * W) := fun j => by
      have := (abs_le.1 (hspread j)).1; simp only [Y0, Pi.zero_apply]; linarith
    calc ∑ j, ((0 : Fin n → ℤ) j - Y0 j) ≤ ∑ _j : Fin n, 2 * (n * W) := Finset.sum_le_sum fun j _ => hterm j
      _ = (bfFuel w : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold bfFuel
          rw [← hWdef]
          push_cast
          rw [Int.toNat_of_nonneg hW0]; ring
  have hbf := bfIter_feasible B w hY0 (bfFuel w) 0 hY0le hsum
  set Yb := bfIter B w (bfFuel w) 0
  have hYb := of_windW hB hanti hbf
  exact windingorder_sound_of hB κ hanti hper hN Yb hYb _ fun u v h => opos_sortBy_lt h

end Sel

end QuiverMutation
