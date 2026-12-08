import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Card

/-!
# Weak-source decidability, part 4: breadth-first closure (generic)

A list `S` is grown by the new neighbours `newNbrs nb S` until nothing new appears or the fuel runs out
(`closure`). Correctness:

* `subset_closure`, `closure_sound` (elements stay in any `nb`-closed predicate), `closure_nodup`;
* `closure_closed`: if every duplicate-free list of `P`-elements has length `≤ N`, and `|S| + fuel > N`, the result
  is closed under `nb` (so it contains everything reachable from `S`, `mem_of_closed`).
-/

namespace KDescWeak

variable {α : Type*} [DecidableEq α]

/-- The neighbours of elements of `S` that are not in `S`, without repetitions. -/
def newNbrs (nb : α → List α) (S : List α) : List α := ((S.flatMap nb).filter fun y => y ∉ S).dedup

/-- Breadth-first closure with fuel: add new neighbours until none appear. -/
def closure (nb : α → List α) : ℕ → List α → List α
  | 0, S => S
  | f + 1, S => if (newNbrs nb S).isEmpty then S else closure nb f (S ++ newNbrs nb S)

lemma mem_newNbrs {nb : α → List α} {S : List α} {y : α} :
    y ∈ newNbrs nb S ↔ (∃ x ∈ S, y ∈ nb x) ∧ y ∉ S := by
  simp [newNbrs, List.mem_dedup, List.mem_filter, List.mem_flatMap]

lemma subset_closure (nb : α → List α) : ∀ (f : ℕ) (S : List α), ∀ x ∈ S, x ∈ closure nb f S
  | 0, _, _, hx => hx
  | f + 1, S, x, hx => by
    unfold closure
    split_ifs
    · exact hx
    · exact subset_closure nb f _ x (List.mem_append_left _ hx)

/-- **Soundness**: an `nb`-closed predicate true on `S` is true on the closure. -/
lemma closure_sound (nb : α → List α) (P : α → Prop) (hP : ∀ x y, P x → y ∈ nb x → P y) :
    ∀ (f : ℕ) (S : List α), (∀ x ∈ S, P x) → ∀ x ∈ closure nb f S, P x
  | 0, _, hS => hS
  | f + 1, S, hS => by
    unfold closure
    split_ifs
    · exact hS
    · refine closure_sound nb P hP f _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact hS x hx
      · obtain ⟨⟨z, hz, hxz⟩, -⟩ := mem_newNbrs.1 hx
        exact hP z x (hS z hz) hxz

lemma nodup_append_newNbrs {nb : α → List α} {S : List α} (hS : S.Nodup) : (S ++ newNbrs nb S).Nodup := by
  refine hS.append (List.nodup_dedup _) ?_
  intro x hx hx'
  exact (mem_newNbrs.1 hx').2 hx

lemma closure_nodup (nb : α → List α) : ∀ (f : ℕ) (S : List α), S.Nodup → (closure nb f S).Nodup
  | 0, _, hS => hS
  | f + 1, S, hS => by
    unfold closure
    split_ifs
    · exact hS
    · exact closure_nodup nb f _ (nodup_append_newNbrs hS)

/-- **Completeness**: with enough fuel the closure is closed under `nb`. -/
lemma closure_closed (nb : α → List α) (P : α → Prop) (hP : ∀ x y, P x → y ∈ nb x → P y) (N : ℕ)
    (hN : ∀ T : List α, T.Nodup → (∀ x ∈ T, P x) → T.length ≤ N) :
    ∀ (f : ℕ) (S : List α), S.Nodup → (∀ x ∈ S, P x) → N < S.length + f →
      ∀ x ∈ closure nb f S, ∀ y ∈ nb x, y ∈ closure nb f S
  | 0, S, hS, hPS, hlt => absurd (hN S hS hPS) (by omega)
  | f + 1, S, hS, hPS, hlt => by
    unfold closure
    split_ifs with he
    · intro x hx y hy
      by_contra hyS
      have : y ∈ newNbrs nb S := mem_newNbrs.2 ⟨⟨x, hx, hy⟩, hyS⟩
      rw [List.isEmpty_iff] at he
      rw [he] at this; simp at this
    · refine closure_closed nb P hP N hN f _ (nodup_append_newNbrs hS) ?_ ?_
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hPS x hx
        · obtain ⟨⟨z, hz, hxz⟩, -⟩ := mem_newNbrs.1 hx
          exact hP z x (hPS z hz) hxz
      · have : 0 < (newNbrs nb S).length := by
          rw [List.isEmpty_iff] at he
          exact List.length_pos_of_ne_nil he
        rw [List.length_append]; omega

omit [DecidableEq α] in
/-- A duplicate-free list injecting into a finite type has length at most its cardinality. -/
lemma length_le_of_injOn {β : Type*} [Fintype β] (code : α → β) {T : List α} (hT : T.Nodup)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, code x = code y → x = y) : T.length ≤ Fintype.card β := by
  have h := (hT.map_on hinj).length_le_card
  rwa [List.length_map] at h

end KDescWeak
