import QuiverMutation.FPSTDec.Trop

/-!
# Simultaneous mutation at pairwise non-adjacent vertices

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E'.

For a duplicate-free list `ks` of pairwise non-adjacent vertices (`B k k' = 0`), the tropical map of the mutation
sequence `ks` is the simultaneous update (`tropSeq_batch`): mutated coordinates are negated, every other coordinate
`v` gains `Σ_{k ∈ ks} ([x_k]₊[b_kv]₊ - [-x_k]₊[-b_kv]₊)`.
-/

namespace QuiverMutation.FPSTDec

open Matrix QuiverMutation

variable {n : ℕ}

/-- The simultaneous update. -/
def batchMap (B : Mat n) (ks : List (Fin n)) (x : Fin n → ℤ) : Fin n → ℤ := fun v =>
  if v ∈ ks then -x v
  else x v + (ks.map fun k => pos (x k) * pos (B k v) - pos (-x k) * pos (-B k v)).sum

lemma mutate_row_eq {B : Mat n} (hB : IsSkew B) {k k' : Fin n} (hkk' : k' ≠ k) (h0 : B k' k = 0) (v : Fin n) :
    mutate k B k' v = B k' v := by
  by_cases hv : v = k
  · subst hv; simp [mutate, h0]
  · simp [mutate, hkk', hv, h0, pos]

theorem tropSeq_batch {B : Mat n} (hB : IsSkew B) :
    ∀ (ks : List (Fin n)), ks.Nodup → (∀ k ∈ ks, ∀ k' ∈ ks, B k k' = 0) →
      ∀ x, tropSeq B ks x = batchMap B ks x
  | [], _, _, x => by funext v; simp [batchMap]
  | k :: ks, hnd, h0, x => by
    have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
    have hB1 : IsSkew (mutate k B) := mutate_isSkew hB
    have hrow : ∀ k' ∈ ks, ∀ v, mutate k B k' v = B k' v := fun k' hk' v =>
      mutate_row_eq hB (fun h => hk (by rw [← h]; exact hk')) (h0 k' (List.mem_cons_of_mem _ hk') k (List.mem_cons_self)) v
    have h0' : ∀ a ∈ ks, ∀ b ∈ ks, mutate k B a b = 0 := fun a ha b hb => by
      rw [hrow a ha b]; exact h0 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [tropSeq_cons, tropSeq_batch hB1 ks hnd' h0' (trop B k x)]
    -- `trop B k x` agrees with `x` on `ks`
    have hx : ∀ k' ∈ ks, trop B k x k' = x k' := by
      intro k' hk'
      have hne : k' ≠ k := fun h => hk (h ▸ hk')
      have hb : B k k' = 0 := h0 k (List.mem_cons_self) k' (List.mem_cons_of_mem _ hk')
      simp [trop, hne, hb, pos]
    funext v
    have hmap : (ks.map fun k' => pos (trop B k x k') * pos (mutate k B k' v) -
        pos (-trop B k x k') * pos (-mutate k B k' v)) =
        ks.map fun k' => pos (x k') * pos (B k' v) - pos (-x k') * pos (-B k' v) :=
      List.map_congr_left fun k' hk' => by rw [hx k' hk', hrow k' hk' v]
    simp only [batchMap, hmap, List.mem_cons, List.map_cons, List.sum_cons]
    by_cases hvk : v = k
    · subst hvk
      have hz : (ks.map fun k' => pos (x k') * pos (B k' v) - pos (-x k') * pos (-B k' v)).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hy
        rw [h0 k' (List.mem_cons_of_mem _ hk') v (List.mem_cons_self)]; simp [pos]
      simp [hk, hz, trop]
    · by_cases hvs : v ∈ ks
      · simp [hvs, hx v hvs]
      · simp only [hvk, hvs, or_self, if_false]
        simp only [trop, if_neg hvk]
        ring

end QuiverMutation.FPSTDec
