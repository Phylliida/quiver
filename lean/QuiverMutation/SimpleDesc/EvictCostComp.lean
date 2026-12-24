import QuiverMutation.SimpleDesc.EvictCostData

/-!
# LEVICT costs: the component of the entrant by breadth-first search

`bfs` explores the resident-neighbour arrays from `x`: a pop of `u` costs `2 len u + 2` (scan of its array, membership
tests), so the component `C` costs `Σ_{u∈C} (2 len u + 2)` (`bfs_cost`). `bfs_comp`: the visited set is PHASE's
`Phase.comp c.G A x` and the visiting order is a duplicate-free list of it.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **Breadth-first search** over the arrays: queue `q`, visited set `V`, visiting order `out`. -/
def bfs (D : Dat n) : ℕ → List (Fin n) → Finset (Fin n) → List (Fin n) → Costed (Finset (Fin n) × List (Fin n))
  | 0, _, V, out => pure (V, out)
  | _ + 1, [], V, out => pure (V, out)
  | f + 1, u :: q, V, out => do
    tick (2 * D.len u + 2)
    bfs D f (q ++ (D.rl u).filter (fun w => decide (w ∉ V))) (V ∪ ((D.rl u).filter (fun w => decide (w ∉ V))).toFinset)
      (out ++ (D.rl u).filter (fun w => decide (w ∉ V)))

/-- BFS invariant. -/
structure BI' (c : Ctx n) (A : Finset (Fin n)) (x : Fin n) (q : List (Fin n)) (V : Finset (Fin n))
    (out : List (Fin n)) : Prop where
  sub : V ⊆ Phase.comp c.G A x
  xV : x ∈ V
  outnd : out.Nodup
  outV : out.toFinset = V
  qV : ∀ u ∈ q, u ∈ V
  qnd : q.Nodup
  closed : ∀ u ∈ V, u ∉ q → ∀ w ∈ A, w ≠ u → c.G u w ≠ 0 → w ∈ V

lemma bfs_spec {c : Ctx n} {A : Finset (Fin n)} {D : Dat n} (hpk : PK c A D) {x : Fin n} (hx : x ∈ A) :
    ∀ (f : ℕ) (q : List (Fin n)) (V : Finset (Fin n)) (out : List (Fin n)), BI' c A x q V out →
      q.length + 2 * (n - V.card) < f →
      (bfs D f q V out).val.1 = Phase.comp c.G A x ∧ (bfs D f q V out).val.2.Nodup ∧
        (bfs D f q V out).val.2.toFinset = Phase.comp c.G A x
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, [], V, out, hI, _ => by
    simp only [bfs, val_pure]
    have hVc : V = Phase.comp c.G A x := by
      refine Finset.Subset.antisymm hI.sub fun l hl => ?_
      have hp := Phase.mem_comp_path (G := c.G) (A := A) c.gsym hl
      suffices ∀ b : Phase.comp c.G A x, Relation.ReflTransGen (fun a b : Phase.comp c.G A x => c.G a b ≠ 0)
          ⟨x, Phase.self_mem_comp c.G A x⟩ b → b.1 ∈ V from this ⟨l, hl⟩ hp
      intro b hb
      induction hb with
      | refl => exact hI.xV
      | tail _ hab ih =>
        rename_i a b' _
        by_cases hba : b'.1 = a.1
        · rw [hba]; exact ih
        · exact hI.closed a.1 ih (by simp) b'.1 (Phase.comp_subset c.G A hx b'.2) hba hab
    exact ⟨hVc, hI.outnd, hI.outV.trans hVc⟩
  | f + 1, u :: q, V, out, hI, hf => by
    simp only [bfs, val_bind, val_tick]
    set new := (D.rl u).filter (fun w => decide (w ∉ V)) with hnew
    have hnewnd : new.Nodup := (rl_nodup hpk u).filter _
    have hmemnew : ∀ w, w ∈ new ↔ (w ∈ A ∧ w ≠ u ∧ c.G u w ≠ 0) ∧ w ∉ V := fun w => by
      simp [hnew, mem_rl hpk]
    have huV := hI.qV u (List.mem_cons_self ..)
    have hqnd := List.nodup_cons.1 hI.qnd
    have hdisj : ∀ w ∈ new, w ∉ V := fun w hw => ((hmemnew w).1 hw).2
    have hcard : (V ∪ new.toFinset).card = V.card + new.length := by
      rw [card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro a ha hb; exact hdisj a (List.mem_toFinset.1 hb) ha),
        List.toFinset_card_of_nodup hnewnd]
    have hVle : (V ∪ new.toFinset).card ≤ n := (card_le_univ _).trans (by simp)
    refine bfs_spec hpk hx f _ _ _ ⟨?_, mem_union_left _ hI.xV, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · intro w hw
      rcases mem_union.1 hw with h | h
      · exact hI.sub h
      · obtain ⟨⟨hwA, -, hG⟩, -⟩ := (hmemnew w).1 (List.mem_toFinset.1 h)
        exact Phase.comp_closed c.G A (hI.sub huV) hwA (by rwa [c.gsym])
    · exact List.Nodup.append hI.outnd hnewnd (fun a ha hb => hdisj a hb (hI.outV ▸ List.mem_toFinset.2 ha))
    · rw [List.toFinset_append, hI.outV]
    · intro w hw
      rcases List.mem_append.1 hw with h | h
      · exact mem_union_left _ (hI.qV w (List.mem_cons_of_mem _ h))
      · exact mem_union_right _ (List.mem_toFinset.2 h)
    · exact List.Nodup.append hqnd.2 hnewnd (fun a ha hb => hdisj a hb (hI.qV a (List.mem_cons_of_mem _ ha)))
    · intro v hv hvq w hwA hwv hG
      rcases mem_union.1 hv with hv | hv
      · by_cases hvu : v = u
        · subst hvu
          by_cases hwV : w ∈ V
          · exact mem_union_left _ hwV
          · exact mem_union_right _ (List.mem_toFinset.2 ((hmemnew w).2 ⟨⟨hwA, hwv, hG⟩, hwV⟩))
        · have : v ∉ u :: q := by
            simp only [List.mem_cons, not_or]
            exact ⟨hvu, fun h => hvq (List.mem_append_left _ h)⟩
          exact mem_union_left _ (hI.closed v hv this w hwA hwv hG)
      · exact absurd (List.mem_append_right _ (List.mem_toFinset.1 hv)) hvq
    · simp only [List.length_append, List.length_cons] at hf ⊢
      omega

/-- **The component by BFS.** -/
theorem bfs_comp {c : Ctx n} {A : Finset (Fin n)} {D : Dat n} (hpk : PK c A D) {x : Fin n} (hx : x ∈ A) :
    (bfs D (2 * n + 1) [x] {x} [x]).val.1 = Phase.comp c.G A x ∧ (bfs D (2 * n + 1) [x] {x} [x]).val.2.Nodup ∧
      (bfs D (2 * n + 1) [x] {x} [x]).val.2.toFinset = Phase.comp c.G A x := by
  refine bfs_spec hpk hx _ _ _ _ ⟨by simpa using Phase.self_mem_comp c.G A x, mem_singleton_self x, by simp, by simp,
    by simp, by simp, fun u hu huq => by simp at hu huq; exact absurd hu huq⟩ ?_
  have := x.isLt
  simp only [List.length_singleton, card_singleton]; omega

lemma bfs_mono (D : Dat n) : ∀ (f : ℕ) (q : List (Fin n)) (V : Finset (Fin n)) (out : List (Fin n)),
    V ⊆ (bfs D f q V out).val.1
  | 0, _, _, _ => by simp [bfs]
  | f + 1, [], _, _ => by simp [bfs]
  | f + 1, u :: q, V, out => by
    simp only [bfs, val_bind, val_tick]
    exact subset_union_left.trans (bfs_mono D f _ _ _)

/-- **Cost of the BFS**: `Σ` over the queue and the newly visited labels of `2 len u + 2`. -/
lemma bfs_cost (D : Dat n) (hnd : ∀ u, (D.rl u).Nodup) : ∀ (f : ℕ) (q : List (Fin n)) (V : Finset (Fin n))
    (out : List (Fin n)),
    (bfs D f q V out).cost ≤ (q.map fun u => 2 * D.len u + 2).sum +
      ∑ u ∈ (bfs D f q V out).val.1 \ V, (2 * D.len u + 2)
  | 0, _, _, _ => by simp [bfs]
  | f + 1, [], _, _ => by simp [bfs]
  | f + 1, u :: q, V, out => by
    simp only [bfs, val_bind, val_tick, cost_bind, cost_tick, List.map_cons, List.sum_cons]
    set new := (D.rl u).filter (fun w => decide (w ∉ V)) with hnew
    have ih := bfs_cost D hnd f (q ++ new) (V ∪ new.toFinset) (out ++ new)
    have hmono := bfs_mono D f (q ++ new) (V ∪ new.toFinset) (out ++ new)
    set Vf := (bfs D f (q ++ new) (V ∪ new.toFinset) (out ++ new)).val.1
    have hndn : new.Nodup := (hnd u).filter _
    have hdisj : ∀ w ∈ new, w ∉ V := fun w hw => by simpa [hnew] using (List.mem_filter.1 hw).2
    have hsplit : ∑ w ∈ Vf \ V, (2 * D.len w + 2) =
        ∑ w ∈ new.toFinset, (2 * D.len w + 2) + ∑ w ∈ Vf \ (V ∪ new.toFinset), (2 * D.len w + 2) := by
      have e : Vf \ V = new.toFinset ∪ (Vf \ (V ∪ new.toFinset)) := by
        ext w; constructor
        · intro hw; rw [mem_sdiff] at hw
          by_cases hwn : w ∈ new.toFinset
          · exact mem_union_left _ hwn
          · exact mem_union_right _ (mem_sdiff.2 ⟨hw.1, by simp only [mem_union, not_or]; exact ⟨hw.2, hwn⟩⟩)
        · intro hw; rcases mem_union.1 hw with h | h
          · exact mem_sdiff.2 ⟨hmono (mem_union_right _ h), hdisj w (List.mem_toFinset.1 h)⟩
          · exact mem_sdiff.2 ⟨(mem_sdiff.1 h).1, fun h' => (mem_sdiff.1 h).2 (mem_union_left _ h')⟩
      rw [e, sum_union (by
        rw [Finset.disjoint_left]; intro a ha hb; exact (mem_sdiff.1 hb).2 (mem_union_right _ ha))]
    rw [hsplit, List.sum_toFinset _ hndn]
    simp only [List.map_append, List.sum_append] at ih
    omega

end QuiverMutation.SimpleDesc.Evict
