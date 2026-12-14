import QuiverMutation.DyadicDecide.Winding

/-!
# The BFS of `winding_order` / `chordless_cycle_basis` (DYAD3)

`bfs_tree`: for connected `B`, the BFS from `0` gives a spanning tree: `par 0 = none`, every `v ≠ 0` has a parent
`p` joined to `v`, and `depthF v = depthF p + 1`; `depthF 0 = 0`.
Invariants of `bfsLoop`: `order` is nodup with head `0` and equals `seen`; parents come earlier in `order`;
`queue = order.drop t`; the neighbours of the `t` popped vertices are seen. Fuel `n` suffices since
`t + fuel = n ≥ |order|`.
-/

namespace QuiverMutation.Dyadic.Wind

variable {m : ℕ} {B : Mat (m + 1)}

/-- One inner step of `visit`. -/
def vstep (B : Mat (m + 1)) (x : Fin (m + 1)) (st : BState (m + 1)) (y : Fin (m + 1)) : BState (m + 1) :=
  if B x y ≠ 0 ∧ y ∉ st.seen then
    ⟨insert y st.seen, Function.update st.par y (some x), st.queue ++ [y], st.order ++ [y]⟩
  else st

lemma visit_eq (x : Fin (m + 1)) (st : BState (m + 1)) :
    visit B x st = (List.finRange (m + 1)).foldl (vstep B x) st := rfl

/-- The invariants that do not mention the queue. -/
structure Core (B : Mat (m + 1)) (st : BState (m + 1)) : Prop where
  nodup : st.order.Nodup
  seen_iff : ∀ v, v ∈ st.seen ↔ v ∈ st.order
  head : ∃ L, st.order = 0 :: L
  par_none : ∀ v, v ∉ st.seen → st.par v = none
  par_root : st.par 0 = none
  par_some : ∀ v ∈ st.order, v ≠ 0 → ∃ p, st.par v = some p ∧ B p v ≠ 0 ∧
    ∃ A C, st.order = A ++ v :: C ∧ p ∈ A

lemma vstep_spec {x : Fin (m + 1)} {st : BState (m + 1)} (hc : Core B st) (hx : x ∈ st.order)
    (y : Fin (m + 1)) : Core B (vstep B x st y) ∧ (∃ E, (vstep B x st y).order = st.order ++ E ∧
      (vstep B x st y).queue = st.queue ++ E) ∧ st.seen ⊆ (vstep B x st y).seen ∧
      (B x y ≠ 0 → y ∈ (vstep B x st y).seen) := by
  unfold vstep
  split_ifs with h
  · obtain ⟨hxy, hy⟩ := h
    have hy' : y ∉ st.order := fun h => hy ((hc.seen_iff y).2 h)
    have hy0 : y ≠ 0 := by
      rintro rfl; obtain ⟨L, hL⟩ := hc.head; exact hy' (by rw [hL]; exact List.mem_cons_self ..)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨[y], rfl, rfl⟩, Finset.subset_insert _ _, fun _ => Finset.mem_insert_self _ _⟩
    · exact List.nodup_append.2 ⟨hc.nodup, List.nodup_singleton _, by
        intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hy' ha⟩
    · intro v
      simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, hc.seen_iff]
      tauto
    · obtain ⟨L, hL⟩ := hc.head; exact ⟨L ++ [y], by simp [hL]⟩
    · intro v hv
      simp only [Finset.mem_insert, not_or] at hv
      simp only [Function.update_of_ne hv.1]; exact hc.par_none v hv.2
    · simp only [Function.update_of_ne hy0.symm]; exact hc.par_root
    · intro v hv hv0
      rcases List.mem_append.1 hv with hv | hv
      · have hvy : v ≠ y := fun e => hy' (e ▸ hv)
        obtain ⟨p, hp, hpv, A, C, hAC, hpA⟩ := hc.par_some v hv hv0
        exact ⟨p, by simp only [Function.update_of_ne hvy]; exact hp, hpv, A, C ++ [y], by simp [hAC], hpA⟩
      · rw [List.mem_singleton] at hv; subst hv
        exact ⟨x, by simp, hxy, st.order, [], by simp, hx⟩
  · refine ⟨hc, ⟨[], by simp, by simp⟩, subset_rfl, fun hxy => ?_⟩
    push Not at h
    exact h hxy

lemma fold_vstep {x : Fin (m + 1)} : ∀ (Ys : List (Fin (m + 1))) (st : BState (m + 1)), Core B st →
    x ∈ st.order → Core B (Ys.foldl (vstep B x) st) ∧ (∃ E, (Ys.foldl (vstep B x) st).order = st.order ++ E ∧
      (Ys.foldl (vstep B x) st).queue = st.queue ++ E) ∧ st.seen ⊆ (Ys.foldl (vstep B x) st).seen ∧
      ∀ y ∈ Ys, B x y ≠ 0 → y ∈ (Ys.foldl (vstep B x) st).seen
  | [], st, hc, _ => ⟨hc, ⟨[], by simp, by simp⟩, subset_rfl, by simp⟩
  | y :: Ys, st, hc, hx => by
    obtain ⟨hc1, ⟨E1, ho1, hq1⟩, hs1, hy1⟩ := vstep_spec hc hx y
    have hx1 : x ∈ (vstep B x st y).order := by rw [ho1]; exact List.mem_append_left _ hx
    obtain ⟨hc2, ⟨E2, ho2, hq2⟩, hs2, hy2⟩ := fold_vstep Ys _ hc1 hx1
    refine ⟨hc2, ⟨E1 ++ E2, by simp [ho2, ho1], by simp [hq2, hq1]⟩, hs1.trans hs2, fun z hz hxz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hs2 (hy1 hxz)
    · exact hy2 z hz hxz

/-- The loop invariant with `t` popped vertices. -/
def BInv (B : Mat (m + 1)) (t : ℕ) (st : BState (m + 1)) : Prop :=
  Core B st ∧ st.queue = st.order.drop t ∧ ∀ x ∈ st.order.take t, ∀ y, B x y ≠ 0 → y ∈ st.seen

lemma pop_spec {t : ℕ} {st : BState (m + 1)} (h : BInv B t st) {x : Fin (m + 1)} {q : List (Fin (m + 1))}
    (hq : st.queue = x :: q) : BInv B (t + 1) (visit B x { st with queue := q }) := by
  obtain ⟨hc, hqd, hcl⟩ := h
  rw [hq] at hqd
  have ht : t < st.order.length := by
    by_contra h'; push Not at h'; rw [List.drop_eq_nil_of_le h'] at hqd; simp at hqd
  have hxt : st.order[t] = x := by
    rw [List.drop_eq_getElem_cons ht] at hqd; exact (List.cons.inj hqd).1.symm
  have hq' : q = st.order.drop (t + 1) := by
    rw [List.drop_eq_getElem_cons ht] at hqd; exact (List.cons.inj hqd).2
  have hx : x ∈ st.order := hxt ▸ List.getElem_mem ht
  obtain ⟨hc2, ⟨E, ho, hqq⟩, hs, hy⟩ := fold_vstep (B := B) (List.finRange (m + 1)) { st with queue := q }
    ⟨hc.nodup, hc.seen_iff, hc.head, hc.par_none, hc.par_root, hc.par_some⟩ hx
  dsimp only at ho hqq hs
  rw [visit_eq]
  refine ⟨hc2, ?_, ?_⟩
  · rw [hqq, ho]; simp only [hq']; rw [List.drop_append_of_le_length (by omega)]
  · rw [ho, List.take_append_of_le_length (by omega), List.take_add_one, List.getElem?_eq_getElem ht, hxt]
    intro z hz y hzy
    rcases List.mem_append.1 hz with hz | hz
    · exact hs (hcl z hz y hzy)
    · simp only [Option.toList_some, List.mem_singleton] at hz
      subst hz
      exact hy y (List.mem_finRange y) hzy

lemma bfsLoop_spec : ∀ (f t : ℕ) (st : BState (m + 1)), BInv B t st → m + 1 ≤ t + f →
    ∃ t', BInv B t' (bfsLoop B f st) ∧ (bfsLoop B f st).queue = []
  | 0, t, st, h, hf => by
    refine ⟨t, h, ?_⟩
    have hl := h.1.nodup.length_le_card
    simp only [Fintype.card_fin] at hl
    show st.queue = []
    rw [h.2.1, List.drop_eq_nil_of_le (by omega)]
  | f + 1, t, st, h, hf => by
    unfold bfsLoop
    split
    · exact ⟨t, h, by assumption⟩
    · rename_i x q hq
      exact bfsLoop_spec f (t + 1) _ (pop_spec h hq) (by omega)

/-- **The BFS tree** (as used by `chordless_cycle_basis` and `winding_order`). -/
theorem bfs_spec (hconn : IsConnected B) : (bfs B).order.Nodup ∧ (∃ L, (bfs B).order = 0 :: L) ∧
    (bfs B).par 0 = none ∧ ∀ v, v ≠ 0 → ∃ p, (bfs B).par v = some p ∧ B p v ≠ 0 ∧
      ∃ A C, (bfs B).order = A ++ v :: C ∧ p ∈ A := by
  have h0 : BInv B 0 ⟨{0}, fun _ => none, [0], [0]⟩ := by
    refine ⟨⟨by simp, by simp, ⟨[], rfl⟩, fun v _ => rfl, rfl, ?_⟩, by simp, by simp⟩
    intro v hv hv0; simp at hv; exact absurd hv hv0
  obtain ⟨t, ⟨hc, hqd, hcl⟩, hq⟩ := bfsLoop_spec (B := B) (m + 1) 0 _ h0 (by omega)
  change (bfs B).queue = [] at hq
  change Core B (bfs B) at hc
  change (bfs B).queue = (bfs B).order.drop t at hqd
  change ∀ x ∈ (bfs B).order.take t, ∀ y, B x y ≠ 0 → y ∈ (bfs B).seen at hcl
  have hlen : (bfs B).order.length ≤ t := by
    rw [hq, eq_comm, List.drop_eq_nil_iff] at hqd; exact hqd
  rw [List.take_of_length_le hlen] at hcl
  have hall : ∀ v, v ∈ (bfs B).order := by
    intro v
    have := hconn 0 v
    induction this with
    | refl => obtain ⟨L, hL⟩ := hc.head; rw [hL]; exact List.mem_cons_self ..
    | tail _ hab ih => exact (hc.seen_iff _).1 (hcl _ ih _ hab)
  exact ⟨hc.nodup, hc.head, hc.par_root, fun v hv0 => hc.par_some v (hall v) hv0⟩

/-! ### Depths -/

/-- The step of `depthF`. -/
def dstep {n : ℕ} (par : Fin n → Option (Fin n)) (d : Fin n → ℕ) (v : Fin n) : Fin n → ℕ :=
  match par v with
  | some p => Function.update d v (d p + 1)
  | none => d

lemma depthF_eq {n : ℕ} (st : BState n) : depthF st = st.order.tail.foldl (dstep st.par) (fun _ => 0) := rfl

lemma fold_dstep_notMem {n : ℕ} (par : Fin n → Option (Fin n)) :
    ∀ (L : List (Fin n)) (d : Fin n → ℕ) (u : Fin n), u ∉ L → (L.foldl (dstep par) d) u = d u
  | [], _, _, _ => rfl
  | v :: L, d, u, hu => by
    rw [List.foldl_cons, fold_dstep_notMem par L _ u (fun h => hu (List.mem_cons_of_mem _ h))]
    have huv : u ≠ v := fun e => hu (e ▸ List.mem_cons_self ..)
    unfold dstep
    cases par v with
    | some p => exact Function.update_of_ne huv _ _
    | none => rfl

lemma fold_dstep_at {n : ℕ} (par : Fin n → Option (Fin n)) {A C : List (Fin n)} {v p : Fin n}
    (hnd : (A ++ v :: C).Nodup) (hp : par v = some p) (hpC : p ∉ v :: C) (d : Fin n → ℕ) :
    ((A ++ v :: C).foldl (dstep par) d) v = ((A ++ v :: C).foldl (dstep par) d) p + 1 := by
  have hvC : v ∉ C := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hpv : p ≠ v := fun e => hpC (e ▸ List.mem_cons_self ..)
  rw [List.foldl_append, List.foldl_cons, fold_dstep_notMem par C _ v hvC,
    fold_dstep_notMem par C _ p (fun h => hpC (List.mem_cons_of_mem _ h))]
  unfold dstep
  rw [hp]
  simp [Function.update_of_ne hpv]

/-- **Depths of the BFS tree.** -/
theorem depth_spec (hconn : IsConnected B) : depthF (bfs B) 0 = 0 ∧
    ∀ v p, (bfs B).par v = some p → B p v ≠ 0 ∧ depthF (bfs B) v = depthF (bfs B) p + 1 := by
  obtain ⟨hnd, ⟨L, hL⟩, h0, hpar⟩ := bfs_spec hconn
  have hL0 : (0 : Fin (m + 1)) ∉ L := by rw [hL] at hnd; exact (List.nodup_cons.1 hnd).1
  refine ⟨by rw [depthF_eq, hL, List.tail_cons, fold_dstep_notMem _ L _ 0 hL0], fun v p hvp => ?_⟩
  have hv0 : v ≠ 0 := by rintro rfl; rw [h0] at hvp; exact absurd hvp (by simp)
  obtain ⟨p', hp', hpv, A, C, hAC, hpA⟩ := hpar v hv0
  rw [hvp, Option.some.injEq] at hp'
  subst hp'
  refine ⟨hpv, ?_⟩
  have hpC : p ∉ v :: C := by
    rw [hAC] at hnd
    exact fun h => (List.nodup_append.1 hnd).2.2 _ hpA _ h rfl
  cases A with
  | nil => exact absurd hpA (by simp)
  | cons a A' =>
    rw [hL] at hAC
    simp only [List.cons_append, List.cons.injEq] at hAC
    obtain ⟨-, hLe⟩ := hAC
    rw [depthF_eq, hL, List.tail_cons, hLe]
    rw [hL, hLe] at hnd
    exact fold_dstep_at _ (List.nodup_cons.1 hnd).2 hvp hpC _

end QuiverMutation.Dyadic.Wind
