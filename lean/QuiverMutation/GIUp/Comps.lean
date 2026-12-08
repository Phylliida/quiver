import QuiverMutation.GIUp.HME
import QuiverMutation.DecideTop

/-!
# Mutation equivalence componentwise

For skew `B`, the component of `r` is `Comp.closure B r`, the least closed vertex set containing `r`
(`mem_closure_iff`). Closed sets do not change under mutation, so neither do components (`closure_mutateSeq`);
relabelling transports them (`mem_closure_relabel`). The *roots* of `B` are the least vertices of the components
(`roots`, a computable list), and `blk B r` is the block of the component of `r`.

**`mutEquiv_iff_listMatch`**: `B ~ B'` iff the list of blocks of `B'` can be permuted so that it is elementwise
`HME`-related to the list of blocks of `B` (as lists of roots). Directions: a mutation equivalence maps components
to components (`match_of_mutEquiv`); conversely the blockwise mutation sequences concatenate and the blockwise
bijections glue to one relabelling (`mutEquiv_of_match`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix

variable {n : ℕ}

/-! ### Components as least closed sets -/

lemma closure_min {B : Mat n} {S : Finset (Fin n)} (hS : Comp.Closed B S) {r : Fin n} (hr : r ∈ S) :
    Comp.closure B r ⊆ S := by
  have : ∀ k, (Comp.stepS B)^[k] {r} ⊆ S := by
    intro k
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ih hy
      · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
        by_contra hyS
        exact hxy (hS x y ⟨fun _ => hyS, fun _ => ih hx⟩)
  exact this n

lemma mem_closure_iff {B : Mat n} (hB : IsSkew B) {r y : Fin n} :
    y ∈ Comp.closure B r ↔ ∀ S, Comp.Closed B S → r ∈ S → y ∈ S :=
  ⟨fun hy _ hS hr => closure_min hS hr hy,
    fun h => h _ (Comp.closed_closure hB r) (Comp.mem_closure_self B r)⟩

lemma closed_mutate_iff {B : Mat n} {S : Finset (Fin n)} (k : Fin n) :
    Comp.Closed (mutate k B) S ↔ Comp.Closed B S :=
  ⟨fun h => by simpa using Comp.closed_mutate h k, fun h => Comp.closed_mutate h k⟩

lemma closure_mutate {B : Mat n} (hB : IsSkew B) (k : Fin n) (r : Fin n) :
    Comp.closure (mutate k B) r = Comp.closure B r := by
  ext y
  rw [mem_closure_iff (mutate_isSkew hB), mem_closure_iff hB]
  simp only [closed_mutate_iff]

lemma closure_mutateSeq {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) (r : Fin n) :
    Comp.closure (mutateSeq ks B) r = Comp.closure B r := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [mutateSeq_cons, ih (mutate_isSkew hB), closure_mutate hB]

lemma closed_relabel_iff {B : Mat n} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Comp.Closed (relabel π B) S ↔ Comp.Closed B (S.map π.toEmbedding) := by
  constructor
  · intro h x y hxy
    have := h (π.symm x) (π.symm y) (by simpa [Finset.mem_map_equiv] using hxy)
    simpa using this
  · intro h x y hxy
    exact h (π x) (π y) (by simpa [Finset.mem_map_equiv] using hxy)

lemma mem_closure_relabel {B : Mat n} (hB : IsSkew B) (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ Comp.closure (relabel π B) x ↔ π y ∈ Comp.closure B (π x) := by
  rw [mem_closure_iff (isSkew_relabel hB π), mem_closure_iff hB]
  constructor
  · intro h T hT hx
    have hT' : Comp.Closed (relabel π B) (T.map π.symm.toEmbedding) := by
      rw [closed_relabel_iff]; simpa [Finset.map_map] using hT
    have := h _ hT' (by simpa [Finset.mem_map_equiv] using hx)
    simpa [Finset.mem_map_equiv] using this
  · intro h S hS hx
    have := h _ ((closed_relabel_iff π S).1 hS) (by simpa [Finset.mem_map_equiv] using hx)
    simpa [Finset.mem_map_equiv] using this

lemma mem_closure_symm {B : Mat n} (hB : IsSkew B) {x y : Fin n} (h : y ∈ Comp.closure B x) :
    x ∈ Comp.closure B y := by
  rw [mem_closure_iff hB]
  intro S hS hy
  by_contra hx
  have := closure_min (Comp.closed_compl hS) (Finset.mem_compl.2 hx) h
  exact Finset.mem_compl.1 this hy

lemma closure_eq_of_mem {B : Mat n} (hB : IsSkew B) {x y : Fin n} (h : y ∈ Comp.closure B x) :
    Comp.closure B y = Comp.closure B x :=
  Finset.Subset.antisymm (closure_min (Comp.closed_closure hB x) h)
    (closure_min (Comp.closed_closure hB y) (mem_closure_symm hB h))

/-! ### Roots and blocks -/

/-- `r` is the least vertex of its component. -/
def isRootB (B : Mat n) (r : Fin n) : Bool := decide (∀ x ∈ Comp.closure B r, r ≤ x)

/-- **The roots**: one vertex per component, in increasing order. -/
def roots (B : Mat n) : List (Fin n) := (List.finRange n).filter (isRootB B)

/-- **The block of the component of `r`.** -/
def blk (B : Mat n) (r : Fin n) : Σ m, Mat m := ⟨_, Comp.subM B (Comp.closure B r)⟩

lemma mem_roots {B : Mat n} {r : Fin n} : r ∈ roots B ↔ ∀ x ∈ Comp.closure B r, r ≤ x := by
  simp [roots, isRootB]

lemma roots_nodup (B : Mat n) : (roots B).Nodup := (List.nodup_finRange n).filter _

/-- The root of the component of `x` (for proofs). -/
def rootOf (B : Mat n) (x : Fin n) : Fin n := (Comp.closure B x).min' ⟨x, Comp.mem_closure_self B x⟩

lemma rootOf_mem (B : Mat n) (x : Fin n) : rootOf B x ∈ Comp.closure B x := Finset.min'_mem _ _

lemma closure_rootOf {B : Mat n} (hB : IsSkew B) (x : Fin n) :
    Comp.closure B (rootOf B x) = Comp.closure B x := closure_eq_of_mem hB (rootOf_mem B x)

lemma mem_closure_rootOf {B : Mat n} (hB : IsSkew B) (x : Fin n) : x ∈ Comp.closure B (rootOf B x) := by
  rw [closure_rootOf hB]; exact Comp.mem_closure_self B x

lemma rootOf_mem_roots {B : Mat n} (hB : IsSkew B) (x : Fin n) : rootOf B x ∈ roots B := by
  rw [mem_roots, closure_rootOf hB]
  intro y hy; exact Finset.min'_le _ _ hy

lemma rootOf_eq {B : Mat n} (hB : IsSkew B) {r x : Fin n} (hr : r ∈ roots B) (hx : x ∈ Comp.closure B r) :
    rootOf B x = r := by
  have hc : Comp.closure B x = Comp.closure B r := closure_eq_of_mem hB hx
  unfold rootOf
  simp only [hc]
  exact le_antisymm (Finset.min'_le _ _ (Comp.mem_closure_self B r))
    (Finset.le_min' _ _ _ fun y hy => mem_roots.1 hr y hy)

lemma roots_eq {B : Mat n} {r s : Fin n} (hr : r ∈ roots B) (hs : s ∈ roots B)
    (h : Comp.closure B r = Comp.closure B s) : r = s :=
  le_antisymm (mem_roots.1 hr s (h ▸ Comp.mem_closure_self B s))
    (mem_roots.1 hs r (h ▸ Comp.mem_closure_self B r))

lemma eq_of_mem_closure_roots {B : Mat n} (hB : IsSkew B) {r s x : Fin n} (hr : r ∈ roots B)
    (hs : s ∈ roots B) (hxr : x ∈ Comp.closure B r) (hxs : x ∈ Comp.closure B s) : r = s :=
  (rootOf_eq hB hr hxr).symm.trans (rootOf_eq hB hs hxs)

/-! ### Matchings of components -/

/-- A bijection between the roots of `B` and of `B'` matching `HME`-related blocks. -/
structure MatchF (B B' : Mat n) (f : Fin n → Fin n) : Prop where
  maps : ∀ r ∈ roots B, f r ∈ roots B'
  inj : ∀ r ∈ roots B, ∀ s ∈ roots B, f r = f s → r = s
  surj : ∀ r' ∈ roots B', ∃ r ∈ roots B, f r = r'
  rel : ∀ r ∈ roots B, HME (blk B r) (blk B' (f r))

/-- The bijection `Fin |C| ≃ Fin |C'|` induced by a permutation mapping `C` onto `C'`. -/
noncomputable def embE (C : Finset (Fin n)) : Fin (Comp.vlist C).length ≃ {x // x ∈ C} :=
  Equiv.ofBijective (fun a => ⟨Comp.emb C a, Comp.emb_mem C a⟩)
    ⟨fun a b h => Comp.emb_injective C (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by obtain ⟨a, ha⟩ := Comp.exists_emb hx; exact ⟨a, Subtype.ext ha⟩⟩

lemma exists_embEquiv {C C' : Finset (Fin n)} (π : Equiv.Perm (Fin n)) (h : ∀ x, x ∈ C ↔ π x ∈ C') :
    ∃ e : Fin (Comp.vlist C).length ≃ Fin (Comp.vlist C').length, ∀ a, Comp.emb C' (e a) = π (Comp.emb C a) := by
  refine ⟨(embE C).trans ((π.subtypeEquiv h).trans (embE C').symm), fun a => ?_⟩
  have : Comp.emb C' (((embE C).trans ((π.subtypeEquiv h).trans (embE C').symm)) a) =
      ((embE C') (((embE C).trans ((π.subtypeEquiv h).trans (embE C').symm)) a)).val := rfl
  rw [this]
  simp [embE, Equiv.subtypeEquiv]

/-- **A mutation equivalence matches the components.** -/
theorem match_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') (h : MutEquiv B B') :
    ∃ f, MatchF B B' f := by
  obtain ⟨ks, π, hks⟩ := h
  have key : ∀ x y, y ∈ Comp.closure B x ↔ π y ∈ Comp.closure B' (π x) := by
    intro x y
    rw [← closure_mutateSeq hB ks, hks, mem_closure_relabel hB']
  refine ⟨fun r => rootOf B' (π r), ⟨fun r _ => rootOf_mem_roots hB' _, ?_, ?_, ?_⟩⟩
  · intro r hr s hs hrs
    have h1 : Comp.closure B' (π r) = Comp.closure B' (π s) := by
      rw [← closure_rootOf hB' (π r), hrs, closure_rootOf hB']
    have h2 : s ∈ Comp.closure B r := (key r s).2 (h1 ▸ Comp.mem_closure_self B' (π s))
    exact roots_eq hr hs (closure_eq_of_mem hB h2).symm
  · intro r' hr'
    refine ⟨rootOf B (π.symm r'), rootOf_mem_roots hB _, ?_⟩
    apply rootOf_eq hB' hr'
    have := (key (π.symm r') (rootOf B (π.symm r'))).1 (rootOf_mem B _)
    simpa using this
  · intro r hr
    have hC : ∀ x, x ∈ Comp.closure B r ↔ π x ∈ Comp.closure B' (rootOf B' (π r)) := by
      intro x; rw [closure_rootOf hB']; exact key r x
    obtain ⟨e, he⟩ := exists_embEquiv π hC
    refine ⟨e, Comp.projL (Comp.closure B r) ks, ?_⟩
    show mutateSeq (Comp.projL (Comp.closure B r) ks) (Comp.subM B (Comp.closure B r)) =
      reidx e (Comp.subM B' (Comp.closure B' (rootOf B' (π r))))
    rw [← Comp.subM_mutateSeq (Comp.closed_closure hB r) ks, hks]
    ext a b
    simp only [Comp.subM, relabel_apply, reidx_apply, he]

/-- Splitting a concatenation along a nodup list of keys. -/
lemma flatMap_single {α β : Type} [DecidableEq α] (G : α → List β) {r : α} :
    ∀ (l : List α), l.Nodup → r ∈ l → (∀ r' ∈ l, r' ≠ r → G r' = []) → l.flatMap G = G r := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a l ih =>
    intro hnd hr hG
    rw [List.flatMap_cons]
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases har : a = r
    · subst har
      have : l.flatMap G = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro b hb
        exact hG b (List.mem_cons_of_mem _ hb) (fun e => ha (e ▸ hb))
      rw [this, List.append_nil]
    · rw [hG a (List.mem_cons_self) har, List.nil_append]
      exact ih hnd' ((List.mem_cons.1 hr).resolve_left (Ne.symm har))
        (fun r' hr' => hG r' (List.mem_cons_of_mem _ hr'))

lemma projL_out {C : Finset (Fin n)} : ∀ (l : List (Fin n)), (∀ k ∈ l, k ∉ C) → Comp.projL C l = [] := by
  intro l hl
  unfold Comp.projL
  rw [List.filterMap_eq_nil_iff]
  intro k hk
  exact Comp.idx_none (hl k hk)

/-- **Matched components give a mutation equivalence.** -/
theorem mutEquiv_of_match {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') {f : Fin n → Fin n}
    (hf : MatchF B B' f) : MutEquiv B B' := by
  classical
  -- blockwise data, as global lists and maps
  have hdata : ∀ r ∈ roots B, ∃ (L : List (Fin n)) (g : Fin n → Fin n),
      (∀ k ∈ L, k ∈ Comp.closure B r) ∧
      (∀ a, g (Comp.emb (Comp.closure B r) a) ∈ Comp.closure B' (f r)) ∧
      (∀ a b, g (Comp.emb (Comp.closure B r) a) = g (Comp.emb (Comp.closure B r) b) → a = b) ∧
      ∀ a b, mutateSeq (Comp.projL (Comp.closure B r) L) (Comp.subM B (Comp.closure B r)) a b =
        B' (g (Comp.emb (Comp.closure B r) a)) (g (Comp.emb (Comp.closure B r) b)) := by
    intro r hr
    obtain ⟨e, ks, he⟩ := hf.rel r hr
    set C := Comp.closure B r
    set C' := Comp.closure B' (f r)
    refine ⟨ks.map (Comp.emb C), fun x => match Comp.idx C x with
      | some a => Comp.emb C' (e a) | none => x, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hk; exact Comp.emb_mem C a
    · intro a; simp only [Comp.idx_emb]; exact Comp.emb_mem C' (e a)
    · intro a b hab
      simp only [Comp.idx_emb] at hab
      exact e.injective (Comp.emb_injective C' hab)
    · intro a b
      have he' : mutateSeq ks (Comp.subM B C) = reidx e (Comp.subM B' C') := he
      simp only [Comp.idx_emb, Comp.projL_map_emb]
      exact congrFun (congrFun he' a) b
  choose! L g hL hgC hginj hgval using hdata
  set R := rootOf B
  set π0 : Fin n → Fin n := fun x => g (R x) x with hπ0
  -- every vertex is `emb` of its component
  have hemb : ∀ x, ∃ a, Comp.emb (Comp.closure B (R x)) a = x :=
    fun x => Comp.exists_emb (mem_closure_rootOf hB x)
  have hRr : ∀ x, R x ∈ roots B := fun x => rootOf_mem_roots hB x
  have hπC : ∀ x, π0 x ∈ Comp.closure B' (f (R x)) := by
    intro x; obtain ⟨a, ha⟩ := hemb x
    have := hgC (R x) (hRr x) a
    rw [ha] at this; exact this
  have hginj' : ∀ r ∈ roots B, ∀ x ∈ Comp.closure B r, ∀ y ∈ Comp.closure B r, g r x = g r y → x = y := by
    intro r hr x hx y hy h
    obtain ⟨a, rfl⟩ := Comp.exists_emb hx
    obtain ⟨b, rfl⟩ := Comp.exists_emb hy
    rw [hginj r hr a b h]
  have hinj : Function.Injective π0 := by
    intro x y hxy
    have hfr : f (R x) = f (R y) := by
      apply roots_eq (hf.maps _ (hRr x)) (hf.maps _ (hRr y))
      rw [← closure_eq_of_mem hB' (hπC x), ← closure_eq_of_mem hB' (hπC y), hxy]
    have hr : R x = R y := hf.inj _ (hRr x) _ (hRr y) hfr
    have hxy' : g (R y) x = g (R y) y := by
      have : g (R x) x = g (R y) y := hxy
      rwa [hr] at this
    have hx : x ∈ Comp.closure B (R y) := hr ▸ mem_closure_rootOf hB x
    exact hginj' _ (hRr y) x hx y (mem_closure_rootOf hB y) hxy'
  set π : Equiv.Perm (Fin n) := Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp hinj)
  have hπ : ∀ x, π x = π0 x := fun x => rfl
  -- the global sequence
  set ks := (roots B).flatMap L
  have hproj : ∀ r ∈ roots B, Comp.projL (Comp.closure B r) ks = Comp.projL (Comp.closure B r) (L r) := by
    intro r hr
    unfold ks Comp.projL
    rw [List.filterMap_flatMap]
    refine flatMap_single _ _ (roots_nodup B) hr fun r' hr' hne => ?_
    apply List.filterMap_eq_nil_iff.2
    intro k hk
    apply Comp.idx_none
    intro hkr
    exact hne (eq_of_mem_closure_roots hB hr' hr (hL r' hr' k hk) hkr)
  refine ⟨ks, π, ?_⟩
  ext x y
  rw [relabel_apply, hπ, hπ]
  have hr := hRr x
  have hxC : x ∈ Comp.closure B (R x) := mem_closure_rootOf hB x
  by_cases hyC : y ∈ Comp.closure B (R x)
  · obtain ⟨a, ha⟩ := Comp.exists_emb hxC
    obtain ⟨b, hb⟩ := Comp.exists_emb hyC
    have hRy : R y = R x := rootOf_eq hB hr hyC
    have h1 : mutateSeq ks B x y = Comp.subM (mutateSeq ks B) (Comp.closure B (R x)) a b := by
      simp only [Comp.subM, ha, hb]
    rw [h1, Comp.subM_mutateSeq (Comp.closed_closure hB (R x)), hproj (R x) hr, hgval (R x) hr a b, ha, hb]
    simp only [hπ0]
    rw [hRy]
  · have h0 : mutateSeq ks B x y = 0 :=
      Comp.closed_mutateSeq (Comp.closed_closure hB (R x)) ks x y ⟨fun _ => hyC, fun _ => hxC⟩
    rw [h0]
    have hRy : R y ≠ R x := by
      intro e; exact hyC (e ▸ mem_closure_rootOf hB y)
    have hfne : f (R y) ≠ f (R x) := fun e => hRy (hf.inj _ (hRr y) _ hr e)
    have hyC' : π0 y ∉ Comp.closure B' (f (R x)) := by
      intro hin
      exact hfne (eq_of_mem_closure_roots hB' (hf.maps _ (hRr y)) (hf.maps _ hr) (hπC y) hin)
    exact (Comp.closed_closure hB' (f (R x)) (π0 x) (π0 y) ⟨fun _ => hyC', fun _ => hπC x⟩).symm

/-! ### List form -/

lemma exists_fun_of_forall₂ {α β : Type} [DecidableEq α] (S : α → β → Prop) (g0 : α → β) :
    ∀ {L : List α} {l : List β}, L.Nodup → List.Forall₂ S L l →
      ∃ f : α → β, (∀ a ∈ L, S a (f a)) ∧ L.map f = l := by
  intro L l hnd h
  induction h with
  | nil => exact ⟨g0, by simp, rfl⟩
  | @cons a b L l hab _ ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨f, hf1, hf2⟩ := ih hnd'
    refine ⟨Function.update f a b, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hab
      · rw [Function.update_of_ne (fun e : x = a => ha (e ▸ hx))]; exact hf1 x hx
    · rw [List.map_cons, Function.update_self]
      congr 1
      rw [← hf2]
      exact List.map_congr_left fun x hx => Function.update_of_ne (fun e : x = a => ha (e ▸ hx)) _ _

/-- **Mutation equivalence, componentwise** (list form). -/
theorem mutEquiv_iff_listMatch {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') :
    MutEquiv B B' ↔ ∃ l : List (Fin n), l.Perm (roots B') ∧
      List.Forall₂ (fun r r' => HME (blk B r) (blk B' r')) (roots B) l := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := match_of_mutEquiv hB hB' h
    refine ⟨(roots B).map f, ?_, ?_⟩
    · have hnd : ((roots B).map f).Nodup :=
        (roots_nodup B).map_on fun r hr s hs e => hf.inj r hr s hs e
      refine (List.perm_ext_iff_of_nodup hnd (roots_nodup B')).2 fun r' => ?_
      constructor
      · intro h; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h; exact hf.maps r hr
      · intro h; obtain ⟨r, hr, rfl⟩ := hf.surj r' h; exact List.mem_map_of_mem hr
    · rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact hf.rel
  · rintro ⟨l, hperm, h2⟩
    obtain ⟨f, hf1, hf2⟩ := exists_fun_of_forall₂ _ id (roots_nodup B) h2
    have hnd : ((roots B).map f).Nodup := by rw [hf2]; exact hperm.nodup_iff.2 (roots_nodup B')
    have hmem : ∀ x, x ∈ (roots B).map f ↔ x ∈ roots B' := fun x => by rw [hf2]; exact hperm.mem_iff
    refine mutEquiv_of_match hB hB' (f := f) ⟨fun r hr => (hmem _).1 (List.mem_map_of_mem hr), ?_, ?_, hf1⟩
    · intro r hr s hs e
      exact List.inj_on_of_nodup_map hnd hr hs e
    · intro r' hr'
      obtain ⟨r, hr, e⟩ := List.mem_map.1 ((hmem r').2 hr')
      exact ⟨r, hr, e⟩

end GIUp

end QuiverMutation
