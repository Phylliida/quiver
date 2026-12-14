import QuiverMutation.BooneDeg.CRule

/-!
# BOONEDEG, part A2: computing in the base group `F(ℤᵈ) ⋊ ℤᵈ`

* `BElt d = List (Vec d × Bool) × Vec d` (a label word, not necessarily reduced, and a translation) with
  `BElt.ev : BElt d → Base d`; `mulB`, `invB`, `isOneB` (`ev_mulB`, `ev_invB`, `ev_eq_one_iff`).
* Coordinate images: `memB E x ↔ ev x ∈ E.toEmb.hom.range` (`mem_range_iff_memB`) and the transfer map
  `phiB E₁ E₂` with `ev (phiB E₁ E₂ x) = E₂.hom g` when `ev x = E₁.hom g`.
* Free groups: `mem_closure_iff_labels` (membership in `⟨of S⟩` is read off the reduced word),
  `reduce_append_split`, `labels_of_mem_mul` (a reduced word in `⟨S⟩⟨P⟩` whose last letter is not in `P` has
  all labels in `S`).
* `labSub S` (labels in `S`, translation `0`) and the canonical splitting `x = (pre, 0) · (suf, v)`
  (`splitB`) used by the membership test for the marked subgroup.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach Multiplicative FreeGroup

variable {d : ℕ}

/-! ### Free-group lemmas -/

section FG

variable {α : Type} [DecidableEq α]

theorem mem_labels_of_red {L : List (α × Bool)} {S : Set α} (h : ∀ pb ∈ L, pb.1 ∈ S) :
    ∀ pb ∈ reduce L, pb.1 ∈ S :=
  fun pb hpb => h pb ((reduce.red).sublist.subset hpb)

theorem mk_mem_closure {S : Set α} : ∀ {L : List (α × Bool)}, (∀ pb ∈ L, pb.1 ∈ S) →
    mk L ∈ Subgroup.closure (FreeGroup.of '' S)
  | [], _ => by rw [← one_eq_mk]; exact one_mem _
  | (a, b) :: L, h => by
    have h1 : mk [(a, b)] ∈ Subgroup.closure (FreeGroup.of '' S) := by
      have ha : FreeGroup.of a ∈ Subgroup.closure (FreeGroup.of '' S) :=
        Subgroup.subset_closure ⟨a, h (a, b) (by simp), rfl⟩
      cases b
      · rw [show mk [(a, false)] = (FreeGroup.of a)⁻¹ from rfl]; exact inv_mem ha
      · exact ha
    rw [show (a, b) :: L = [(a, b)] ++ L from rfl, ← mul_mk]
    exact mul_mem h1 (mk_mem_closure fun pb hpb => h pb (by simp [hpb]))

/-- **Membership in a free factor** is read off the reduced word. -/
theorem mem_closure_iff_labels (S : Set α) (x : FreeGroup α) :
    x ∈ Subgroup.closure (FreeGroup.of '' S) ↔ ∀ pb ∈ x.toWord, pb.1 ∈ S := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      simp [toWord_of, ha]
    | one => simp
    | mul y z _ _ hy hz =>
      rw [toWord_mul]
      exact mem_labels_of_red fun pb hpb => (List.mem_append.1 hpb).elim (hy pb) (hz pb)
    | inv y _ hy =>
      rw [toWord_inv]
      intro pb hpb
      simp only [invRev, List.mem_reverse, List.mem_map] at hpb
      obtain ⟨c, hc, rfl⟩ := hpb
      exact hy c hc
  · intro h
    rw [← mk_toWord (x := x)]
    exact mk_mem_closure h

theorem invRev_cons' (a : α × Bool) (L : List (α × Bool)) :
    invRev (a :: L) = invRev L ++ [(a.1, !a.2)] := by
  simp [invRev]

/-- **Cancellation at the junction** of two reduced words. -/
theorem reduce_append_split : ∀ (A B : List (α × Bool)), IsReduced A → IsReduced B →
    ∃ A₁ C B₁, A = A₁ ++ C ∧ B = invRev C ++ B₁ ∧ reduce (A ++ B) = A₁ ++ B₁
  | [], B, _, hB => ⟨[], [], B, rfl, by simp [invRev], by simpa using hB.reduce_eq⟩
  | a :: A', B, hA, hB => by
    have hA' : IsReduced A' := hA.infix ⟨[a], [], by simp⟩
    obtain ⟨A₁', C', B₁', rfl, rfl, hr⟩ := reduce_append_split A' B hA' hB
    rw [List.cons_append, reduce.cons, hr]
    rcases A₁' with _ | ⟨a', A₁''⟩
    · rcases B₁' with _ | ⟨b, B₁''⟩
      · exact ⟨[a], C', [], rfl, by simp, rfl⟩
      · simp only [List.nil_append]
        split_ifs with hc
        · refine ⟨[], a :: C', B₁'', rfl, ?_, rfl⟩
          rw [invRev_cons', List.append_assoc]
          congr 1
          obtain ⟨b1, b2⟩ := b
          obtain ⟨h1, h2⟩ := hc
          simp only at h1 h2
          subst h1
          rw [h2, Bool.not_not]; rfl
        · exact ⟨[a], C', b :: B₁'', rfl, rfl, rfl⟩
    · simp only [List.cons_append]
      have hcc : (a.1 = a'.1 → a.2 = a'.2) :=
        (isReduced_cons_cons.1 (by simpa only [List.cons_append] using hA)).1
      rw [if_neg (fun h => by have := hcc h.1; rw [h.2] at this; cases a'.2 <;> simp at this)]
      exact ⟨a :: a' :: A₁'', C', B₁', rfl, rfl, rfl⟩

/-- A reduced word in `⟨S⟩⟨P⟩` whose last letter is not in `P` has all its labels in `S`. -/
theorem labels_of_mem_mul {S P : Set α} {W : List (α × Bool)} (hW : IsReduced W)
    (hlast : ∀ pb ∈ W.getLast?, pb.1 ∉ P) {s p : FreeGroup α}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) (hp : p ∈ Subgroup.closure (FreeGroup.of '' P))
    (he : mk W = s * p) : ∀ pb ∈ W, pb.1 ∈ S := by
  have hs' := (mem_closure_iff_labels S s).1 hs
  have hp' := (mem_closure_iff_labels P p).1 hp
  obtain ⟨A₁, C, B₁, hA, hB, hr⟩ := reduce_append_split _ _ (isReduced_toWord (x := s))
    (isReduced_toWord (x := p))
  have hW' : W = A₁ ++ B₁ := by
    rw [← hr, ← toWord_mul, ← he, toWord_mk, hW.reduce_eq]
  rcases B₁.eq_nil_or_concat with hB1 | ⟨B₀, b, hb⟩
  · intro pb hpb
    rw [hW', hB1, List.append_nil] at hpb
    exact hs' pb (by rw [hA]; exact List.mem_append_left _ hpb)
  · exfalso
    have hlb : W.getLast? = some b := by rw [hW', hb]; simp
    refine hlast b (by rw [hlb]; rfl) (hp' b ?_)
    rw [hB, hb]; simp

end FG

/-! ### Base elements as data -/

/-- Data of a base element. -/
abbrev BElt (d : ℕ) := List (Vec d × Bool) × Vec d

/-- The base element of the data. -/
def BElt.ev (x : BElt d) : Base d := ⟨FreeGroup.mk x.1, ofAdd x.2⟩

/-- Shift all labels by `-v`. -/
def shiftL (v : Vec d) (L : List (Vec d × Bool)) : List (Vec d × Bool) := L.map fun pb => (pb.1 - v, pb.2)

theorem shift_mk (v : Vec d) (L : List (Vec d × Bool)) : shift (ofAdd v) (mk L) = mk (shiftL v L) := by
  simp [shift, FreeGroup.freeGroupCongr_apply, map.mk, shiftL]

def mulB (x y : BElt d) : BElt d := (x.1 ++ shiftL x.2 y.1, x.2 + y.2)

def invB (x : BElt d) : BElt d := (shiftL (-x.2) (invRev x.1), -x.2)

def oneB : BElt d := ([], 0)

theorem ev_mulB (x y : BElt d) : (mulB x y).ev = x.ev * y.ev := by
  apply SemidirectProduct.ext
  · simp [BElt.ev, mulB, ← mul_mk, shift_mk]
  · simp [BElt.ev, mulB, ofAdd_add]

theorem shift_symm_mk (v : Vec d) (L : List (Vec d × Bool)) :
    (shift (ofAdd v)).symm (mk L) = mk (shiftL (-v) L) := by
  rw [MulEquiv.symm_apply_eq, shift_mk]
  congr 1
  simp only [shiftL, List.map_map]
  conv_lhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro pb _
  simp

theorem ev_invB (x : BElt d) : (invB x).ev = x.ev⁻¹ := by
  apply SemidirectProduct.ext
  · simp [BElt.ev, invB, inv_mk, shift_symm_mk]
  · simp [BElt.ev, invB]

theorem ev_oneB : (oneB : BElt d).ev = 1 := by
  apply SemidirectProduct.ext <;> rfl

/-- Test for the identity. -/
def isOneB (x : BElt d) : Prop := reduce x.1 = [] ∧ x.2 = 0

theorem ev_eq_one_iff (x : BElt d) : x.ev = 1 ↔ isOneB x := by
  constructor
  · intro h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    simp only [BElt.ev, SemidirectProduct.one_left, SemidirectProduct.one_right] at h1 h2
    refine ⟨?_, by simpa using h2⟩
    rw [← toWord_mk, h1, toWord_one]
  · rintro ⟨h1, h2⟩
    apply SemidirectProduct.ext
    · show mk x.1 = 1
      rw [← toWord_eq_nil_iff, toWord_mk, h1]
    · simp [BElt.ev, h2]

/-! ### Coordinate images -/

variable {r : ℕ}

/-- `x` lies in the image of the coordinate embedding `E` (as a subgroup of the base group). -/
def memB (E : CEmb r d) (x : BElt d) : Prop :=
  E.lin (E.preL x.2) = x.2 ∧ ∀ pb ∈ reduce x.1, E.toEmb.point (E.pre pb.1) = pb.1

theorem toWord_map_labels (f : Vec r → Vec d) (u : FreeGroup (Vec r)) :
    ∀ pb ∈ (map f u).toWord, pb.1 ∈ Set.range f := by
  have : map f u ∈ Subgroup.closure (FreeGroup.of '' Set.range f) := by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of p => exact Subgroup.subset_closure ⟨f p, ⟨p, rfl⟩, by simp⟩
    | inv_of p ih => rw [_root_.map_inv]; exact inv_mem ih
    | mul u v hu hv => rw [_root_.map_mul]; exact mul_mem hu hv
  exact (mem_closure_iff_labels _ _).1 this

theorem mem_range_iff_memB (E : CEmb r d) (x : BElt d) : x.ev ∈ E.toEmb.hom.range ↔ memB E x := by
  constructor
  · rintro ⟨g, hg⟩
    have h1 := congrArg SemidirectProduct.left hg
    have h2 := congrArg SemidirectProduct.right hg
    simp only [Embedding.hom, SemidirectProduct.map_left, SemidirectProduct.map_right, BElt.ev] at h1 h2
    refine ⟨?_, ?_⟩
    · have h3 : x.2 = E.lin (toAdd g.right) := by
        have := congrArg toAdd h2
        simp only [toAdd_ofAdd] at this
        rw [← this]; rfl
      rw [h3, CEmb.preL_lin]
    · intro pb hpb
      rw [← toWord_mk, ← h1] at hpb
      exact (E.mem_range_iff _).1 (toWord_map_labels _ _ pb hpb)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨mk ((reduce x.1).map fun pb => (E.pre pb.1, pb.2)), ofAdd (E.preL x.2)⟩, ?_⟩
    apply SemidirectProduct.ext
    · simp only [Embedding.hom, SemidirectProduct.map_left, BElt.ev, map.mk, List.map_map]
      rw [← reduce.self (L := x.1)]
      congr 1
      conv_rhs => rw [← List.map_id (reduce x.1)]
      apply List.map_congr_left
      intro pb hpb
      simp [h2 pb hpb]
    · simp [Embedding.hom, BElt.ev, CEmb.linear_eq, h1]

/-- Transfer along `E₂ ∘ E₁⁻¹`. -/
def phiB (E₁ E₂ : CEmb r d) (x : BElt d) : BElt d :=
  (x.1.map fun pb => (E₂.toEmb.point (E₁.pre pb.1), pb.2), E₂.lin (E₁.preL x.2))

theorem ev_phiB (E₁ E₂ : CEmb r d) {x : BElt d} {g : Base r} (h : x.ev = E₁.toEmb.hom g) :
    (phiB E₁ E₂ x).ev = E₂.toEmb.hom g := by
  have h1 := congrArg SemidirectProduct.left h
  have h2 := congrArg SemidirectProduct.right h
  simp only [Embedding.hom, SemidirectProduct.map_left, SemidirectProduct.map_right, BElt.ev] at h1 h2
  apply SemidirectProduct.ext
  · simp only [Embedding.hom, SemidirectProduct.map_left, BElt.ev, phiB]
    have : mk (x.1.map fun pb => (E₂.toEmb.point (E₁.pre pb.1), pb.2)) =
        map (E₂.toEmb.point ∘ E₁.pre) (mk x.1) := by rw [map.mk]; rfl
    rw [this, h1, map.comp]
    have hc : (E₂.toEmb.point ∘ E₁.pre) ∘ E₁.toEmb.point = E₂.toEmb.point := by
      funext p; simp [CEmb.pre_point]
    rw [hc]
  · simp only [Embedding.hom, SemidirectProduct.map_right, BElt.ev, phiB]
    have h3 : x.2 = E₁.lin (toAdd g.right) := by
      have := congrArg toAdd h2
      simp only [toAdd_ofAdd] at this
      rw [this]; rfl
    rw [h3, CEmb.preL_lin]
    rfl

/-! ### Label subgroups -/

/-- The subgroup of base elements with labels in `S` and translation `0`. -/
def labSub (S : Set (Vec d)) : Subgroup (Base d) :=
  (Subgroup.closure (FreeGroup.of '' S)).map SemidirectProduct.inl

theorem mem_labSub_iff (S : Set (Vec d)) (g : Base d) :
    g ∈ labSub S ↔ g.right = 1 ∧ g.left ∈ Subgroup.closure (FreeGroup.of '' S) := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨rfl, hw⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g.left, h2, SemidirectProduct.ext rfl h1.symm⟩

theorem ev_mem_labSub_iff (S : Set (Vec d)) (x : BElt d) :
    x.ev ∈ labSub S ↔ x.2 = 0 ∧ ∀ pb ∈ reduce x.1, pb.1 ∈ S := by
  rw [mem_labSub_iff, mem_closure_iff_labels]
  simp [BElt.ev, toWord_mk]

end BooneDeg
