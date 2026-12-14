import QuiverMutation.BooneDeg.MarkedAR

/-!
# BOONEDEG, part A7: deciding membership in the marked subgroup, given the goal component

For a reduced tower multi-word `(x, F)` (data), `markPass cr x F = (cond, labels)` walks left to right: at
each letter `s^b` it splits the current base element as `x = (pre, 0) · (suf, v)` with `suf` the longest
suffix of the reduced label word lying in the affine image of the associated subgroup `A(s, ¬b)`, records the
condition `v ∈ lattice` and the labels of `pre`, and pushes `(suf, v)` through `s^b`.

**`markPass_iff`**: the value lies in `marked` iff `cond` holds and all recorded labels lie in the goal
component. The labels depend on `x, F` only (no oracle), so this is a truth-table condition.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach FreeGroup Multiplicative

variable {d : ℕ}

/-! ### Canonical splitting -/

section Split

variable {r : ℕ} (E : CEmb r d)

/-- `p` lies in the affine image of `E`. -/
def inP (p : Vec d) : Bool := decide (E.toEmb.point (E.pre p) = p)

theorem inP_iff (p : Vec d) : inP E p = true ↔ p ∈ Set.range E.toEmb.point := by
  rw [inP, decide_eq_true_eq, E.mem_range_iff]

/-- The longest suffix with labels in the image. -/
def sufOf (R : List (Vec d × Bool)) : List (Vec d × Bool) :=
  (R.reverse.takeWhile fun pb => inP E pb.1).reverse

/-- The rest. -/
def preOf (R : List (Vec d × Bool)) : List (Vec d × Bool) :=
  (R.reverse.dropWhile fun pb => inP E pb.1).reverse

theorem preOf_append_sufOf (R : List (Vec d × Bool)) : preOf E R ++ sufOf E R = R := by
  rw [preOf, sufOf, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem sufOf_labels (R : List (Vec d × Bool)) : ∀ pb ∈ sufOf E R, pb.1 ∈ Set.range E.toEmb.point := by
  intro pb hpb
  rw [sufOf, List.mem_reverse] at hpb
  exact (inP_iff E _).1 (List.mem_takeWhile_imp (p := fun pb : Vec d × Bool => inP E pb.1) hpb)

theorem head_dropWhile {α : Type} (p : α → Bool) : ∀ (l : List α), ∀ a ∈ (l.dropWhile p).head?, p a = false
  | [], a, ha => by simp at ha
  | b :: l, a, ha => by
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at ha; exact head_dropWhile p l a ha
    · rw [List.dropWhile_cons_of_neg hb] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha; simpa using hb

theorem preOf_last (R : List (Vec d × Bool)) :
    ∀ pb ∈ (preOf E R).getLast?, pb.1 ∉ Set.range E.toEmb.point := by
  intro pb hpb hmem
  rw [preOf, List.getLast?_reverse] at hpb
  have := head_dropWhile (fun pb : Vec d × Bool => inP E pb.1) _ pb hpb
  simp only at this
  rw [(inP_iff E _).2 hmem] at this
  cases this

end Split

theorem ev_congr {L L' : List (Vec d × Bool)} (h : mk L = mk L') (v : Vec d) :
    BElt.ev (L, v) = BElt.ev (L', v) := by
  simp only [BElt.ev, h]

theorem shiftL_zero (L : List (Vec d × Bool)) : shiftL 0 L = L := by
  simp [shiftL]

theorem ev_split {r : ℕ} (E : CEmb r d) (x : BElt d) :
    x.ev = BElt.ev (preOf E (reduce x.1), 0) * BElt.ev (sufOf E (reduce x.1), x.2) := by
  rw [← ev_mulB, mulB]
  simp only [shiftL_zero, zero_add, preOf_append_sufOf]
  exact ev_congr reduce.self.symm x.2

theorem map_mem_closure {α β : Type} (f : α → β) (u : FreeGroup α) :
    map f u ∈ Subgroup.closure (FreeGroup.of '' Set.range f) := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of p => exact Subgroup.subset_closure ⟨f p, ⟨p, rfl⟩, by simp⟩
  | inv_of p ih => rw [_root_.map_inv]; exact inv_mem ih
  | mul u v hu hv => rw [_root_.map_mul]; exact mul_mem hu hv

theorem valT_nilE {G : Type} [Group G] (E : Tower G) (x : G) : valT E x [] = E.emb x := by simp [valT]

theorem valT_consE {G : Type} [Group G] (E : Tower G) (x : G) (i : ℕ) (b : Bool) (g : G)
    (rest : List (ℕ × Bool × G)) : valT E x ((i, b, g) :: rest) = E.emb x * sgn E i b * valT E g rest := by
  simp [valT, mul_assoc]

/-! ### The pass -/

variable (cr : List (CRule d))

/-- The membership pass on the forward list of a reduced multi-word. -/
def markPass : BElt d → List (ℕ × Bool × BElt d) → Bool × List (Vec d)
  | x, [] => (decide (x.2 = 0), (reduce x.1).map Prod.fst)
  | x, (i, b, g) :: rest =>
    (decide ((embA cr i (!b)).lin ((embA cr i (!b)).preL x.2) = x.2) &&
        (markPass (mulB (pinchB cr i (!b) (sufOf (embA cr i (!b)) (reduce x.1), x.2)) g) rest).1,
      (preOf (embA cr i (!b)) (reduce x.1)).map Prod.fst ++
        (markPass (mulB (pinchB cr i (!b) (sufOf (embA cr i (!b)) (reduce x.1), x.2)) g) rest).2)

variable (goal : Vec d)

local notation "rsC" => cr.map CRule.toRule
local notation "SC" => compS (cr.map CRule.toRule) goal

theorem goodC : Good (dsOf cr) (labSub SC) := good_labSub _ goal

theorem markedC : marked rsC goal = (TW cr).closure (labSub SC) := marked_eq _ goal

theorem pre_mem_B {r : ℕ} (E : CEmb r d) (x : BElt d) (hS : ∀ p ∈ (preOf E (reduce x.1)).map Prod.fst, p ∈ SC) :
    BElt.ev (preOf E (reduce x.1), 0) ∈ labSub SC := by
  rw [ev_mem_labSub_iff]
  refine ⟨rfl, mem_labels_of_red fun pb hpb => hS _ (List.mem_map_of_mem hpb)⟩

theorem suf_mem {r : ℕ} (E : CEmb r d) (x : BElt d) (hc : E.lin (E.preL x.2) = x.2) :
    memB E (sufOf E (reduce x.1), x.2) :=
  ⟨hc, fun pb hpb => (E.mem_range_iff _).1 (mem_labels_of_red (sufOf_labels E _) pb hpb)⟩

/-- The value identity behind one step of the pass. -/
theorem valT_step (x : BElt d) {i : ℕ} (hi : i < cr.length) (b : Bool) (g : BElt d)
    (rest : List (ℕ × Bool × BElt d))
    (hc : (embA cr i (!b)).lin ((embA cr i (!b)).preL x.2) = x.2) :
    valT (TW cr) x.ev (((i, b, g) :: rest).map evE) =
      (TW cr).emb (BElt.ev (preOf (embA cr i (!b)) (reduce x.1), 0)) * sgn (TW cr) i b *
        valT (TW cr) (mulB (pinchB cr i (!b) (sufOf (embA cr i (!b)) (reduce x.1), x.2)) g).ev (rest.map evE) := by
  set E := embA cr i (!b)
  set a : BElt d := (sufOf E (reduce x.1), x.2)
  have hpv := pinch_val cr hi (suf_mem E x hc)
  rw [Bool.not_not] at hpv
  have hsplit := ev_split E x
  simp only [List.map_cons, evE]
  rw [valT_consE, hsplit, _root_.map_mul]
  simp only [valT, ev_mulB, _root_.map_mul]
  have hs : sgn (TW cr) i (!b) = (sgn (TW cr) i b)⁻¹ := by cases b <;> simp [sgn]
  rw [show (TW cr).emb (pinchB cr i (!b) a).ev =
      sgn (TW cr) i (!b) * (TW cr).emb a.ev * sgn (TW cr) i b from hpv.symm, hs]
  group
  rfl

/-- **Membership in the marked subgroup.** -/
theorem markPass_iff : ∀ (x : BElt d) (F : List (ℕ × Bool × BElt d)), RedT (dsOf cr) (F.map evE) →
    (valT (TW cr) x.ev (F.map evE) ∈ marked rsC goal ↔
      (markPass cr x F).1 = true ∧ ∀ p ∈ (markPass cr x F).2, p ∈ SC)
  | x, [], _ => by
    have htg := tower_good (dsOf cr) (labSub SC) (goodC cr goal) x.ev
    rw [markedC, List.map_nil, valT_nilE]
    refine htg.trans ?_
    rw [ev_mem_labSub_iff]
    simp only [markPass, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨fun h p hp => by
      obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hp; exact h pb hpb,
      fun h pb hpb => h _ (List.mem_map_of_mem hpb)⟩
  | x, (i, b, g) :: rest, hF => by
    have hi : i < cr.length := by simpa [evE] using hF.2 _ List.mem_cons_self
    have hrest : RedT (dsOf cr) (rest.map evE) :=
      ⟨(List.isChain_cons.1 hF.1).2, fun e he => hF.2 e (List.mem_cons_of_mem _ he)⟩
    set E := embA cr i (!b)
    set x' := mulB (pinchB cr i (!b) (sufOf E (reduce x.1), x.2)) g
    have ih := markPass_iff x' rest hrest
    simp only [markPass, Bool.and_eq_true, decide_eq_true_eq, List.mem_append]
    constructor
    · intro hm
      -- the junction lemma
      have hm' : valT (tower (Base d) (dsOf cr)) x.ev ((i, b, g.ev) :: rest.map evE) ∈
          (tower (Base d) (dsOf cr)).closure (labSub SC) := by
        rw [← TW_eq, ← markedC]; simpa [evE] using hm
      obtain ⟨c, hcA, hcB⟩ := junction (dsOf cr) (labSub SC) (goodC cr goal) (by simpa [evE] using hF) hm'
      rw [Asub_eq cr hi] at hcA
      obtain ⟨w, rfl⟩ := hcA
      rw [mem_labSub_iff] at hcB
      obtain ⟨hr, hl⟩ := hcB
      -- the lattice condition
      have hneg : ∀ a, E.lin (-a) = -E.lin a := fun a => E.linHom.map_neg a
      have hv : x.2 = E.lin (-(toAdd w.right)) := by
        have h' : ofAdd x.2 * ofAdd (E.lin (toAdd w.right)) = 1 := hr
        rw [← ofAdd_add, ofAdd_eq_one] at h'
        rw [hneg]; exact eq_neg_of_add_eq_zero_left h'
      have hc : E.lin (E.preL x.2) = x.2 := (E.mem_lin_range_iff _).1 ⟨_, hv.symm⟩
      -- the labels of `pre`
      have hpre : ∀ pb ∈ preOf E (reduce x.1), pb.1 ∈ SC := by
        have hRred : FreeGroup.IsReduced (reduce x.1) := FreeGroup.IsReduced.of_reduce_eq reduce.idem
        have hpred : FreeGroup.IsReduced (preOf E (reduce x.1)) :=
          hRred.infix ⟨[], sufOf E (reduce x.1), by rw [List.nil_append, preOf_append_sufOf]⟩
        set cL := shift (ofAdd x.2) (map E.toEmb.point w.left)
        have hcL : cL ∈ Subgroup.closure (FreeGroup.of '' Set.range E.toEmb.point) := by
          have hfg : (⇑(Equiv.subRight (toAdd (ofAdd x.2))) ∘ E.toEmb.point) =
              fun q => E.toEmb.point (q - (-(toAdd w.right))) := by
            funext q
            simp only [Function.comp_apply, Equiv.subRight_apply, toAdd_ofAdd, CEmb.point_eq, hv]
            rw [sub_neg_eq_add, E.lin_add, hneg]
            abel
          have : cL = map (fun q => E.toEmb.point (q - (-(toAdd w.right)))) w.left := by
            simp only [cL, shift, MonoidHom.coe_mk, OneHom.coe_mk, freeGroupCongr_apply, map.comp]
            rw [hfg]
          rw [this]
          exact Subgroup.closure_mono (Set.image_mono (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩))
            (map_mem_closure _ _)
        have hsuf : mk (sufOf E (reduce x.1)) ∈ Subgroup.closure (FreeGroup.of '' Set.range E.toEmb.point) :=
          mk_mem_closure (sufOf_labels E _)
        refine labels_of_mem_mul hpred (preOf_last E _) hl (mul_mem (inv_mem hcL) (inv_mem hsuf)) ?_
        have hl' : (x.ev * E.toEmb.hom w).left = mk x.1 * cL := rfl
        have hR : mk x.1 = mk (preOf E (reduce x.1)) * mk (sufOf E (reduce x.1)) := by
          rw [mul_mk, preOf_append_sufOf, reduce.self]
        rw [hl', hR]
        group
      -- the rest
      have hrestm : valT (TW cr) x'.ev (rest.map evE) ∈ marked rsC goal := by
        have hpreB := pre_mem_B cr goal E x (fun p hp => by
          obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hp; exact hpre pb hpb)
        have hstep := valT_step cr x hi b g rest hc
        rw [hstep] at hm
        have hlet := letter_mem_marked rsC goal ⟨i, by simpa using hi⟩
        have hletter : sgn (TW cr) i b ∈ marked rsC goal := by
          unfold sgn; split_ifs
          · exact hlet
          · exact inv_mem hlet
        have hpB : (TW cr).emb (BElt.ev (preOf E (reduce x.1), 0)) ∈ marked rsC goal := by
          rw [markedC]; exact Subgroup.subset_closure (Or.inl ⟨_, hpreB, rfl⟩)
        exact (Subgroup.mul_mem_cancel_left _ (mul_mem hpB hletter)).1 hm
      obtain ⟨h1, h2⟩ := (ih).1 hrestm
      refine ⟨⟨hc, h1⟩, ?_⟩
      rintro p (hp | hp)
      · obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hp; exact hpre pb hpb
      · exact h2 p hp
    · rintro ⟨⟨hc, h1⟩, h2⟩
      have hrestm := (ih).2 ⟨h1, fun p hp => h2 p (Or.inr hp)⟩
      have hpreB := pre_mem_B cr goal E x (fun p hp => h2 p (Or.inl hp))
      rw [valT_step cr x hi b g rest hc]
      have hlet := letter_mem_marked rsC goal ⟨i, by simpa using hi⟩
      have hletter : sgn (TW cr) i b ∈ marked rsC goal := by
        unfold sgn; split_ifs
        · exact hlet
        · exact inv_mem hlet
      have hpB : (TW cr).emb (BElt.ev (preOf E (reduce x.1), 0)) ∈ marked rsC goal := by
        rw [markedC]; exact Subgroup.subset_closure (Or.inl ⟨_, hpreB, rfl⟩)
      exact mul_mem (mul_mem hpB hletter) hrestm

end BooneDeg
