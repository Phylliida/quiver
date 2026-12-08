import QuiverMutation.QP.TrivDim

/-!
# The splitting theorem, uniqueness (DWZ I, Thm 4.6; AO Thm 6.6)

* `GQP.IsStd.rightEquiv_of_gArrows`: two standard trivial graded QPs (sums of pairs `ab`) with the same graded
  arrow multisets are graded right-equivalent.
* `GQP.IsTrivial.exists_std` (DWZ Prop. 4.4, graded): every trivial graded QP is graded right-equivalent to a
  standard one.
* `GQP.split_unique` (**DWZ Thm 4.6, uniqueness**; AO Thm 6.6): if `Pt ⊕ Pr ≅ Pt' ⊕ Pr'` with `Pt, Pt'` trivial and
  `Pr, Pr'` reduced, then `Pt ≅ Pt'` and `Pr ≅ Pr'` (graded right-equivalences).
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

variable {r : G}

lemma mem_gArrows {Q : Quiv V} {d : Q.Arr → G} {i j : V} {g : G} :
    g ∈ gArrows Q d i j ↔ ∃ a, Q.tl a = i ∧ Q.hd a = j ∧ d a = g := by
  simp [gArrows, Multiset.mem_map, and_assoc]

lemma gArrows_empty (i j : V) : gArrows (GQP.empty : GQP V k G r).Q GQP.empty.d i j = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro g hg
  obtain ⟨a, -⟩ := mem_gArrows.mp hg
  exact a.elim

lemma mem_gArrows_pair {i j : V} {hij : i ≠ j} {da db : G} {hr : da + db = r} {x y : V} {g : G} :
    g ∈ gArrows (pairQP (k := k) i j hij da db hr).Q (pairQP (k := k) i j hij da db hr).d x y ↔
      (x = j ∧ y = i ∧ g = da) ∨ (x = i ∧ y = j ∧ g = db) := by
  rw [mem_gArrows]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    cases t
    · left; exact ⟨h1.symm, h2.symm, h3.symm⟩
    · right; exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨false, rfl, rfl, rfl⟩
    · exact ⟨true, rfl, rfl, rfl⟩

/-- The two orientations of a pair give right-equivalent trivial QPs. -/
theorem pairQP_swap (i j : V) (hij : i ≠ j) (da db : G) (hr : da + db = r) (hr' : db + da = r) :
    GRightEquiv (pairQP (k := k) i j hij da db hr) (pairQP (k := k) j i hij.symm db da hr') := by
  have hc : CycEquiv (arr true * arr false : CPA (pairQuiv j i) k) (arr false * arr true) :=
    cycEquiv_mul_comm (isCorner_arr (Q := pairQuiv j i) true) (isCorner_arr (Q := pairQuiv j i) false)
      (arr_mem_M_one _)
  let e : Bool ≃ Bool := Function.Involutive.toPerm (!·) Bool.involutive_not
  have hhd : ∀ t, (pairQuiv j i).hd (e t) = (pairQuiv i j).hd t := fun t => by cases t <;> rfl
  have htl : ∀ t, (pairQuiv j i).tl (e t) = (pairQuiv i j).tl t := fun t => by cases t <;> rfl
  refine GRightEquiv.of_relabel (P := pairQP (k := k) i j hij da db hr)
    (P' := pairQP (k := k) j i hij.symm db da hr') e hhd htl (fun t => by cases t <;> rfl) ?_
  have e1 : (embData (k := k) (Q := pairQuiv i j) (Q' := pairQuiv j i) e hhd htl).hom (arr false * arr true) =
      arr true * arr false := by
    rw [map_mul, hom_arr, hom_arr]; rfl
  exact e1 ▸ hc

/-- Extraction of a pair from a standard trivial QP containing an arrow `j → i` of degree `da`. -/
theorem GQP.IsStd.extract {P' : GQP V k G r} (h : P'.IsStd) {i j : V} (hij : i ≠ j) {da db : G}
    (hr : da + db = r) (hmem : da ∈ gArrows P'.Q P'.d j i) :
    ∃ P1, P1.IsStd ∧ GRightEquiv P' ((pairQP (k := k) i j hij da db hr).sum P1) := by
  induction h with
  | empty => rw [gArrows_empty] at hmem; exact absurd hmem (Multiset.notMem_zero _)
  | cons i' j' hij' da' db' hr' h2 ih =>
    rw [gArrows_sum, Multiset.mem_add] at hmem
    rcases hmem with hm | hm
    · rcases mem_gArrows_pair.mp hm with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
      · subst h1 h2' h3
        have : db' = db := add_left_cancel (hr'.trans hr.symm)
        subst this
        exact ⟨_, h2, GRightEquiv.refl _⟩
      · subst h1 h2' h3
        have : da' = db := by
          have h5 := hr'.trans hr.symm; rw [add_comm] at h5; exact add_left_cancel h5
        subst this
        exact ⟨_, h2, (pairQP_swap _ _ _ _ _ _ hr).sum (GRightEquiv.refl _)⟩
    · obtain ⟨P2, hP2, e2⟩ := ih hm
      refine ⟨_, GQP.IsStd.cons i' j' hij' da' db' hr' hP2, ?_⟩
      refine ((GRightEquiv.refl _).sum e2).trans ?_
      refine (GRightEquiv.sum_assoc _ _ _).symm.trans ?_
      refine ((GRightEquiv.sum_comm _ _).sum (GRightEquiv.refl _)).trans ?_
      exact GRightEquiv.sum_assoc _ _ _

/-- **Uniqueness of standard trivial QPs**: two standard trivial graded QPs with the same graded arrow multisets
are graded right-equivalent. -/
theorem GQP.IsStd.rightEquiv_of_gArrows {P P' : GQP V k G r} (h : P.IsStd) (h' : P'.IsStd)
    (hg : gArrows P.Q P.d = gArrows P'.Q P'.d) : GRightEquiv P P' := by
  induction h generalizing P' with
  | empty =>
    cases h' with
    | empty => exact GRightEquiv.refl _
    | @cons i j hij da db hr P2 _ =>
      have hm : da ∈ gArrows ((pairQP (k := k) i j hij da db hr).sum P2).Q
          ((pairQP (k := k) i j hij da db hr).sum P2).d j i := by
        rw [gArrows_sum]; exact Multiset.mem_add.mpr (Or.inl (mem_gArrows_pair.mpr (Or.inl ⟨rfl, rfl, rfl⟩)))
      rw [← hg, gArrows_empty] at hm
      exact absurd hm (Multiset.notMem_zero _)
  | cons i j hij da db hr h1 ih =>
    have hm : da ∈ gArrows P'.Q P'.d j i := by
      rw [← hg, gArrows_sum]; exact Multiset.mem_add.mpr (Or.inl (mem_gArrows_pair.mpr (Or.inl ⟨rfl, rfl, rfl⟩)))
    obtain ⟨P1', hP1', e⟩ := h'.extract hij hr hm
    have hg1 := gArrows_eq_of_rightEquiv e
    refine (((GRightEquiv.refl _).sum (ih hP1' ?_))).trans e.symm
    funext x y
    have h1 := congrFun (congrFun hg x) y
    have h2 := congrFun (congrFun hg1 x) y
    rw [gArrows_sum] at h1 h2
    rw [h2] at h1
    exact add_left_cancel h1

/-- A graded QP without arrows is right-equivalent to the empty QP. -/
theorem GQP.rightEquiv_empty_of_isEmpty (P : GQP V k G r) (hP : IsEmpty P.Q.Arr) :
    GRightEquiv P GQP.empty := by
  have hS : P.S = 0 := by
    ext p
    by_contra hne
    have hc := P.isPot p hne
    have : 0 < p.w.length := hc.2
    obtain ⟨a, -⟩ := List.exists_mem_of_length_pos this
    exact hP.false a
  refine GRightEquiv.of_relabel (P := P) (P' := GQP.empty) (Equiv.equivEmpty P.Q.Arr)
    (fun a => (hP.false a).elim) (fun a => (hP.false a).elim) (fun a => (hP.false a).elim) ?_
  rw [hS, map_zero]; exact CycEquiv.refl _

/-- **DWZ Prop. 4.4** (graded): every trivial graded QP is graded right-equivalent to a standard one (a direct sum of
pairs `(a, b; ab)`). -/
theorem GQP.IsTrivial.exists_std {T : GQP V k G r} (hT : T.IsTrivial) :
    ∃ Ts : GQP V k G r, Ts.IsStd ∧ GRightEquiv T Ts := by
  obtain ⟨Ts, Pr, hTs, hPr, e⟩ := T.exists_split_std
  have hg : gArrows T.Q T.d = gArrows Ts.Q Ts.d := by
    funext i j; ext g
    rw [← tdim_trivial hT, tdim_eq_of_rightEquiv e, tdim_sum hTs.isTrivial hPr]
  have hg0 : ∀ i j, gArrows Pr.Q Pr.d i j = 0 := by
    intro i j
    have h1 := congrFun (congrFun (gArrows_eq_of_rightEquiv e) i) j
    rw [gArrows_sum, hg] at h1
    exact (add_eq_left.mp h1.symm)
  have hE : IsEmpty Pr.Q.Arr := ⟨fun a => by
    have := hg0 (Pr.Q.tl a) (Pr.Q.hd a)
    rw [Multiset.eq_zero_iff_forall_notMem] at this
    exact this (Pr.d a) (mem_gArrows.mpr ⟨a, rfl, rfl, rfl⟩)⟩
  refine ⟨Ts, hTs, e.trans ?_⟩
  refine ((GRightEquiv.refl Ts).sum (Pr.rightEquiv_empty_of_isEmpty hE)).trans ?_
  exact (GRightEquiv.sum_comm _ _).trans (GRightEquiv.empty_sum Ts).symm

/-- Equal graded arrow multisets give a relabelling of the arrows compatible with heads, tails and degrees. -/
theorem exists_relabel_of_gArrows_eq {Q Q' : Quiv V} {d : Q.Arr → G} {d' : Q'.Arr → G}
    (h : gArrows Q d = gArrows Q' d') :
    ∃ e : Q.Arr ≃ Q'.Arr, (∀ a, Q'.hd (e a) = Q.hd a) ∧ (∀ a, Q'.tl (e a) = Q.tl a) ∧ (∀ a, d' (e a) = d a) := by
  let κ : Q.Arr → V × V × G := fun a => (Q.tl a, Q.hd a, d a)
  let κ' : Q'.Arr → V × V × G := fun b => (Q'.tl b, Q'.hd b, d' b)
  have hcard : ∀ t : V × V × G, Fintype.card {a // κ a = t} = Fintype.card {b // κ' b = t} := by
    rintro ⟨i, j, g⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_gArrows, ← count_gArrows, h]
  let e : Q.Arr ≃ Q'.Arr := (Equiv.sigmaFiberEquiv κ).symm.trans
    ((Equiv.sigmaCongrRight fun t => Fintype.equivOfCardEq (hcard t)).trans (Equiv.sigmaFiberEquiv κ'))
  have he : ∀ a, κ' (e a) = κ a := fun a => (Fintype.equivOfCardEq (hcard (κ a)) ⟨a, rfl⟩).2
  refine ⟨e, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · exact congrArg (fun t : V × V × G => t.2.1) (he a)
  · exact congrArg (fun t : V × V × G => t.1) (he a)
  · exact congrArg (fun t : V × V × G => t.2.2) (he a)

/-- **Splitting theorem, uniqueness** (DWZ Thm 4.6, second part; AO Thm 6.6, graded; for the generalized QPs of
`GQP`): if `Pt ⊕ Pr` and `Pt' ⊕ Pr'` are graded right-equivalent, with `Pt, Pt'` trivial and `Pr, Pr'` reduced,
then `Pt ≅ Pt'` and `Pr ≅ Pr'` (graded right-equivalences). -/
theorem GQP.split_unique {Pt Pr Pt' Pr' : GQP V k G r} (hPt : Pt.IsTrivial) (hPr : Pr.IsReduced)
    (hPt' : Pt'.IsTrivial) (hPr' : Pr'.IsReduced) (h : GRightEquiv (Pt.sum Pr) (Pt'.sum Pr')) :
    GRightEquiv Pt Pt' ∧ GRightEquiv Pr Pr' := by
  have hgt : gArrows Pt.Q Pt.d = gArrows Pt'.Q Pt'.d := by
    funext i j; ext g
    rw [← tdim_sum hPt hPr, tdim_eq_of_rightEquiv h, tdim_sum hPt' hPr']
  have hgr : gArrows Pr.Q Pr.d = gArrows Pr'.Q Pr'.d := by
    funext i j
    have h1 := congrFun (congrFun (gArrows_eq_of_rightEquiv h) i) j
    rw [gArrows_sum, gArrows_sum, hgt] at h1
    exact add_left_cancel h1
  -- the trivial parts
  have ht : GRightEquiv Pt Pt' := by
    obtain ⟨Ts, hTs, e⟩ := hPt.exists_std
    obtain ⟨Ts', hTs', e'⟩ := hPt'.exists_std
    have hg : gArrows Ts.Q Ts.d = gArrows Ts'.Q Ts'.d := by
      rw [← gArrows_eq_of_rightEquiv e, ← gArrows_eq_of_rightEquiv e', hgt]
    exact e.trans ((hTs.rightEquiv_of_gArrows hTs' hg).trans e'.symm)
  refine ⟨ht, ?_⟩
  -- transport `Pr'` to the graded quiver of `Pr`
  obtain ⟨e, hhd, htl, hdeg⟩ := exists_relabel_of_gArrows_eq hgr.symm
  let S'' : CPA Pr.Q k := (embData e hhd htl).hom Pr'.S
  have hS''p : S''.IsPot := Pr'.isPot.map _
  have hS''g : IsHomog Pr.d r S'' := isHomog_emb e hhd htl hdeg Pr'.homog
  have hS''r : lenComp 2 S'' = 0 := by
    show lenComp 2 ((embData e hhd htl).hom Pr'.S) = 0
    rw [lenComp_emb, hPr', map_zero]
  have e1 : GRightEquiv Pr' (Pr.repot S'' hS''p hS''g) :=
    GRightEquiv.of_relabel (P := Pr') (P' := Pr.repot S'' hS''p hS''g) e hhd htl hdeg (CycEquiv.refl _)
  have e2 : GRightEquiv (Pt.sum Pr) (Pt.sum (Pr.repot S'' hS''p hS''g)) :=
    h.trans (ht.symm.sum e1)
  exact (GRightEquiv.cancel_trivial hPt hS''p hS''g hS''r e2).trans e1.symm

/-- **Splitting theorem, uniqueness** (DWZ Thm 4.6; AO Thm 6.6), in the form "the right-equivalence classes of the
trivial and reduced parts are determined by the class of `P`". -/
theorem GQP.split_unique' {P Pt Pr Pt' Pr' : GQP V k G r} (hPt : Pt.IsTrivial) (hPr : Pr.IsReduced)
    (hPt' : Pt'.IsTrivial) (hPr' : Pr'.IsReduced) (h : GRightEquiv P (Pt.sum Pr))
    (h' : GRightEquiv P (Pt'.sum Pr')) : GRightEquiv Pt Pt' ∧ GRightEquiv Pr Pr' :=
  GQP.split_unique hPt hPr hPt' hPr' (h.symm.trans h')

end QuiverMutation.QP
