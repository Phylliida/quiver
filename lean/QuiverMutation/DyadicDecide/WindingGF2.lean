import QuiverMutation.DyadicDecide.Winding

/-!
# Python's `independent` over GF(2) (DYAD3)

`bitsOf r : ℕ → ZMod 2` (the bits of `r`; `bitsOf (a ^^^ b) = bitsOf a + bitsOf b`).
`independent_iff`: `independent vs = true ↔ LIL vs`, the linear independence of the bit vectors of `vs`.
Invariant of `indepLoop`: pivots `(p, q)` with leading bit `p` of `q`, strictly decreasing; `reduceBy` adds an
element of the pivot span and clears all pivot bits, and an element of the pivot span without pivot bits is `0`.
`LIL_update`: replacing a member `c` by `a` or by `b` with `bits c = bits a + bits b` keeps independence for at
least one of the two choices (used for the chord splits).
-/

namespace QuiverMutation.Dyadic.Wind

/-- The bits of a natural number as a GF(2) vector. -/
def bitsOf (r : ℕ) : ℕ → ZMod 2 := fun j => if r.testBit j then 1 else 0

lemma bitsOf_xor (a b : ℕ) : bitsOf (a ^^^ b) = bitsOf a + bitsOf b := by
  funext j
  simp only [bitsOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit j <;> cases b.testBit j <;> decide

lemma bitsOf_zero : bitsOf 0 = 0 := by funext j; simp [bitsOf]

lemma eq_zero_of_bitsOf {r : ℕ} (h : bitsOf r = 0) : r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have := congrFun h j
  simp only [bitsOf, Pi.zero_apply] at this
  simp only [Nat.zero_testBit]
  split_ifs at this with h1
  · exact absurd this one_ne_zero
  · simpa using h1

/-! ### Pivots -/

/-- Valid pivot lists: leading bit `p` of `q`, strictly decreasing `p`. -/
def PivOK (piv : List (ℕ × ℕ)) : Prop :=
  (∀ pq ∈ piv, pq.2.testBit pq.1 = true ∧ ∀ j, pq.1 < j → pq.2.testBit j = false) ∧
    piv.Pairwise (fun a b => b.1 < a.1)

/-- The span of the pivot rows. -/
def pspan (piv : List (ℕ × ℕ)) : Submodule (ZMod 2) (ℕ → ZMod 2) :=
  Submodule.span (ZMod 2) {x | ∃ pq ∈ piv, x = bitsOf pq.2}

lemma pivOK_tail {pq : ℕ × ℕ} {piv : List (ℕ × ℕ)} (h : PivOK (pq :: piv)) : PivOK piv :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.1 h.2).2⟩

lemma pspan_mono {pq : ℕ × ℕ} {piv : List (ℕ × ℕ)} : pspan piv ≤ pspan (pq :: piv) :=
  Submodule.span_mono fun _ ⟨x, hx, e⟩ => ⟨x, List.mem_cons_of_mem _ hx, e⟩

lemma pspan_cons_set (pq : ℕ × ℕ) (piv : List (ℕ × ℕ)) :
    {x | ∃ pq' ∈ pq :: piv, x = bitsOf pq'.2} = insert (bitsOf pq.2) {x | ∃ pq' ∈ piv, x = bitsOf pq'.2} := by
  ext x; simp [or_comm, eq_comm]

lemma reduceBy_cons (pq : ℕ × ℕ) (piv : List (ℕ × ℕ)) (r : ℕ) :
    reduceBy (pq :: piv) r = reduceBy piv (if r.testBit pq.1 then r ^^^ pq.2 else r) := rfl

lemma reduceBy_sub_mem (piv : List (ℕ × ℕ)) (r : ℕ) : bitsOf (reduceBy piv r) - bitsOf r ∈ pspan piv := by
  induction piv generalizing r with
  | nil => simp [reduceBy]
  | cons pq piv ih =>
    rw [reduceBy_cons]
    have h1 := pspan_mono (pq := pq) (ih (if r.testBit pq.1 then r ^^^ pq.2 else r))
    have h2 : bitsOf (if r.testBit pq.1 then r ^^^ pq.2 else r) - bitsOf r ∈ pspan (pq :: piv) := by
      split_ifs
      · rw [bitsOf_xor, add_sub_cancel_left]
        exact Submodule.subset_span ⟨pq, List.mem_cons_self .., rfl⟩
      · simp
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at this

lemma reduceBy_testBit_of {piv : List (ℕ × ℕ)} {j : ℕ} (h : ∀ pq ∈ piv, pq.2.testBit j = false) (r : ℕ) :
    (reduceBy piv r).testBit j = r.testBit j := by
  induction piv generalizing r with
  | nil => rfl
  | cons pq piv ih =>
    rw [reduceBy_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    split_ifs
    · rw [Nat.testBit_xor, h pq (List.mem_cons_self ..), Bool.xor_false]
    · rfl

lemma reduceBy_clear {piv : List (ℕ × ℕ)} (hp : PivOK piv) (r : ℕ) :
    ∀ pq ∈ piv, (reduceBy piv r).testBit pq.1 = false := by
  induction piv generalizing r with
  | nil => simp
  | cons pq piv ih =>
    intro x hx
    rw [reduceBy_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [reduceBy_testBit_of]
      · split_ifs with h
        · rw [Nat.testBit_xor, h, (hp.1 x (List.mem_cons_self ..)).1]; rfl
        · simpa using h
      · intro y hy
        exact (hp.1 y (List.mem_cons_of_mem _ hy)).2 _ (List.rel_of_pairwise_cons hp.2 hy)
    · exact ih (pivOK_tail hp) _ x hx

lemma pspan_vanish {piv : List (ℕ × ℕ)} {j : ℕ} (h : ∀ pq ∈ piv, pq.2.testBit j = false) :
    ∀ z ∈ pspan piv, z j = 0 := by
  have hle : pspan piv ≤ LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : ℕ => ZMod 2) j) := by
    refine Submodule.span_le.2 fun y ⟨pq, hpq, e⟩ => ?_
    subst e
    simp [bitsOf, h pq hpq]
  intro z hz
  simpa using hle hz

/-- An element of the pivot span without pivot bits is `0`. -/
lemma pspan_triangular {piv : List (ℕ × ℕ)} (hp : PivOK piv) :
    ∀ x ∈ pspan piv, (∀ pq ∈ piv, x pq.1 = 0) → x = 0 := by
  induction piv with
  | nil => intro x hx _; simpa [pspan] using hx
  | cons pq piv ih =>
    intro x hx h0
    rw [pspan, pspan_cons_set, Submodule.mem_span_insert] at hx
    obtain ⟨a, z, hz, rfl⟩ := hx
    have hzp : z pq.1 = 0 := pspan_vanish (fun y hy =>
      (hp.1 y (List.mem_cons_of_mem _ hy)).2 _ (List.rel_of_pairwise_cons hp.2 hy)) z hz
    have ha : a = 0 := by
      have := h0 pq (List.mem_cons_self ..)
      simpa [bitsOf, (hp.1 pq (List.mem_cons_self ..)).1, hzp] using this
    subst ha
    simp only [zero_smul, zero_add] at h0 ⊢
    exact ih (pivOK_tail hp) z hz (fun y hy => h0 y (List.mem_cons_of_mem _ hy))

lemma mem_pspan_iff {piv : List (ℕ × ℕ)} (hp : PivOK piv) (r : ℕ) :
    bitsOf r ∈ pspan piv ↔ reduceBy piv r = 0 := by
  have hd := reduceBy_sub_mem piv r
  constructor
  · intro h
    apply eq_zero_of_bitsOf
    refine pspan_triangular hp _ (by simpa using Submodule.add_mem _ hd h) fun pq hpq => ?_
    simp [bitsOf, reduceBy_clear hp r pq hpq]
  · intro h
    rw [h, bitsOf_zero, zero_sub] at hd
    simpa using Submodule.neg_mem _ hd

lemma mem_insertPiv {p q : ℕ} {x : ℕ × ℕ} : ∀ {l : List (ℕ × ℕ)}, x ∈ insertPiv p q l ↔ x = (p, q) ∨ x ∈ l
  | [] => by simp [insertPiv]
  | (p', q') :: l => by
    unfold insertPiv
    split_ifs
    · simp
    · rw [List.mem_cons, mem_insertPiv, List.mem_cons]; tauto

lemma pivOK_insertPiv {p q : ℕ} (hq : q.testBit p = true) (hq' : ∀ j, p < j → q.testBit j = false) :
    ∀ {l : List (ℕ × ℕ)}, PivOK l → (∀ pq ∈ l, pq.1 ≠ p) → PivOK (insertPiv p q l)
  | [], _, _ => ⟨fun x hx => by simp only [insertPiv, List.mem_singleton] at hx; subst hx; exact ⟨hq, hq'⟩,
      by simp [insertPiv]⟩
  | (p', q') :: l, hl, hne => by
    unfold insertPiv
    split_ifs with hlt
    · refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hq, hq'⟩
        · exact hl.1 x hx
      · refine List.Pairwise.cons (fun y hy => ?_) hl.2
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hlt
        · exact lt_trans (List.rel_of_pairwise_cons hl.2 hy) hlt
    · have ih := pivOK_insertPiv hq hq' (pivOK_tail hl) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      have hp' : p < p' := by
        have := hne (p', q') (List.mem_cons_self ..); simp only at this; omega
      refine ⟨fun x hx => ?_, List.Pairwise.cons (fun y hy => ?_) ih.2⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hl.1 _ (List.mem_cons_self ..)
        · exact ih.1 x hx
      · rcases mem_insertPiv.1 hy with rfl | hy
        · exact hp'
        · exact List.rel_of_pairwise_cons hl.2 hy

/-! ### Linear independence of lists -/

/-- The bit vectors of the list are linearly independent over GF(2). -/
def LIL (l : List ℕ) : Prop := LinearIndependent (ZMod 2) (fun i : Fin l.length => bitsOf l[i])

/-- The span of the bit vectors of a list. -/
def lspan (l : List ℕ) : Submodule (ZMod 2) (ℕ → ZMod 2) := Submodule.span (ZMod 2) {x | ∃ r ∈ l, x = bitsOf r}

lemma LIL_cons (r : ℕ) (l : List ℕ) : LIL (r :: l) ↔ LIL l ∧ bitsOf r ∉ lspan l := by
  have e : (fun i : Fin (r :: l).length => bitsOf (r :: l)[i]) =
      Fin.cons (bitsOf r) (fun i : Fin l.length => bitsOf l[i]) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hr : Set.range (fun i : Fin l.length => bitsOf l[i]) = {x | ∃ r ∈ l, x = bitsOf r} := by
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  unfold LIL
  rw [e, linearIndependent_finCons, hr]; rfl

lemma LIL_append_right : ∀ (A B : List ℕ), LIL (A ++ B) → LIL B
  | [], _, h => h
  | a :: A, B, h => LIL_append_right A B ((LIL_cons a (A ++ B)).1 h).1

lemma LIL_reverse (l : List ℕ) : LIL l.reverse ↔ LIL l := by
  unfold LIL
  refine linearIndependent_equiv' ((finCongr List.length_reverse).trans Fin.revPerm) ?_
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply]
  simp only [Fin.getElem_fin, List.getElem_reverse]
  congr 2
  simp only [Fin.val_rev, Fin.val_cast]
  omega

lemma indepLoop_iff : ∀ (vs : List ℕ) (piv : List (ℕ × ℕ)) (D : List ℕ), PivOK piv →
    (∀ x, x ∈ pspan piv ↔ x ∈ lspan D) → LIL D → (indepLoop vs piv = true ↔ LIL (vs.reverse ++ D))
  | [], piv, D, _, _, hD => by simp [indepLoop, hD]
  | r :: vs, piv, D, hp, hsp, hD => by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    unfold indepLoop
    simp only
    split_ifs with h0
    · simp only [false_iff]
      intro hL
      have := ((LIL_cons r D).1 (LIL_append_right _ _ hL)).2
      exact this ((hsp _).1 ((mem_pspan_iff hp r).2 h0))
    · set r' := reduceBy piv r
      have hcl := reduceBy_clear hp r
      have htop : r'.testBit (Nat.log2 r') = true := Nat.testBit_log2 h0
      have hab : ∀ j, Nat.log2 r' < j → r'.testBit j = false := fun j hj =>
        Nat.testBit_lt_two_pow ((Nat.log2_lt h0).1 hj)
      have hp' := pivOK_insertPiv htop hab hp (fun pq hpq e => by
        have := hcl pq hpq; rw [e, htop] at this; exact absurd this (by simp))
      have hd := reduceBy_sub_mem piv r
      refine indepLoop_iff vs _ (r :: D) hp' (fun x => ?_) ((LIL_cons r D).2 ⟨hD, fun hm => h0 ?_⟩)
      · have hs : {x | ∃ pq ∈ insertPiv (Nat.log2 r') r' piv, x = bitsOf pq.2} =
            insert (bitsOf r') {x | ∃ pq ∈ piv, x = bitsOf pq.2} := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, mem_insertPiv]
          constructor
          · rintro ⟨pq, hpq | hpq, rfl⟩
            · left; rw [hpq]
            · right; exact ⟨pq, hpq, rfl⟩
          · rintro (rfl | ⟨pq, hpq, rfl⟩)
            · exact ⟨_, Or.inl rfl, rfl⟩
            · exact ⟨pq, Or.inr hpq, rfl⟩
        have hs' : {x | ∃ r0 ∈ r :: D, x = bitsOf r0} = insert (bitsOf r) {x | ∃ r0 ∈ D, x = bitsOf r0} := by
          ext y; simp [or_comm, eq_comm]
        rw [pspan, hs, lspan, hs', Submodule.mem_span_insert, Submodule.mem_span_insert]
        constructor
        · rintro ⟨a, z, hz, rfl⟩
          refine ⟨a, a • (bitsOf r' - bitsOf r) + z, ?_, by module⟩
          exact (hsp _).1 (Submodule.add_mem _ (Submodule.smul_mem _ _ hd) hz)
        · rintro ⟨a, z, hz, rfl⟩
          refine ⟨a, z - a • (bitsOf r' - bitsOf r), ?_, by module⟩
          exact Submodule.sub_mem _ ((hsp _).2 hz) (Submodule.smul_mem _ _ hd)
      · exact (mem_pspan_iff hp r).1 ((hsp _).2 hm)

/-- **`independent` decides GF(2)-independence.** -/
theorem independent_iff (vs : List ℕ) : independent vs = true ↔ LIL vs := by
  rw [independent, indepLoop_iff vs [] [] ⟨by simp, by simp⟩ (fun x => by simp [pspan, lspan])
    (by simp [LIL, linearIndependent_empty_type]), List.append_nil, LIL_reverse]

/-! ### Replacing one member -/

lemma LI_update {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]
    {v : ι → V} (hv : LinearIndependent (ZMod 2) v) (i0 : ι) {x y : V} (hxy : v i0 = x + y)
    (hx : ¬ LinearIndependent (ZMod 2) (Function.update v i0 x)) :
    LinearIndependent (ZMod 2) (Function.update v i0 y) := by
  rw [Fintype.linearIndependent_iff] at hv hx ⊢
  push Not at hx
  obtain ⟨g, hg, i1, hi1⟩ := hx
  intro g' hg'
  have hupd : ∀ (h : ι → ZMod 2) (z : V), ∑ i, h i • Function.update v i0 z i =
      ∑ i, h i • v i + h i0 • (z - v i0) := by
    intro h z
    have : ∀ i, h i • Function.update v i0 z i = h i • v i + (if i = i0 then h i0 • (z - v i0) else 0) := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp only [Function.update_self, if_true]; module
      · simp [Function.update_of_ne hi, hi]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  by_cases hg0 : g' i0 = 0
  · exact hv g' (by rw [← hg', hupd, hg0, zero_smul, add_zero])
  · exfalso
    have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hgi0 : g i0 ≠ 0 := by
      intro hz
      exact hi1 (hv g (by rw [← hg, hupd, hz, zero_smul, add_zero]) i1)
    have hc : ∀ w : V, w + w = 0 := fun w => by
      rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rw [hupd, key _ hgi0, one_smul] at hg
    rw [hupd, key _ hg0, one_smul] at hg'
    have h1 := eq_neg_of_add_eq_zero_left hg
    have h2 := eq_neg_of_add_eq_zero_left hg'
    have h3 := hv (g + g' + Pi.single i0 1) (by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1, h2]
      rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]
      simp only [Pi.single_eq_same, one_smul]
      rw [hxy]
      calc -(x - (x + y)) + -(y - (x + y)) + (x + y) = (x + x) + (y + y) := by abel
        _ = 0 := by rw [hc, hc, add_zero]) i0
    have h4 : (1 + 1 + 1 : ZMod 2) ≠ 0 := by decide
    simp only [Pi.add_apply, key _ hgi0, key _ hg0, Pi.single_eq_same] at h3
    exact h4 h3

end QuiverMutation.Dyadic.Wind
