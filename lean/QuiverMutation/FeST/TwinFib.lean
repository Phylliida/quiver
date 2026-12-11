import QuiverMutation.FeST.MND

/-!
# Twins in fibre systems (SURF5b)

`TL2`: in a fibre system, two vertices `u ≠ u'` with equal rows and a common neighbour either lie in one
fibre, or share no triangle; in the second case every neighbour lies in one triangle with `u` and one with `u'`,
and the vertices of the triangles of `u` and `u'` form a closed set (`twin_closed`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

namespace FibSys

variable (Φ : FibSys V)

/-- `x` lies in the triangle `j`. -/
def At (x : V) (j : Φ.J) : Prop := ∃ i, x ∈ Φ.F j i

lemma at_of_contrib {s : Φ.J} {a b : V} (h : Φ.contrib s a b ≠ 0) : Φ.At a s ∧ Φ.At b s := by
  obtain ⟨i, k, hi, hk, -⟩ := Φ.mem_of_contrib_ne h
  exact ⟨⟨i, hi⟩, ⟨k, hk⟩⟩

lemma exists_at_of_ne {x y : V} (h : Φ.mat x y ≠ 0) : ∃ j, Φ.At x j ∧ Φ.At y j := by
  obtain ⟨j, i, i', hx, hy⟩ := Φ.exists_tri_of_ne h
  exact ⟨j, ⟨i, hx⟩, ⟨i', hy⟩⟩

/-- At most two triangles at a vertex. -/
lemma at_two {x : V} {j1 j2 j3 : Φ.J} (h1 : Φ.At x j1) (h2 : Φ.At x j2) (h3 : Φ.At x j3) :
    j1 = j2 ∨ j1 = j3 ∨ j2 = j3 := by
  by_contra hne; push Not at hne
  obtain ⟨i1, m1⟩ := h1; obtain ⟨i2, m2⟩ := h2; obtain ⟨i3, m3⟩ := h3
  exact Φ.three j1 j2 j3 i1 i2 i3 x hne.1 hne.2.1 hne.2.2 m1 m2 m3

variable [Fintype V]

/-- Two non-adjacent vertices of one triangle: same fibre, or a crossing pair lying exactly in two common
triangles. -/
lemma nonadj_in_tri {s : Φ.J} {u w : V} (hu : Φ.At u s) (hw : Φ.At w s) (huw : u ≠ w) (h0 : Φ.mat u w = 0) :
    (∃ i, u ∈ Φ.F s i ∧ w ∈ Φ.F s i) ∨
      ∃ t, t ≠ s ∧ Φ.At u t ∧ Φ.At w t ∧ (∀ r, Φ.At u r → r = s ∨ r = t) ∧ (∀ r, Φ.At w r → r = s ∨ r = t) := by
  obtain ⟨i, hi⟩ := hu; obtain ⟨i', hi'⟩ := hw
  by_cases hii : i = i'
  · subst hii; exact Or.inl ⟨i, hi, hi'⟩
  · right
    have hs := Φ.contrib_ne_zero hi hi' hii
    obtain ⟨t, hts, ht⟩ : ∃ t, t ≠ s ∧ Φ.contrib t u w ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hs
      have : Φ.mat u w = Φ.contrib s u w := by
        rw [mat_eq_sum, Finset.sum_eq_single s (fun t _ hts => hno t hts) (fun h => absurd (Finset.mem_univ s) h)]
      rw [← this, h0]
    obtain ⟨hut, hwt⟩ := Φ.at_of_contrib ht
    refine ⟨t, hts, hut, hwt, fun r hr => ?_, fun r hr => ?_⟩
    · rcases Φ.at_two ⟨i, hi⟩ hut hr with h | h | h
      · exact absurd h.symm hts
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rcases Φ.at_two ⟨i', hi'⟩ hwt hr with h | h | h
      · exact absurd h.symm hts
      · exact Or.inl h.symm
      · exact Or.inr h.symm

/-- Crossing pairs have opposite rows off themselves. -/
lemma cross_anti {s t : Φ.J} {u w : V} (hts : t ≠ s) (hus : Φ.At u s) (hws : Φ.At w s) (hut : Φ.At u t)
    (hwt : Φ.At w t) (huw : u ≠ w) (hu2 : ∀ r, Φ.At u r → r = s ∨ r = t) (hw2 : ∀ r, Φ.At w r → r = s ∨ r = t)
    (hsame : ∀ i, ¬ (u ∈ Φ.F s i ∧ w ∈ Φ.F s i)) (hsame' : ∀ i, ¬ (u ∈ Φ.F t i ∧ w ∈ Φ.F t i))
    (z : V) (hzu : z ≠ u) (hzw : z ≠ w) : Φ.mat w z = -Φ.mat u z := by
  obtain ⟨i, hi⟩ := hus; obtain ⟨i', hi'⟩ := hws; obtain ⟨k, hk⟩ := hut; obtain ⟨k', hk'⟩ := hwt
  have hii : i ≠ i' := by rintro rfl; exact hsame i ⟨hi, hi'⟩
  have hkk : k ≠ k' := by rintro rfl; exact hsame' k ⟨hk, hk'⟩
  have hsu : Φ.F s i = {u} := Φ.card_one_of_two (Ne.symm hts) hi hk
  have hsw : Φ.F s i' = {w} := Φ.card_one_of_two (Ne.symm hts) hi' hk'
  have htu : Φ.F t k = {u} := Φ.card_one_of_two hts hk hi
  have htw : Φ.F t k' = {w} := Φ.card_one_of_two hts hk' hi'
  have eu : Φ.mat u z = Φ.contrib s u z + Φ.contrib t u z := by
    rw [mat_eq_sum]
    refine Fintype.sum_eq_add s t (Ne.symm hts) (fun r hr => Φ.contrib_of_not_mem (fun l hl => ?_) z)
    rcases hu2 r ⟨l, hl⟩ with h | h; exacts [hr.1 h, hr.2 h]
  have ew : Φ.mat w z = Φ.contrib s w z + Φ.contrib t w z := by
    rw [mat_eq_sum]
    refine Fintype.sum_eq_add s t (Ne.symm hts) (fun r hr => Φ.contrib_of_not_mem (fun l hl => ?_) z)
    rcases hw2 r ⟨l, hl⟩ with h | h; exacts [hr.1 h, hr.2 h]
  rw [eu, ew, Φ.contrib_anti hii hsu hsw hzu hzw, Φ.contrib_anti hkk htu htw hzu hzw]
  ring

/-- **TL2.** Twins (equal rows) with a neighbour either lie in one fibre or share no triangle. -/
theorem twin_fibre_or_disjoint {u u' : V} (huu : u ≠ u') (hrow : ∀ z, Φ.mat u z = Φ.mat u' z)
    {m : V} (hm : Φ.mat u m ≠ 0) :
    (∃ j i, u ∈ Φ.F j i ∧ u' ∈ Φ.F j i) ∨ (∀ j, Φ.At u j → ¬ Φ.At u' j) := by
  by_cases h : ∃ j, Φ.At u j ∧ Φ.At u' j
  · obtain ⟨j, hu, hu'⟩ := h
    have h0 : Φ.mat u u' = 0 := by
      rw [hrow]; have := Φ.mat_skew' u' u'; omega
    rcases Φ.nonadj_in_tri hu hu' huu h0 with ⟨i, hi, hi'⟩ | ⟨t, hts, hut, hwt, hu2, hw2⟩
    · exact Or.inl ⟨j, i, hi, hi'⟩
    · by_cases hs : ∃ i, u ∈ Φ.F j i ∧ u' ∈ Φ.F j i
      · obtain ⟨i, hi⟩ := hs; exact Or.inl ⟨j, i, hi⟩
      by_cases ht : ∃ i, u ∈ Φ.F t i ∧ u' ∈ Φ.F t i
      · obtain ⟨i, hi⟩ := ht; exact Or.inl ⟨t, i, hi⟩
      exfalso
      push Not at hs ht
      have hmu : m ≠ u := by rintro rfl; have := Φ.mat_skew' m m; omega
      have hmu' : m ≠ u' := fun h' => hm (by rw [h', h0])
      have := Φ.cross_anti hts hu hu' hut hwt huu hu2 hw2 (fun i h => hs i h.1 h.2) (fun i h => ht i h.1 h.2)
        m hmu hmu'
      rw [← hrow] at this
      exact hm (by linarith)
  · push Not at h; exact Or.inr h

/-- In the disjoint case, a common neighbour lies in exactly one triangle with `u` and one with `u'`. -/
lemma twin_nbr_two {u u' : V} (hrow : ∀ z, Φ.mat u z = Φ.mat u' z) (hdis : ∀ j, Φ.At u j → ¬ Φ.At u' j)
    {m : V} (hm : Φ.mat u m ≠ 0) :
    ∃ j j', Φ.At u j ∧ Φ.At m j ∧ Φ.At u' j' ∧ Φ.At m j' ∧ ∀ r, Φ.At m r → r = j ∨ r = j' := by
  obtain ⟨j, hj1, hj2⟩ := Φ.exists_at_of_ne hm
  obtain ⟨j', hj'1, hj'2⟩ := Φ.exists_at_of_ne (show Φ.mat u' m ≠ 0 by rw [← hrow]; exact hm)
  have hjj : j ≠ j' := fun h => hdis j hj1 (h ▸ hj'1)
  refine ⟨j, j', hj1, hj2, hj'1, hj'2, fun r hr => ?_⟩
  rcases Φ.at_two hj2 hj'2 hr with h | h | h
  · exact absurd h hjj
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- **Closedness** in the disjoint case: every triangle at a vertex of a triangle of `u` or `u'` is a triangle
of `u` or `u'`. -/
theorem twin_closed {u u' : V} (huu : u ≠ u') (hrow : ∀ z, Φ.mat u z = Φ.mat u' z)
    (hdis : ∀ j, Φ.At u j → ¬ Φ.At u' j) {z : V} {j : Φ.J} (hj : Φ.At u j ∨ Φ.At u' j) (hz : Φ.At z j)
    {r : Φ.J} (hr : Φ.At z r) : Φ.At u r ∨ Φ.At u' r := by
  -- reduce to the case `Φ.At u j` by symmetry
  have main : ∀ (a a' : V), a ≠ a' → (∀ z, Φ.mat a z = Φ.mat a' z) → (∀ j, Φ.At a j → ¬ Φ.At a' j) →
      ∀ (z : V) (j r : Φ.J), Φ.At a j → Φ.At z j → Φ.At z r → Φ.At a r ∨ Φ.At a' r := by
    intro a a' haa hrw hds z j r haj hzj hzr
    by_cases hza : z = a
    · subst hza; exact Or.inl hzr
    by_cases hz0 : Φ.mat a z = 0
    · rcases Φ.nonadj_in_tri haj hzj (Ne.symm hza) hz0 with ⟨i, hi, hi'⟩ | ⟨t, -, hat, -, -, hz2⟩
      · -- same fibre: `z` lies only in `j`
        have hsame := Φ.same_of_pair hi hi' (Ne.symm hza)
        obtain ⟨l, hl⟩ := hzr
        exact Or.inl ⟨l, (hsame r l).2 hl⟩
      · rcases hz2 r hzr with rfl | rfl
        · exact Or.inl haj
        · exact Or.inl hat
    · obtain ⟨j1, j2, h1, -, h2, -, hm2⟩ := Φ.twin_nbr_two hrw hds hz0
      rcases hm2 r hzr with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2
  rcases hj with hj | hj
  · exact main u u' huu hrow hdis z j r hj hz hr
  · exact (main u' u (Ne.symm huu) (fun z => (hrow z).symm) (fun j h h' => hdis j h' h) z j r hj hz hr).symm

end FibSys

end QuiverMutation.FeST
