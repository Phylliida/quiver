import QuiverMutation.FeST.ND

/-!
# Exact pairs in fibre systems and in minimal non-decomposable quivers (SURF5c)

An *exact pair* `(x, x', ε)` (`ε = ±1`) consists of two non-adjacent vertices with `S x z = ε * S x' z` for all `z`
(twins for `ε = 1`, anti-twins for `ε = -1`).

* `FibSys.pair_cases`: in a fibre system, an exact pair with a neighbour either lies in one fibre (`ε = 1`), or is
  a crossing pair (`ε = -1`: two common triangles and no others), or the two stars are disjoint.
* `FibSys.pair_nbr_two`: in the disjoint case every common neighbour is saturated by one triangle of each.
* `MND.snd`: every full subquiver on fewer than `n` vertices has a fibre system ("small subquivers are
  decomposable").
* `MND.pair_nbr_le_four`: the vertices of an exact pair have at most four neighbours.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

lemma fin3_third {a b : Fin 3} (hab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := by
  fin_cases a <;> fin_cases b <;> simp at hab <;> decide

namespace FibSys

variable (Φ : FibSys V)

lemma mat_self (x : V) : Φ.mat x x = 0 := by have := Φ.mat_skew' x x; omega

variable [Fintype V]

/-- **Exact pairs in a fibre system.** -/
theorem pair_cases {u u' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (huu : u ≠ u')
    (hrow : ∀ z, Φ.mat u z = ε * Φ.mat u' z) {m : V} (hm : Φ.mat u m ≠ 0) :
    (ε = 1 ∧ ∃ j i, u ∈ Φ.F j i ∧ u' ∈ Φ.F j i) ∨
    (ε = -1 ∧ ∃ s t, t ≠ s ∧ Φ.At u s ∧ Φ.At u' s ∧ Φ.At u t ∧ Φ.At u' t ∧
      (∀ r, Φ.At u r → r = s ∨ r = t) ∧ (∀ r, Φ.At u' r → r = s ∨ r = t) ∧
      (∀ i, ¬ (u ∈ Φ.F s i ∧ u' ∈ Φ.F s i)) ∧ (∀ i, ¬ (u ∈ Φ.F t i ∧ u' ∈ Φ.F t i))) ∨
    (∀ j, Φ.At u j → ¬ Φ.At u' j) := by
  have h0 : Φ.mat u u' = 0 := by rw [hrow, Φ.mat_self, mul_zero]
  have hmu : m ≠ u := by rintro rfl; exact hm (Φ.mat_self m)
  have hmu' : m ≠ u' := fun e => hm (by rw [e, h0])
  have same1 : ∀ j i, u ∈ Φ.F j i → u' ∈ Φ.F j i → ε = 1 := by
    intro j i h1 h2
    have e := Φ.mat_eq_of_same (Φ.same_of_pair h1 h2 huu) m
    have e2 := hrow m
    rcases hε with rfl | rfl
    · rfl
    · exfalso; apply hm; rw [e] at e2 ⊢; linarith
  by_cases h : ∃ j, Φ.At u j ∧ Φ.At u' j
  · obtain ⟨j, hu, hu'⟩ := h
    rcases Φ.nonadj_in_tri hu hu' huu h0 with ⟨i, hi, hi'⟩ | ⟨t, hts, hut, hwt, hu2, hw2⟩
    · exact Or.inl ⟨same1 j i hi hi', j, i, hi, hi'⟩
    · by_cases hs : ∃ i, u ∈ Φ.F j i ∧ u' ∈ Φ.F j i
      · obtain ⟨i, hi, hi'⟩ := hs; exact Or.inl ⟨same1 j i hi hi', j, i, hi, hi'⟩
      by_cases ht : ∃ i, u ∈ Φ.F t i ∧ u' ∈ Φ.F t i
      · obtain ⟨i, hi, hi'⟩ := ht; exact Or.inl ⟨same1 t i hi hi', t, i, hi, hi'⟩
      push Not at hs ht
      have ca := Φ.cross_anti hts hu hu' hut hwt huu hu2 hw2 (fun i h => hs i h.1 h.2)
        (fun i h => ht i h.1 h.2) m hmu hmu'
      have e2 := hrow m
      have hεm : ε = -1 := by
        rcases hε with rfl | rfl
        · exfalso; apply hm; rw [ca] at e2; linarith
        · rfl
      exact Or.inr (Or.inl ⟨hεm, j, t, hts, hu, hu', hut, hwt, hu2, hw2, fun i h => hs i h.1 h.2,
        fun i h => ht i h.1 h.2⟩)
  · push Not at h; exact Or.inr (Or.inr h)

/-- In the disjoint case, a common neighbour lies in exactly one triangle with `u` and one with `u'`. -/
lemma pair_nbr_two {u u' : V} {ε : ℤ} (hrow : ∀ z, Φ.mat u z = ε * Φ.mat u' z)
    (hdis : ∀ j, Φ.At u j → ¬ Φ.At u' j) {m : V} (hm : Φ.mat u m ≠ 0) :
    ∃ j j', Φ.At u j ∧ Φ.At m j ∧ Φ.At u' j' ∧ Φ.At m j' ∧ j ≠ j' ∧ ∀ r, Φ.At m r → r = j ∨ r = j' := by
  obtain ⟨j, hj1, hj2⟩ := Φ.exists_at_of_ne hm
  have hm' : Φ.mat u' m ≠ 0 := by
    intro e; apply hm; rw [hrow, e, mul_zero]
  obtain ⟨j', hj'1, hj'2⟩ := Φ.exists_at_of_ne hm'
  have hjj : j ≠ j' := fun e => hdis j hj1 (e ▸ hj'1)
  refine ⟨j, j', hj1, hj2, hj'1, hj'2, hjj, fun r hr => ?_⟩
  rcases Φ.at_two hj2 hj'2 hr with e | e | e
  · exact absurd e hjj
  · exact Or.inl e.symm
  · exact Or.inr e.symm

/-- A vertex in exactly two triangles, sharing both with a vertex `u'` in singleton fibres, has at most four
neighbours. -/
lemma card_nbr_le_four_of_cross {u u' : V} {s t : Φ.J} (hts : t ≠ s) (hus : Φ.At u s) (hu's : Φ.At u' s)
    (hut : Φ.At u t) (hu't : Φ.At u' t) (hu2 : ∀ r, Φ.At u r → r = s ∨ r = t)
    (hns : ∀ i, ¬ (u ∈ Φ.F s i ∧ u' ∈ Φ.F s i)) (hnt : ∀ i, ¬ (u ∈ Φ.F t i ∧ u' ∈ Φ.F t i))
    (h0 : Φ.mat u u' = 0) : (Φ.nbr u).card ≤ 4 := by
  -- in each of `s, t` the neighbours of `u` lie in the third fibre
  have third : ∀ r, r = s ∨ r = t → ∃ c, ∀ z, z ≠ u → z ≠ u' → ∀ k, z ∈ Φ.F r k → k = c := by
    intro r hr
    have hur : Φ.At u r := by rcases hr with rfl | rfl; exacts [hus, hut]
    have hu'r : Φ.At u' r := by rcases hr with rfl | rfl; exacts [hu's, hu't]
    have hn : ∀ i, ¬ (u ∈ Φ.F r i ∧ u' ∈ Φ.F r i) := by rcases hr with rfl | rfl; exacts [hns, hnt]
    obtain ⟨a, ha⟩ := hur; obtain ⟨b, hb⟩ := hu'r
    have hab : a ≠ b := by rintro rfl; exact hn a ⟨ha, hb⟩
    have hr' : ∃ r', r' ≠ r ∧ Φ.At u r' := by
      rcases hr with rfl | rfl
      · exact ⟨t, hts, hut⟩
      · exact ⟨s, Ne.symm hts, hus⟩
    obtain ⟨r', hr'r, ⟨a', ha'⟩⟩ := hr'
    have hsa : Φ.F r a = {u} := Φ.card_one_of_two (Ne.symm hr'r) ha ha'
    have hr'' : ∃ r', r' ≠ r ∧ Φ.At u' r' := by
      rcases hr with rfl | rfl
      · exact ⟨t, hts, hu't⟩
      · exact ⟨s, Ne.symm hts, hu's⟩
    obtain ⟨r'', hr''r, ⟨b', hb'⟩⟩ := hr''
    have hsb : Φ.F r b = {u'} := Φ.card_one_of_two (Ne.symm hr''r) hb hb'
    obtain ⟨c, -, -, hc⟩ := fin3_third hab
    refine ⟨c, fun z hzu hzu' k hk => ?_⟩
    rcases hc k with rfl | rfl | rfl
    · rw [hsa, Finset.mem_singleton] at hk; exact absurd hk hzu
    · rw [hsb, Finset.mem_singleton] at hk; exact absurd hk hzu'
    · rfl
  obtain ⟨cs, hcs⟩ := third s (Or.inl rfl)
  obtain ⟨ct, hct⟩ := third t (Or.inr rfl)
  have sub : Φ.nbr u ⊆ Φ.F s cs ∪ Φ.F t ct := by
    intro z hz
    have hz' : Φ.mat u z ≠ 0 := (Finset.mem_filter.1 hz).2
    have hzu : z ≠ u := by rintro rfl; exact hz' (Φ.mat_self z)
    have hzu' : z ≠ u' := by rintro rfl; exact hz' h0
    obtain ⟨r, hr, ⟨k, hk⟩⟩ := Φ.exists_at_of_ne hz'
    rcases hu2 r hr with rfl | rfl
    · exact Finset.mem_union_left _ (hcs z hzu hzu' k hk ▸ hk)
    · exact Finset.mem_union_right _ (hct z hzu hzu' k hk ▸ hk)
  calc (Φ.nbr u).card ≤ (Φ.F s cs ∪ Φ.F t ct).card := Finset.card_le_card sub
    _ ≤ (Φ.F s cs).card + (Φ.F t ct).card := Finset.card_union_le _ _
    _ ≤ 4 := by have := Φ.card_le s cs; have := Φ.card_le t ct; omega


/-- The contribution of a triangle to the row of one of its vertices. -/
lemma contrib_row {j : Φ.J} {k : Fin 3} {w : V} (hw : w ∈ Φ.F j k) (x : V) :
    Φ.contrib j w x = ind01 (x ∈ Φ.F j (k + 1)) - ind01 (x ∈ Φ.F j (k + 2)) := by
  by_cases hx : ∃ l, x ∈ Φ.F j l
  · obtain ⟨l, hl⟩ := hx
    rw [Φ.contrib_eval hw hl]
    have e1 : x ∈ Φ.F j (k + 1) ↔ l = k + 1 := (Φ.mem_iff_of_singleton hl (k + 1)).trans eq_comm
    have e2 : x ∈ Φ.F j (k + 2) ↔ l = k + 2 := (Φ.mem_iff_of_singleton hl (k + 2)).trans eq_comm
    unfold ind01
    simp only [e1, e2]
    fin_cases k <;> fin_cases l <;> decide
  · push Not at hx
    rw [Φ.contrib_of_not_mem' hx w]
    unfold ind01; rw [if_neg (hx _), if_neg (hx _)]; rfl

/-- A vertex in a two-element fibre lies in no other triangle. -/
lemma only_of_mate {x x' : V} {t : Φ.J} {k : Fin 3} (hx : x ∈ Φ.F t k) (hx' : x' ∈ Φ.F t k) (hne : x ≠ x') :
    ∀ r l, x ∈ Φ.F r l → r = t := by
  intro r l hl
  by_contra hr
  have hc := Φ.single t r k l x (Ne.symm hr) hx hl
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc
  rw [hy, Finset.mem_singleton] at hx hx'; exact hne (hx.trans hx'.symm)

/-- The row of a vertex lying in only one triangle. -/
lemma mat_of_only {x : V} {t : Φ.J} (ho : ∀ r l, x ∈ Φ.F r l → r = t) (y : V) :
    Φ.mat x y = Φ.contrib t x y := by
  rw [mat_eq_sum, Finset.sum_eq_single t]
  · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => hr (ho r l hl)) y
  · intro h; exact absurd (Finset.mem_univ t) h

lemma contrib_same {r : Φ.J} {x o : V} {a : Fin 3} (hx : x ∈ Φ.F r a) (ho : o ∈ Φ.F r a) :
    Φ.contrib r x o = 0 := by
  rw [Φ.contrib_eval hx ho]; fin_cases a <;> decide

/-- In a triangle with three distinct fibres, `x`'s contributions to the other two are opposite. -/
lemma contrib_third {r : Φ.J} {x p o : V} {a b c : Fin 3} (hx : x ∈ Φ.F r a) (hp : p ∈ Φ.F r b)
    (ho : o ∈ Φ.F r c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Φ.contrib r x o = -Φ.contrib r x p := by
  rw [Φ.contrib_eval hx ho, Φ.contrib_eval hx hp]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢

lemma mem_of_contrib_pos {t : Φ.J} {k : Fin 3} {x o : V} (hx : x ∈ Φ.F t k) (h : 0 < Φ.contrib t x o) :
    o ∈ Φ.F t (k + 1) := by
  rw [Φ.contrib_row hx] at h
  unfold ind01 at h
  by_contra hn; rw [if_neg hn] at h; split_ifs at h <;> omega

lemma mem_of_contrib_neg {t : Φ.J} {k : Fin 3} {x o : V} (hx : x ∈ Φ.F t k) (h : Φ.contrib t x o < 0) :
    o ∈ Φ.F t (k + 2) := by
  rw [Φ.contrib_row hx] at h
  unfold ind01 at h
  by_contra hn; rw [if_neg hn] at h; split_ifs at h <;> omega

/-- Two neighbours with the same entry of a vertex with a fibre-mate lie in one fibre. -/
lemma same_fibre_of_mate {x x' o o' : V} {t : Φ.J} {k : Fin 3} (hx : x ∈ Φ.F t k) (hx' : x' ∈ Φ.F t k)
    (hne : x ≠ x') {σ : ℤ} (hσ : σ ≠ 0) (ho : Φ.mat x o = σ) (ho' : Φ.mat x o' = σ) :
    ∃ l, o ∈ Φ.F t l ∧ o' ∈ Φ.F t l := by
  have only := Φ.only_of_mate hx hx' hne
  rw [Φ.mat_of_only only] at ho ho'
  rcases lt_or_gt_of_ne hσ with hn | hp
  · exact ⟨k + 2, Φ.mem_of_contrib_neg hx (ho ▸ hn), Φ.mem_of_contrib_neg hx (ho' ▸ hn)⟩
  · exact ⟨k + 1, Φ.mem_of_contrib_pos hx (ho ▸ hp), Φ.mem_of_contrib_pos hx (ho' ▸ hp)⟩

/-- Two neighbours with the same entry of a vertex with a crossing partner lie in one fibre. -/
lemma same_fibre_of_cross {x p : V} {s t : Φ.J} (hts : t ≠ s) (hxs : Φ.At x s) (hps : Φ.At p s)
    (hxt : Φ.At x t) (hpt : Φ.At p t) (hx2 : ∀ r, Φ.At x r → r = s ∨ r = t)
    (hns : ∀ i, ¬ (x ∈ Φ.F s i ∧ p ∈ Φ.F s i)) (hnt : ∀ i, ¬ (x ∈ Φ.F t i ∧ p ∈ Φ.F t i))
    (h0 : Φ.mat x p = 0) {σ : ℤ} (hσ : σ ≠ 0) {o o' : V} (hop : o ≠ p) (ho'p : o' ≠ p)
    (ho : Φ.mat x o = σ) (ho' : Φ.mat x o' = σ) : ∃ r l, o ∈ Φ.F r l ∧ o' ∈ Φ.F r l := by
  have hxs1 : ∀ i, x ∈ Φ.F s i → Φ.F s i = {x} := fun i hi => by
    obtain ⟨l, hl⟩ := hxt; exact Φ.card_one_of_two (Ne.symm hts) hi hl
  have hxt1 : ∀ i, x ∈ Φ.F t i → Φ.F t i = {x} := fun i hi => by
    obtain ⟨l, hl⟩ := hxs; exact Φ.card_one_of_two hts hi hl
  have hps1 : ∀ i, p ∈ Φ.F s i → Φ.F s i = {p} := fun i hi => by
    obtain ⟨l, hl⟩ := hpt; exact Φ.card_one_of_two (Ne.symm hts) hi hl
  have hpt1 : ∀ i, p ∈ Φ.F t i → Φ.F t i = {p} := fun i hi => by
    obtain ⟨l, hl⟩ := hps; exact Φ.card_one_of_two hts hi hl
  have hother : ∀ r, r ≠ s → r ≠ t → ∀ l, x ∉ Φ.F r l := fun r h1 h2 l hl => by
    rcases hx2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]
  have e0 := Φ.mat_eq_two (Ne.symm hts) hother p
  rw [h0] at e0
  -- in each triangle, a neighbour `o ≠ p` lies in the third fibre, with contribution `-contrib r x p`
  have third : ∀ r, r = s ∨ r = t → ∀ z, z ≠ p → z ≠ x → ∀ l, z ∈ Φ.F r l →
      Φ.contrib r x z = -Φ.contrib r x p ∧ ∀ z' l', z' ≠ p → z' ≠ x → z' ∈ Φ.F r l' → l' = l := by
    intro r hr z hzp hzx l hl
    obtain ⟨a, ha⟩ : Φ.At x r := by rcases hr with rfl | rfl; exacts [hxs, hxt]
    obtain ⟨b, hb⟩ : Φ.At p r := by rcases hr with rfl | rfl; exacts [hps, hpt]
    have hab : a ≠ b := by
      rintro rfl; rcases hr with rfl | rfl; exacts [hns a ⟨ha, hb⟩, hnt a ⟨ha, hb⟩]
    have xa : Φ.F r a = {x} := by rcases hr with rfl | rfl; exacts [hxs1 a ha, hxt1 a ha]
    have pb : Φ.F r b = {p} := by rcases hr with rfl | rfl; exacts [hps1 b hb, hpt1 b hb]
    have hla : l ≠ a := by rintro rfl; rw [xa, Finset.mem_singleton] at hl; exact hzx hl
    have hlb : l ≠ b := by rintro rfl; rw [pb, Finset.mem_singleton] at hl; exact hzp hl
    refine ⟨Φ.contrib_third ha hb hl hab (Ne.symm hla) (Ne.symm hlb), fun z' l' hz'p hz'x hl' => ?_⟩
    have hl'a : l' ≠ a := by rintro rfl; rw [xa, Finset.mem_singleton] at hl'; exact hz'x hl'
    have hl'b : l' ≠ b := by rintro rfl; rw [pb, Finset.mem_singleton] at hl'; exact hz'p hl'
    obtain ⟨c, -, -, hc⟩ := fin3_third hab
    have e1 : l = c := by rcases hc l with h | h | h; exacts [absurd h hla, absurd h hlb, h]
    have e2 : l' = c := by rcases hc l' with h | h | h; exacts [absurd h hl'a, absurd h hl'b, h]
    exact e2.trans e1.symm
  have where_ : ∀ z, z ≠ p → Φ.mat x z = σ →
      (Φ.At z s ∧ ¬ Φ.At z t ∧ σ = -Φ.contrib s x p) ∨ (Φ.At z t ∧ ¬ Φ.At z s ∧ σ = -Φ.contrib t x p) := by
    intro z hzp hz
    have hzx : z ≠ x := by rintro rfl; rw [Φ.mat_self] at hz; exact hσ hz.symm
    rw [Φ.mat_eq_two (Ne.symm hts) hother z] at hz
    have cs : (Φ.At z s → Φ.contrib s x z = -Φ.contrib s x p) ∧ (¬ Φ.At z s → Φ.contrib s x z = 0) :=
      ⟨fun ⟨l, hl⟩ => (third s (Or.inl rfl) z hzp hzx l hl).1,
       fun hn => Φ.contrib_of_not_mem' (fun l hl => hn ⟨l, hl⟩) x⟩
    have ct : (Φ.At z t → Φ.contrib t x z = -Φ.contrib t x p) ∧ (¬ Φ.At z t → Φ.contrib t x z = 0) :=
      ⟨fun ⟨l, hl⟩ => (third t (Or.inr rfl) z hzp hzx l hl).1,
       fun hn => Φ.contrib_of_not_mem' (fun l hl => hn ⟨l, hl⟩) x⟩
    by_cases hs : Φ.At z s <;> by_cases ht : Φ.At z t
    · exfalso; rw [cs.1 hs, ct.1 ht] at hz; exact hσ (by linarith)
    · left; refine ⟨hs, ht, ?_⟩; rw [cs.1 hs, ct.2 ht] at hz; linarith
    · right; refine ⟨ht, hs, ?_⟩; rw [cs.2 hs, ct.1 ht] at hz; linarith
    · exfalso; rw [cs.2 hs, ct.2 ht] at hz; exact hσ (by linarith)
  have hox : o ≠ x := by rintro rfl; rw [Φ.mat_self] at ho; exact hσ ho.symm
  have ho'x : o' ≠ x := by rintro rfl; rw [Φ.mat_self] at ho'; exact hσ ho'.symm
  have fin : ∀ r, r = s ∨ r = t → Φ.At o r → Φ.At o' r → ∃ r l, o ∈ Φ.F r l ∧ o' ∈ Φ.F r l := by
    intro r hr ⟨l, hl⟩ ⟨l', hl'⟩
    have := (third r hr o hop hox l hl).2 o' l' ho'p ho'x hl'
    rw [this] at hl'; exact ⟨r, l, hl, hl'⟩
  rcases where_ o hop ho with ⟨h1, -, e1⟩ | ⟨h1, -, e1⟩ <;>
    rcases where_ o' ho'p ho' with ⟨h2, -, e2⟩ | ⟨h2, -, e2⟩
  · exact fin s (Or.inl rfl) h1 h2
  · exfalso; apply hσ; linarith
  · exfalso; apply hσ; linarith
  · exact fin t (Or.inr rfl) h1 h2

/-- Two neighbours with the same entry of a vertex `x` lie in one fibre, if `x` shares a triangle with a
non-adjacent vertex `w`. -/
lemma same_fibre_of_nonadj {x w : V} {j : Φ.J} (hxj : Φ.At x j) (hwj : Φ.At w j) (hxw : x ≠ w)
    (h0 : Φ.mat x w = 0) {σ : ℤ} (hσ : σ ≠ 0) {o o' : V} (hop : o ≠ w) (ho'p : o' ≠ w)
    (ho : Φ.mat x o = σ) (ho' : Φ.mat x o' = σ) : ∃ r l, o ∈ Φ.F r l ∧ o' ∈ Φ.F r l := by
  rcases Φ.nonadj_in_tri hxj hwj hxw h0 with ⟨i, hi, hi'⟩ | ⟨t, htj, hxt, hwt, hx2, -⟩
  · obtain ⟨l, h1, h2⟩ := Φ.same_fibre_of_mate hi hi' hxw hσ ho ho'; exact ⟨j, l, h1, h2⟩
  · by_cases hs : ∃ i, x ∈ Φ.F j i ∧ w ∈ Φ.F j i
    · obtain ⟨i, hi, hi'⟩ := hs
      obtain ⟨l, h1, h2⟩ := Φ.same_fibre_of_mate hi hi' hxw hσ ho ho'; exact ⟨j, l, h1, h2⟩
    by_cases ht : ∃ i, x ∈ Φ.F t i ∧ w ∈ Φ.F t i
    · obtain ⟨i, hi, hi'⟩ := ht
      obtain ⟨l, h1, h2⟩ := Φ.same_fibre_of_mate hi hi' hxw hσ ho ho'; exact ⟨t, l, h1, h2⟩
    push Not at hs ht
    exact Φ.same_fibre_of_cross htj hxj hwj hxt hwt hx2 (fun i h => hs i h.1 h.2) (fun i h => ht i h.1 h.2)
      h0 hσ hop ho'p ho ho'

/-- Two non-adjacent vertices of one triangle have rows equal or opposite (off themselves). -/
lemma nonadj_rel {p w : V} {j : Φ.J} (hpj : Φ.At p j) (hwj : Φ.At w j) (hpw : p ≠ w) (h0 : Φ.mat p w = 0) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ z, z ≠ p → z ≠ w → Φ.mat w z = δ * Φ.mat p z := by
  have same : ∀ r i, p ∈ Φ.F r i → w ∈ Φ.F r i →
      ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ z, z ≠ p → z ≠ w → Φ.mat w z = δ * Φ.mat p z := by
    intro r i h1 h2
    exact ⟨1, Or.inl rfl, fun z _ _ => by rw [one_mul, Φ.mat_eq_of_same (Φ.same_of_pair h1 h2 hpw) z]⟩
  rcases Φ.nonadj_in_tri hpj hwj hpw h0 with ⟨i, hi, hi'⟩ | ⟨t, htj, hpt, hwt, hp2, hw2⟩
  · exact same j i hi hi'
  · by_cases hs : ∃ i, p ∈ Φ.F j i ∧ w ∈ Φ.F j i
    · obtain ⟨i, hi, hi'⟩ := hs; exact same j i hi hi'
    by_cases ht : ∃ i, p ∈ Φ.F t i ∧ w ∈ Φ.F t i
    · obtain ⟨i, hi, hi'⟩ := ht; exact same t i hi hi'
    push Not at hs ht
    exact ⟨-1, Or.inr rfl, fun z hzp hzw => by
      rw [Φ.cross_anti htj hpj hwj hpt hwt hpw hp2 hw2 (fun i h => hs i h.1 h.2) (fun i h => ht i h.1 h.2) z
        hzp hzw]; ring⟩

/-- In the disjoint case, a non-neighbour `w` of `p` adjacent to a common neighbour is a mate or crossing
partner of `p` or `q`: its row is `±` the row of `p` (off `w, p, q`). -/
lemma disj_rel {p q c w : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hrow : ∀ z, Φ.mat p z = ε * Φ.mat q z)
    (hdis : ∀ j, Φ.At p j → ¬ Φ.At q j) (hc : Φ.mat p c ≠ 0) (hcw : Φ.mat c w ≠ 0) (hwp : w ≠ p) (hwq : w ≠ q)
    (hpw : Φ.mat p w = 0) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ z, z ≠ w → z ≠ p → z ≠ q → Φ.mat w z = δ * Φ.mat p z := by
  obtain ⟨j, j', hpj, hcj, hqj', hcj', -, hc2⟩ := Φ.pair_nbr_two hrow hdis hc
  obtain ⟨r, hcr, hwr⟩ := Φ.exists_at_of_ne hcw
  rcases hc2 r hcr with rfl | rfl
  · obtain ⟨δ, hδ, e⟩ := Φ.nonadj_rel hpj hwr hwp.symm hpw
    exact ⟨δ, hδ, fun z h1 h2 _ => e z h2 h1⟩
  · have hqw : Φ.mat q w = 0 := by
      have := hrow w; rw [hpw] at this; rcases hε with rfl | rfl <;> linarith
    obtain ⟨δ, hδ, e⟩ := Φ.nonadj_rel hqj' hwr hwq.symm hqw
    refine ⟨δ * ε, by rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num,
      fun z h1 _ h3 => ?_⟩
    rw [e z h3 h1, hrow z]
    have : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    calc δ * Φ.mat q z = δ * ((ε * ε) * Φ.mat q z) := by rw [this, one_mul]
      _ = δ * ε * (ε * Φ.mat q z) := by ring

/-- A vertex cannot share triangles with two distinct exact partners. -/
lemma two_partners {p r1 r2 : V} {e1 e2 : ℤ} (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (h1 : p ≠ r1) (h2 : p ≠ r2) (h12 : r1 ≠ r2)
    (hr1 : ∀ z, Φ.mat p z = e1 * Φ.mat r1 z) (hr2 : ∀ z, Φ.mat p z = e2 * Φ.mat r2 z) {c : V}
    (hc : Φ.mat p c ≠ 0) (s1 : ∃ j, Φ.At p j ∧ Φ.At r1 j) (s2 : ∃ j, Φ.At p j ∧ Φ.At r2 j) : False := by
  obtain ⟨j1, a1, b1⟩ := s1
  obtain ⟨j2, a2, b2⟩ := s2
  rcases Φ.pair_cases he1 h1 hr1 hc with ⟨-, t, k, hpt, hrt⟩ | ⟨he1', s, t, hts, ps, rs, pt, rt, hp2, hr2', -, -⟩ |
      hd1
  · have only := Φ.only_of_mate hpt hrt h1
    rcases Φ.pair_cases he2 h2 hr2 hc with ⟨-, t', k', hpt', hrt'⟩ | ⟨-, s', t'', hts', ps', -, pt', -⟩ | hd2
    · have e := only t' k' hpt'; subst e
      have e := Φ.mem_unique hpt hpt'; subst e
      have sub : ({p, r1, r2} : Finset V) ⊆ Φ.F t' k := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have c3 : ({p, r1, r2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h12]
      have := Finset.card_le_card sub; have := Φ.card_le t' k; omega
    · obtain ⟨l, hl⟩ := ps'; obtain ⟨l', hl'⟩ := pt'
      exact hts' ((only t'' l' hl').trans (only s' l hl).symm)
    · exact hd2 j2 a2 b2
  · rcases Φ.pair_cases he2 h2 hr2 hc with ⟨-, t', k', hpt', hrt'⟩ | ⟨he2', s', t'', hts', ps', r2s', pt', r2t',
        hp2', hr22, -, -⟩ | hd2
    · have only := Φ.only_of_mate hpt' hrt' h2
      obtain ⟨l, hl⟩ := ps; obtain ⟨l', hl'⟩ := pt
      exact hts ((only t l' hl').trans (only s l hl).symm)
    · -- `r1, r2` are both anti-twins of `p`, hence twins, but lie together in the singleton fibres of `s, t`
      have hr12 : ∀ z, Φ.mat r1 z = 1 * Φ.mat r2 z := by
        intro z; have a := hr1 z; have b := hr2 z; rw [he1'] at a; rw [he2'] at b; linarith
      have r2s : Φ.At r2 s := by
        rcases hp2' s ps with rfl | rfl; exacts [r2s', r2t']
      have r2t : Φ.At r2 t := by
        rcases hp2' t pt with rfl | rfl; exacts [r2s', r2t']
      have hcr1 : Φ.mat r1 c ≠ 0 := by intro e; apply hc; rw [hr1, e, mul_zero]
      rcases Φ.pair_cases (Or.inl rfl) h12 hr12 hcr1 with ⟨-, t3, k3, x1, x2⟩ | ⟨e, -⟩ | hd3
      · have only := Φ.only_of_mate x1 x2 h12
        obtain ⟨l, hl⟩ := rs; obtain ⟨l', hl'⟩ := rt
        exact hts ((only t l' hl').trans (only s l hl).symm)
      · norm_num at e
      · exact hd3 s rs r2s
    · exact hd2 j2 a2 b2
  · exact hd1 j1 a1 b1

/-- A vertex has at most two pairwise non-adjacent neighbours in one triangle. -/
lemma nonadj_in_tri_le_two {c : V} {r : Φ.J} (U : Finset V) (hU : ∀ u ∈ U, Φ.mat c u ≠ 0 ∧ Φ.At u r)
    (hpw : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → Φ.mat u u' = 0) (hcr : Φ.At c r) : U.card ≤ 2 := by
  obtain ⟨a, ha⟩ := hcr
  by_contra hlt; push Not at hlt
  obtain ⟨u1, h1, u2, h2, u3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 hlt
  have pos : ∀ u ∈ U, ∃ l, l ≠ a ∧ u ∈ Φ.F r l := by
    intro u hu
    obtain ⟨hcu, ⟨l, hl⟩⟩ := hU u hu
    refine ⟨l, ?_, hl⟩
    rintro rfl
    exact hcu (by
      have := Φ.mat_eq_of_same (Φ.same_of_pair ha hl (by rintro rfl; exact hcu (Φ.mat_self c))) u
      rw [this, Φ.mat_self])
  obtain ⟨l1, a1, m1⟩ := pos u1 h1
  obtain ⟨l2, a2, m2⟩ := pos u2 h2
  obtain ⟨l3, a3, m3⟩ := pos u3 h3
  -- two of them in distinct fibres are a crossing pair, hence in singleton fibres
  have sing : ∀ (u v : V) (lu lv : Fin 3), u ∈ Φ.F r lu → v ∈ Φ.F r lv → lu ≠ lv → u ≠ v →
      Φ.mat u v = 0 → Φ.F r lu = {u} := by
    intro u v lu lv hu hv hl huv h0
    rcases Φ.nonadj_in_tri ⟨lu, hu⟩ ⟨lv, hv⟩ huv h0 with ⟨i, hi, hi'⟩ | ⟨t, htr, ⟨k, hk⟩, -, -, -⟩
    · exact absurd ((Φ.mem_unique hu hi).trans (Φ.mem_unique hv hi').symm) hl
    · exact Φ.card_one_of_two (Ne.symm htr) hu hk
  have notall : ¬ (l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3) := by
    revert a1 a2 a3; fin_cases a <;> fin_cases l1 <;> fin_cases l2 <;> fin_cases l3 <;> simp
  by_cases e12 : l1 = l2
  · subst e12
    by_cases e13 : l1 = l3
    · subst e13
      have sub : ({u1, u2, u3} : Finset V) ⊆ Φ.F r l1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have c3 : ({u1, u2, u3} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have := Finset.card_le_card sub; have := Φ.card_le r l1; omega
    · have := sing u1 u3 l1 l3 m1 m3 e13 h13 (hpw u1 h1 u3 h3 h13)
      rw [this, Finset.mem_singleton] at m2; exact h12 m2.symm
  · by_cases e13 : l1 = l3
    · subst e13
      have := sing u1 u2 l1 l2 m1 m2 e12 h12 (hpw u1 h1 u2 h2 h12)
      rw [this, Finset.mem_singleton] at m3; exact h13 m3.symm
    · have e23 : l2 = l3 := by by_contra e23; exact notall ⟨e12, e13, e23⟩
      subst e23
      have := sing u2 u1 l2 l1 m2 m1 (Ne.symm e12) (Ne.symm h12) (hpw u2 h2 u1 h1 (Ne.symm h12))
      rw [this, Finset.mem_singleton] at m3; exact h23 m3.symm

/-- A vertex has at most four pairwise non-adjacent neighbours. -/
lemma nonadj_nbrs_le_four {c : V} (U : Finset V) (hU : ∀ u ∈ U, Φ.mat c u ≠ 0)
    (hpw : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → Φ.mat u u' = 0) : U.card ≤ 4 := by
  set T := Finset.univ.filter (fun j : Φ.J => ∃ i, c ∈ Φ.F j i) with hT
  have hT2 : T.card ≤ 2 := Φ.card_tri_le c
  have sub : U ⊆ T.biUnion (fun r => U.filter (fun u => Φ.At u r)) := by
    intro u hu
    obtain ⟨r, hcr, hur⟩ := Φ.exists_at_of_ne (hU u hu)
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcr⟩,
      Finset.mem_filter.2 ⟨hu, hur⟩⟩
  have piece : ∀ r ∈ T, (U.filter (fun u => Φ.At u r)).card ≤ 2 := by
    intro r hr
    refine Φ.nonadj_in_tri_le_two _ (fun u hu => ?_) (fun u hu u' hu' h => hpw u (Finset.mem_filter.1 hu).1 u'
      (Finset.mem_filter.1 hu').1 h) (Finset.mem_filter.1 hr).2
    exact ⟨hU u (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
  calc U.card ≤ (T.biUnion (fun r => U.filter (fun u => Φ.At u r))).card := Finset.card_le_card sub
    _ ≤ ∑ r ∈ T, (U.filter (fun u => Φ.At u r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, 2 := Finset.sum_le_sum piece
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 := by omega

/-- **Crossing gadget**: for a crossing pair `x, p` (in `s, t`), the other vertices of `s` resp. `t` form one fibre,
each neighbour `z` of `x` lies in exactly one of `s, t`, and its entry is minus the entry of `x` towards `p` there. -/
lemma cross_where {x p : V} {s t : Φ.J} (hts : t ≠ s) (hxs : Φ.At x s) (hps : Φ.At p s)
    (hxt : Φ.At x t) (hpt : Φ.At p t) (hx2 : ∀ r, Φ.At x r → r = s ∨ r = t)
    (hns : ∀ i, ¬ (x ∈ Φ.F s i ∧ p ∈ Φ.F s i)) (hnt : ∀ i, ¬ (x ∈ Φ.F t i ∧ p ∈ Φ.F t i))
    (h0 : Φ.mat x p = 0) :
    Φ.contrib s x p = -Φ.contrib t x p ∧
    (∀ r, r = s ∨ r = t → ∀ z z' l l', z ≠ p → z ≠ x → z' ≠ p → z' ≠ x → z ∈ Φ.F r l → z' ∈ Φ.F r l' → l = l') ∧
    ∀ z, z ≠ p → Φ.mat x z ≠ 0 →
      (Φ.At z s ∧ ¬ Φ.At z t ∧ Φ.mat x z = -Φ.contrib s x p) ∨
      (Φ.At z t ∧ ¬ Φ.At z s ∧ Φ.mat x z = -Φ.contrib t x p) := by
  have hxs1 : ∀ i, x ∈ Φ.F s i → Φ.F s i = {x} := fun i hi => by
    obtain ⟨l, hl⟩ := hxt; exact Φ.card_one_of_two (Ne.symm hts) hi hl
  have hxt1 : ∀ i, x ∈ Φ.F t i → Φ.F t i = {x} := fun i hi => by
    obtain ⟨l, hl⟩ := hxs; exact Φ.card_one_of_two hts hi hl
  have hps1 : ∀ i, p ∈ Φ.F s i → Φ.F s i = {p} := fun i hi => by
    obtain ⟨l, hl⟩ := hpt; exact Φ.card_one_of_two (Ne.symm hts) hi hl
  have hpt1 : ∀ i, p ∈ Φ.F t i → Φ.F t i = {p} := fun i hi => by
    obtain ⟨l, hl⟩ := hps; exact Φ.card_one_of_two hts hi hl
  have hother : ∀ r, r ≠ s → r ≠ t → ∀ l, x ∉ Φ.F r l := fun r h1 h2 l hl => by
    rcases hx2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]
  have e0 := Φ.mat_eq_two (Ne.symm hts) hother p
  rw [h0] at e0
  have third : ∀ r, r = s ∨ r = t → ∀ z, z ≠ p → z ≠ x → ∀ l, z ∈ Φ.F r l →
      Φ.contrib r x z = -Φ.contrib r x p ∧ ∀ z' l', z' ≠ p → z' ≠ x → z' ∈ Φ.F r l' → l' = l := by
    intro r hr z hzp hzx l hl
    obtain ⟨a, ha⟩ : Φ.At x r := by rcases hr with rfl | rfl; exacts [hxs, hxt]
    obtain ⟨b, hb⟩ : Φ.At p r := by rcases hr with rfl | rfl; exacts [hps, hpt]
    have hab : a ≠ b := by
      rintro rfl; rcases hr with rfl | rfl; exacts [hns a ⟨ha, hb⟩, hnt a ⟨ha, hb⟩]
    have xa : Φ.F r a = {x} := by rcases hr with rfl | rfl; exacts [hxs1 a ha, hxt1 a ha]
    have pb : Φ.F r b = {p} := by rcases hr with rfl | rfl; exacts [hps1 b hb, hpt1 b hb]
    have hla : l ≠ a := by rintro rfl; rw [xa, Finset.mem_singleton] at hl; exact hzx hl
    have hlb : l ≠ b := by rintro rfl; rw [pb, Finset.mem_singleton] at hl; exact hzp hl
    refine ⟨Φ.contrib_third ha hb hl hab (Ne.symm hla) (Ne.symm hlb), fun z' l' hz'p hz'x hl' => ?_⟩
    have hl'a : l' ≠ a := by rintro rfl; rw [xa, Finset.mem_singleton] at hl'; exact hz'x hl'
    have hl'b : l' ≠ b := by rintro rfl; rw [pb, Finset.mem_singleton] at hl'; exact hz'p hl'
    obtain ⟨c, -, -, hc⟩ := fin3_third hab
    have e1 : l = c := by rcases hc l with h | h | h; exacts [absurd h hla, absurd h hlb, h]
    have e2 : l' = c := by rcases hc l' with h | h | h; exacts [absurd h hl'a, absurd h hl'b, h]
    exact e2.trans e1.symm
  refine ⟨by linarith, fun r hr z z' l l' h1 h2 h3 h4 hz hz' => ((third r hr z h1 h2 l hz).2 z' l' h3 h4 hz').symm,
    fun z hzp hz => ?_⟩
  have hzx : z ≠ x := by rintro rfl; exact hz (Φ.mat_self z)
  rw [Φ.mat_eq_two (Ne.symm hts) hother z] at hz ⊢
  have cs : (Φ.At z s → Φ.contrib s x z = -Φ.contrib s x p) ∧ (¬ Φ.At z s → Φ.contrib s x z = 0) :=
    ⟨fun ⟨l, hl⟩ => (third s (Or.inl rfl) z hzp hzx l hl).1,
     fun hn => Φ.contrib_of_not_mem' (fun l hl => hn ⟨l, hl⟩) x⟩
  have ct : (Φ.At z t → Φ.contrib t x z = -Φ.contrib t x p) ∧ (¬ Φ.At z t → Φ.contrib t x z = 0) :=
    ⟨fun ⟨l, hl⟩ => (third t (Or.inr rfl) z hzp hzx l hl).1,
     fun hn => Φ.contrib_of_not_mem' (fun l hl => hn ⟨l, hl⟩) x⟩
  by_cases hs : Φ.At z s <;> by_cases ht : Φ.At z t
  · exfalso; rw [cs.1 hs, ct.1 ht] at hz; exact hz (by linarith)
  · left; refine ⟨hs, ht, ?_⟩; rw [cs.1 hs, ct.2 ht]; ring
  · right; refine ⟨ht, hs, ?_⟩; rw [cs.2 hs, ct.1 ht]; ring
  · exfalso; rw [cs.2 hs, ct.2 ht] at hz; exact hz (by ring)

end FibSys

variable [Fintype V]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- **Small subquivers are decomposable**: a fibre system of the full subquiver on any vertex set with fewer
than `n` elements. -/
lemma snd (P : Finset V) (hP : P.card < Fintype.card V) :
    ∃ Θ : FibSys V, (∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v) ∧ (∀ j i z, z ∉ P → z ∉ Θ.F j i) ∧
      ∀ u z, z ∉ P → Θ.mat u z = 0 := by
  obtain ⟨x, hx⟩ := h.exists_outside P hP
  obtain ⟨Θ, hΘ, hΘout⟩ := h.fib_set (· ∈ P) hx
  refine ⟨Θ, hΘ, fun j i z hz => hΘout j i z hz, fun u z hz => ?_⟩
  rw [FibSys.mat_eq_sum]
  exact Finset.sum_eq_zero fun j _ => Θ.contrib_of_not_mem' (fun i => hΘout j i z hz) u

/-- Rows of an exact pair. -/
lemma exact_rowε {x x' : V} {ε : ℤ} (hx : x ≠ x') (hex : Exact S x x' ε) (z : V) : S x z = ε * S x' z := by
  by_cases hzx : z = x
  · subst hzx; rw [h.diag, hex.1.2, mul_zero]
  by_cases hzx' : z = x'
  · subst hzx'; rw [h.diag, hex.1.1, mul_zero]
  exact hex.2 z hzx hzx'

/-- Rows of an exact pair in a fibre system of a full subquiver containing it. -/
lemma pair_row_snd {x x' : V} {ε : ℤ} (hx : x ≠ x') (hex : Exact S x x' ε) {P : Finset V} {Θ : FibSys V}
    (hΘ : ∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v) (hout : ∀ u z, z ∉ P → Θ.mat u z = 0)
    (hxP : x ∈ P) (hx'P : x' ∈ P) (z : V) : Θ.mat x z = ε * Θ.mat x' z := by
  by_cases hz : z ∈ P
  · rw [hΘ x z hxP hz, hΘ x' z hx'P hz, h.exact_rowε hx hex]
  · rw [hout x z hz, hout x' z hz, mul_zero]

/-- **The vertices of an exact pair have at most four neighbours.** -/
theorem pair_nbr_le_four {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε) :
    (Finset.univ.filter (fun z => S x z ≠ 0)).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C', hC', hC'5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Finset.univ.filter (fun z => S x z ≠ 0)).card
    by omega)
  have hPc' : (insert x (insert x' C')).card ≤ 7 := by
    have := Finset.card_insert_le x (insert x' C'); have := Finset.card_insert_le x' C'; omega
  set P : Finset V := insert x (insert x' C') with hP
  have hPc : P.card ≤ 7 := hPc'
  obtain ⟨Θ, hΘ, -, hout⟩ := h.snd P (by have := h.card8; omega)
  have hxP : x ∈ P := Finset.mem_insert_self _ _
  have hx'P : x' ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hrow := h.pair_row_snd hx hex hΘ hout hxP hx'P
  have hsub : C' ⊆ Θ.nbr x := by
    intro z hz
    have hzP : z ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hΘ x z hxP hzP]; exact (Finset.mem_filter.1 (hC' hz)).2
  have h5 : 5 ≤ (Θ.nbr x).card := hC'5 ▸ Finset.card_le_card hsub
  obtain ⟨m, hm⟩ : (C').Nonempty := Finset.card_pos.1 (by omega)
  have hmΘ : Θ.mat x m ≠ 0 := (Finset.mem_filter.1 (hsub hm)).2
  have h0 : Θ.mat x x' = 0 := by rw [hΘ x x' hxP hx'P]; exact hex.1.1
  rcases Θ.pair_cases hε hx hrow hmΘ with ⟨-, j, i, ha, hb⟩ | ⟨-, s, t, hts, h1, h2, h3, h4, hu2, -, hns, hnt⟩ | hdis
  · have := Θ.card_nbr_le_four_of_pair ha hb hx; omega
  · have := Θ.card_nbr_le_four_of_cross hts h1 h2 h3 h4 hu2 hns hnt h0; omega
  · have := Θ.card_nbr_le_four_of_sat (a := x) (fun z hz => by
      obtain ⟨j, j', h1, h2, h3, h4, hjj, -⟩ := Θ.pair_nbr_two hrow hdis (Finset.mem_filter.1 hz).2
      exact ⟨j, j', hjj, h2, h4⟩)
    omega

end MND

end QuiverMutation.FeST
