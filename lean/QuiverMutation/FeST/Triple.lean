import QuiverMutation.FeST.TwinFib

/-!
# The triple lemma (SURF5b)

`RelOff S x x' y ε`: the rows of `x` and `x'` agree up to the sign `ε` off `{x, x', y}`.
`Exact S x x' ε`: they agree up to `ε` off `{x, x'}` (exact twins for `ε = 1`, exact anti-twins for `ε = -1`).

**Triple lemma** (`tri`): if for three distinct vertices `y₁, y₂, y₃` outside `{a, b, c}` some pair of `{a, b, c}`
is `RelOff` at `yₖ` with a sign `±1`, and `a, b, c` have a common neighbour `v ∉ {a, b, c, y₁, y₂, y₃}`, then
some pair of `{a, b, c}` is `Exact` with a sign `±1`.

Applications in a minimal non-decomposable quiver with at least 8 vertices (`MND`), using the fibre systems of
`S ∖ y` for three vertices `y`:
* `MND.in_triple`: among three in-neighbours of a vertex, two are exact twins (similarly out-neighbours);
* `MND.claw`: among three pairwise non-adjacent neighbours of a vertex, two are exact twins or anti-twins.
These replace the case analyses of [FeST, Lemmas 5.3, 5.5, Cor 5.6] by a counting argument, modulo the
absence of exact twins / anti-twins.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

/-- Rows of `x, x'` agree up to `ε` off `{x, x', y}`. -/
def RelOff (S : Matrix V V ℤ) (x x' y : V) (ε : ℤ) : Prop :=
  (S x x' = 0 ∧ S x' x = 0) ∧ ∀ z, z ≠ x → z ≠ x' → z ≠ y → S x z = ε * S x' z

/-- Rows of `x, x'` agree up to `ε` off `{x, x'}`. -/
def Exact (S : Matrix V V ℤ) (x x' : V) (ε : ℤ) : Prop :=
  (S x x' = 0 ∧ S x' x = 0) ∧ ∀ z, z ≠ x → z ≠ x' → S x z = ε * S x' z

lemma sign_sq {ε : ℤ} (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases h with rfl | rfl <;> norm_num

lemma RelOff.symm {S : Matrix V V ℤ} {x x' y : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : RelOff S x x' y ε) :
    RelOff S x' x y ε := by
  refine ⟨⟨h.1.2, h.1.1⟩, fun z h1 h2 h3 => ?_⟩
  rw [h.2 z h2 h1 h3, ← mul_assoc, sign_sq hε, one_mul]

lemma Exact.symm {S : Matrix V V ℤ} {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : Exact S x x' ε) :
    Exact S x' x ε := by
  refine ⟨⟨h.1.2, h.1.1⟩, fun z h1 h2 => ?_⟩
  rw [h.2 z h2 h1, ← mul_assoc, sign_sq hε, one_mul]

/-- The same pair related at two different vertices: exact (same sign) or contradiction (opposite signs). -/
lemma relOff_two {S : Matrix V V ℤ} {x x' y y' v : V} {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hyy : y ≠ y') (h : RelOff S x x' y ε) (h' : RelOff S x x' y' ε')
    (hv : S x' v ≠ 0) (hvx : v ≠ x) (hvx' : v ≠ x') (hvy : v ≠ y) (hvy' : v ≠ y') : Exact S x x' ε := by
  have hee : ε = ε' := by
    have e1 := h.2 v hvx hvx' hvy
    have e2 := h'.2 v hvx hvx' hvy'
    rw [e1] at e2
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    · rfl
    · exfalso; apply hv; linarith
    · exfalso; apply hv; linarith
    · rfl
  subst hee
  refine ⟨h.1, fun z hz1 hz2 => ?_⟩
  by_cases hzy : z = y
  · subst hzy; exact h'.2 z hz1 hz2 hyy
  · exact h.2 z hz1 hz2 hzy

/-- The core of the triple lemma: a "path" `x — y — z` of relations at `y₁, y₂` and a relation `x — z` at `y₃`. -/
lemma tri_core {S : Matrix V V ℤ} {x y z v y1 y2 y3 : V} {e1 e2 e3 : ℤ}
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1)
    (hy1x : y1 ≠ x) (hy1y : y1 ≠ y) (hy1z : y1 ≠ z) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hv1 : v ≠ y1) (hv2 : v ≠ y2) (hv3 : v ≠ y3)
    (hzv : S z v ≠ 0)
    (r1 : RelOff S x y y1 e1) (r2 : RelOff S y z y2 e2) (r3 : RelOff S x z y3 e3)
    (hno : ¬ Exact S x y e1) : False := by
  -- the relation `x — y` fails exactly at `y₁`
  have hfail : S x y1 ≠ e1 * S y y1 := by
    intro heq
    apply hno
    refine ⟨r1.1, fun w hw1 hw2 => ?_⟩
    by_cases hw : w = y1
    · subst hw; exact heq
    · exact r1.2 w hw1 hw2 hw
  have a1 : S y y1 = e2 * S z y1 := r2.2 y1 hy1y hy1z h12
  have a2 : S x y1 = e3 * S z y1 := r3.2 y1 hy1x hy1z h13
  have b1 : S x v = e1 * S y v := r1.2 v hvx hvy hv1
  have b2 : S y v = e2 * S z v := r2.2 v hvy hvz hv2
  have b3 : S x v = e3 * S z v := r3.2 v hvx hvz hv3
  have he : e3 = e1 * e2 := by
    have : e3 * S z v = e1 * e2 * S z v := by rw [← b3, b1, b2]; ring
    exact mul_right_cancel₀ hzv this
  apply hfail
  rw [a2, a1, he]; ring

/-- A related pair of `{a, b, c}` in canonical position. -/
lemma toSlot {S : Matrix V V ℤ} {a b c x x' y : V} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hx : x = a ∨ x = b ∨ x = c) (hx' : x' = a ∨ x' = b ∨ x' = c) (hne : x ≠ x') (h : RelOff S x x' y e) :
    RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e := by
  rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact Or.inl h
    | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inr h)
    | exact Or.inl (h.symm he)
    | exact Or.inr (Or.inl (h.symm he))
    | exact Or.inr (Or.inr (h.symm he))

/-- **Triple lemma.** -/
theorem triple {S : Matrix V V ℤ} {a b c v y1 y2 y3 : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hya : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ v)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hav : S a v ≠ 0) (hbv : S b v ≠ 0) (hcv : S c v ≠ 0)
    (H : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e)) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (Exact S a b e ∨ Exact S b c e ∨ Exact S a c e) := by
  by_contra hno
  push Not at hno
  obtain ⟨e1, he1, r1⟩ := H y1 (Or.inl rfl)
  obtain ⟨e2, he2, r2⟩ := H y2 (Or.inr (Or.inl rfl))
  obtain ⟨e3, he3, r3⟩ := H y3 (Or.inr (Or.inr rfl))
  obtain ⟨n1a, n1b, n1c, n1v⟩ := hya y1 (Or.inl rfl)
  obtain ⟨n2a, n2b, n2c, n2v⟩ := hya y2 (Or.inr (Or.inl rfl))
  obtain ⟨n3a, n3b, n3c, n3v⟩ := hya y3 (Or.inr (Or.inr rfl))
  have nab := fun e he => (hno e he).1
  have nbc := fun e he => (hno e he).2.1
  have nac := fun e he => (hno e he).2.2
  -- the same slot twice gives an exact pair
  have two_ab : ∀ {y y' : V} {e e' : ℤ}, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → y ≠ y' → y ≠ v → y' ≠ v →
      RelOff S a b y e → RelOff S a b y' e' → False := fun he he' hyy hy hy' r r' =>
    nab _ he (relOff_two he he' hyy r r' hbv hva hvb (Ne.symm hy) (Ne.symm hy'))
  have two_bc : ∀ {y y' : V} {e e' : ℤ}, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → y ≠ y' → y ≠ v → y' ≠ v →
      RelOff S b c y e → RelOff S b c y' e' → False := fun he he' hyy hy hy' r r' =>
    nbc _ he (relOff_two he he' hyy r r' hcv hvb hvc (Ne.symm hy) (Ne.symm hy'))
  have two_ac : ∀ {y y' : V} {e e' : ℤ}, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → y ≠ y' → y ≠ v → y' ≠ v →
      RelOff S a c y e → RelOff S a c y' e' → False := fun he he' hyy hy hy' r r' =>
    nac _ he (relOff_two he he' hyy r r' hcv hva hvc (Ne.symm hy) (Ne.symm hy'))
  rcases r1 with r1 | r1 | r1 <;> rcases r2 with r2 | r2 | r2 <;> rcases r3 with r3 | r3 | r3
  -- repeated slots
  all_goals first
    | exact two_ab he1 he2 h12 n1v n2v r1 r2
    | exact two_ab he1 he3 h13 n1v n3v r1 r3
    | exact two_ab he2 he3 h23 n2v n3v r2 r3
    | exact two_bc he1 he2 h12 n1v n2v r1 r2
    | exact two_bc he1 he3 h13 n1v n3v r1 r3
    | exact two_bc he2 he3 h23 n2v n3v r2 r3
    | exact two_ac he1 he2 h12 n1v n2v r1 r2
    | exact two_ac he1 he3 h13 n1v n3v r1 r3
    | exact two_ac he2 he3 h23 n2v n3v r2 r3
    | skip
  -- the six permutations
  · exact tri_core he1 he2 he3 n1a n1b n1c h12 h13 hva hvb hvc (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hcv r1 r2 r3 (nab e1 he1)
  · exact tri_core he1 he2 he3 n1b n1a n1c h12 h13 hvb hva hvc (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hcv (r1.symm he1) r2 r3 (fun h => nab e1 he1 (h.symm he1))
  · exact tri_core he1 he2 he3 n1c n1b n1a h12 h13 hvc hvb hva (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hav (r1.symm he1) (r2.symm he2) (r3.symm he3) (fun h => nbc e1 he1 (h.symm he1))
  · exact tri_core he1 he2 he3 n1b n1c n1a h12 h13 hvb hvc hva (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hav r1 (r2.symm he2) (r3.symm he3) (nbc e1 he1)
  · exact tri_core he1 he2 he3 n1c n1a n1b h12 h13 hvc hva hvb (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hbv (r1.symm he1) r2 (r3.symm he3) (fun h => nac e1 he1 (h.symm he1))
  · exact tri_core he1 he2 he3 n1a n1c n1b h12 h13 hva hvc hvb (Ne.symm n1v) (Ne.symm n2v) (Ne.symm n3v)
      hbv r1 (r2.symm he2) r3 (nac e1 he1)

section mnd

variable [Fintype V]

/-- Three distinct vertices outside a small set. -/
lemma exists_three_outside (s : Finset V) (hs : s.card + 3 ≤ Fintype.card V) :
    ∃ y1 y2 y3, y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 ∧ y1 ∉ s ∧ y2 ∉ s ∧ y3 ∉ s := by
  have hc : 3 ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨y1, h1, y2, h2, y3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 (by omega : 2 < (Finset.univ \ s).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2 h3
  exact ⟨y1, y2, y3, h12, h13, h23, h1, h2, h3⟩

/-- Same memberships give a relation with sign `1`. -/
lemma relOff_of_same {S : Matrix V V ℤ} (Φ : FibSys V) {y : V} (hΦ : ∀ u v, u ≠ y → v ≠ y → Φ.mat u v = S u v)
    {a b : V} (hay : a ≠ y) (hby : b ≠ y) (h : ∀ j i, a ∈ Φ.F j i ↔ b ∈ Φ.F j i) : RelOff S a b y 1 := by
  have dg : ∀ x, Φ.mat x x = 0 := fun x => by have := Φ.mat_skew' x x; omega
  refine ⟨⟨?_, ?_⟩, fun z _ _ hzy => ?_⟩
  · rw [← hΦ a b hay hby, Φ.mat_eq_of_same h b, dg]
  · rw [← hΦ b a hby hay, Φ.mat_skew', Φ.mat_eq_of_same h b, dg, neg_zero]
  · rw [one_mul, ← hΦ a z hay hzy, ← hΦ b z hby hzy, Φ.mat_eq_of_same h z]

/-- Two non-adjacent vertices of one triangle of a fibre system of `S ∖ y` are related (sign `±1`). -/
lemma relOff_of_tri {S : Matrix V V ℤ} (Φ : FibSys V) {y : V} (hΦ : ∀ u v, u ≠ y → v ≠ y → Φ.mat u v = S u v)
    {a b : V} (hay : a ≠ y) (hby : b ≠ y) (hab : a ≠ b) {j : Φ.J} (ha : Φ.At a j) (hb : Φ.At b j)
    (h0 : S a b = 0) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ RelOff S a b y e := by
  have h0' : Φ.mat a b = 0 := by rw [hΦ a b hay hby]; exact h0
  rcases Φ.nonadj_in_tri ha hb hab h0' with ⟨i, hi, hi'⟩ | ⟨t, hts, hat, hbt, ha2, hb2⟩
  · exact ⟨1, Or.inl rfl, relOff_of_same Φ hΦ hay hby (Φ.same_of_pair hi hi' hab)⟩
  · by_cases hs : ∃ i, a ∈ Φ.F j i ∧ b ∈ Φ.F j i
    · obtain ⟨i, hi, hi'⟩ := hs
      exact ⟨1, Or.inl rfl, relOff_of_same Φ hΦ hay hby (Φ.same_of_pair hi hi' hab)⟩
    by_cases ht : ∃ i, a ∈ Φ.F t i ∧ b ∈ Φ.F t i
    · obtain ⟨i, hi, hi'⟩ := ht
      exact ⟨1, Or.inl rfl, relOff_of_same Φ hΦ hay hby (Φ.same_of_pair hi hi' hab)⟩
    refine ⟨-1, Or.inr rfl, ⟨h0, by rw [← hΦ b a hby hay, Φ.mat_skew', h0', neg_zero]⟩, fun z hza hzb hzy => ?_⟩
    have := Φ.cross_anti hts ha hb hat hbt hab ha2 hb2 (fun i h => hs ⟨i, h⟩) (fun i h => ht ⟨i, h⟩) z hza hzb
    rw [← hΦ a z hay hzy, ← hΦ b z hby hzy, this]; ring

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- **Three in-neighbours** ([FeST, Lemma 5.5 / Cor 5.6] by counting): among three in-neighbours of a vertex, two
are exact twins. -/
theorem in_triple {v a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : 0 < S a v) (hb : 0 < S b v) (hc : 0 < S c v) :
    Exact S a b 1 ∨ Exact S b c 1 ∨ Exact S a c 1 := by
  have hva : v ≠ a := fun e => by rw [e, h.diag] at ha; exact lt_irrefl _ ha
  have hvb : v ≠ b := fun e => by rw [e, h.diag] at hb; exact lt_irrefl _ hb
  have hvc : v ≠ c := fun e => by rw [e, h.diag] at hc; exact lt_irrefl _ hc
  have hs : ({v, a, b, c} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_four (a := v) (b := a) (c := b) (d := c); have := h.card8; omega
  obtain ⟨y1, y2, y3, h12, h13, h23, n1, n2, n3⟩ := exists_three_outside _ hs
  have hya : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ v := by
    intro y hy
    have hy' : y ∉ ({v, a, b, c} : Finset V) := by rcases hy with rfl | rfl | rfl <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact ⟨hy'.2.1, hy'.2.2.1, hy'.2.2.2, hy'.1⟩
  have key : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e) := by
    intro y hy
    obtain ⟨hya', hyb, hyc, hyv⟩ := hya y hy
    obtain ⟨Φ, hΦ, -⟩ := h.fib y
    have hU : ∀ w ∈ ({a, b, c} : Finset V), ∃ j i, w ∈ Φ.F j i ∧ v ∈ Φ.F j (i + 1) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Φ.exists_next ?_
      rcases hw with rfl | rfl | rfl
      · rw [hΦ _ _ (Ne.symm hya') (Ne.symm hyv)]; exact ha
      · rw [hΦ _ _ (Ne.symm hyb) (Ne.symm hyv)]; exact hb
      · rw [hΦ _ _ (Ne.symm hyc) (Ne.symm hyv)]; exact hc
    have h3 : 3 ≤ ({a, b, c} : Finset V).card := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    obtain ⟨w, hw, w', hw', hne, hsame⟩ := Φ.pigeon v 1 _ hU h3
    have hwy : w ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have hw'y : w' ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have r := relOff_of_same Φ hΦ hwy hw'y hsame
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    exact ⟨1, Or.inl rfl, toSlot (Or.inl rfl) hw hw' hne r⟩
  obtain ⟨e, he, hex⟩ := triple hab hbc hac h12 h13 h23 hya hva hvb hvc (ne_of_gt ha) (ne_of_gt hb)
    (ne_of_gt hc) key
  rcases he with rfl | rfl
  · exact hex
  · exfalso
    rcases hex with hx | hx | hx
    · have := hx.2 v hva hvb; linarith
    · have := hx.2 v hvb hvc; linarith
    · have := hx.2 v hva hvc; linarith

/-- Three out-neighbours: two are exact twins. -/
theorem out_triple {v a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : S a v < 0) (hb : S b v < 0) (hc : S c v < 0) :
    Exact S a b 1 ∨ Exact S b c 1 ∨ Exact S a c 1 := by
  have hva : v ≠ a := fun e => by rw [e, h.diag] at ha; exact lt_irrefl _ ha
  have hvb : v ≠ b := fun e => by rw [e, h.diag] at hb; exact lt_irrefl _ hb
  have hvc : v ≠ c := fun e => by rw [e, h.diag] at hc; exact lt_irrefl _ hc
  have hs : ({v, a, b, c} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_four (a := v) (b := a) (c := b) (d := c); have := h.card8; omega
  obtain ⟨y1, y2, y3, h12, h13, h23, n1, n2, n3⟩ := exists_three_outside _ hs
  have hya : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ v := by
    intro y hy
    have hy' : y ∉ ({v, a, b, c} : Finset V) := by rcases hy with rfl | rfl | rfl <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact ⟨hy'.2.1, hy'.2.2.1, hy'.2.2.2, hy'.1⟩
  have key : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e) := by
    intro y hy
    obtain ⟨hya', hyb, hyc, hyv⟩ := hya y hy
    obtain ⟨Φ, hΦ, -⟩ := h.fib y
    have hU : ∀ w ∈ ({a, b, c} : Finset V), ∃ j i, w ∈ Φ.F j i ∧ v ∈ Φ.F j (i + 2) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have hneg : Φ.mat w v < 0 := by
        rcases hw with rfl | rfl | rfl
        · rw [hΦ _ _ (Ne.symm hya') (Ne.symm hyv)]; exact ha
        · rw [hΦ _ _ (Ne.symm hyb) (Ne.symm hyv)]; exact hb
        · rw [hΦ _ _ (Ne.symm hyc) (Ne.symm hyv)]; exact hc
      obtain ⟨j, i, hv, hw⟩ := Φ.exists_prev hneg
      refine ⟨j, i + 1, hw, ?_⟩
      have : i + 1 + 2 = i := by fin_cases i <;> rfl
      rw [this]; exact hv
    have h3 : 3 ≤ ({a, b, c} : Finset V).card := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    obtain ⟨w, hw, w', hw', hne, hsame⟩ := Φ.pigeon v 2 _ hU h3
    have hwy : w ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have hw'y : w' ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
    have r := relOff_of_same Φ hΦ hwy hw'y hsame
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    exact ⟨1, Or.inl rfl, toSlot (Or.inl rfl) hw hw' hne r⟩
  obtain ⟨e, he, hex⟩ := triple hab hbc hac h12 h13 h23 hya hva hvb hvc (ne_of_lt ha) (ne_of_lt hb)
    (ne_of_lt hc) key
  rcases he with rfl | rfl
  · exact hex
  · exfalso
    rcases hex with hx | hx | hx
    · have := hx.2 v hva hvb; linarith
    · have := hx.2 v hvb hvc; linarith
    · have := hx.2 v hva hvc; linarith

/-- **Claws** ([FeST, Lemmas 5.8, 5.9] in part): among three pairwise non-adjacent neighbours of a vertex, two
are exact twins or exact anti-twins. -/
theorem claw {v a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : S v a ≠ 0) (hb : S v b ≠ 0) (hc : S v c ≠ 0) (h0ab : S a b = 0) (h0bc : S b c = 0) (h0ac : S a c = 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (Exact S a b e ∨ Exact S b c e ∨ Exact S a c e) := by
  have hva : v ≠ a := h.ne_of_ne ha
  have hvb : v ≠ b := h.ne_of_ne hb
  have hvc : v ≠ c := h.ne_of_ne hc
  have hs : ({v, a, b, c} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_four (a := v) (b := a) (c := b) (d := c); have := h.card8; omega
  obtain ⟨y1, y2, y3, h12, h13, h23, n1, n2, n3⟩ := exists_three_outside _ hs
  have hya : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ v := by
    intro y hy
    have hy' : y ∉ ({v, a, b, c} : Finset V) := by rcases hy with rfl | rfl | rfl <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact ⟨hy'.2.1, hy'.2.2.1, hy'.2.2.2, hy'.1⟩
  have key : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e) := by
    intro y hy
    obtain ⟨hya', hyb, hyc, hyv⟩ := hya y hy
    obtain ⟨Φ, hΦ, -⟩ := h.fib y
    obtain ⟨ja, hva', haj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hya')]; exact ha)
    obtain ⟨jb, hvb', hbj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hyb)]; exact hb)
    obtain ⟨jc, hvc', hcj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hyc)]; exact hc)
    rcases Φ.at_two hva' hvb' hvc' with e | e | e
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hya') (Ne.symm hyb) hab haj hbj h0ab
      exact ⟨ε, hε, Or.inl r⟩
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hya') (Ne.symm hyc) hac haj hcj h0ac
      exact ⟨ε, hε, Or.inr (Or.inr r)⟩
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hyb) (Ne.symm hyc) hbc hbj hcj h0bc
      exact ⟨ε, hε, Or.inr (Or.inl r)⟩
  exact triple hab hbc hac h12 h13 h23 hya hva hvb hvc (h.symm_ne ha) (h.symm_ne hb) (h.symm_ne hc) key

end MND

end mnd

end QuiverMutation.FeST
