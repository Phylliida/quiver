import QuiverMutation.FeST.FibSys
import QuiverMutation.FeST.Exceptional

/-!
# A local obstruction to block-decomposability; the eleven exceptional quivers are non-decomposable
(SURF3, FeST part (3c))

**Twin lemma.** In a block-decomposable quiver, if a vertex `x` has at least three in-neighbours (resp.
out-neighbours), then two of them are *twins*: they have the same row.  Reason (fibre systems): the
in-neighbours of `x` lie in the fibres preceding `x` in the at most two triangles containing `x`; with three
of them, two lie in one two-element fibre, and the vertices of a two-element fibre lie in no other triangle
([FeST, Remark 4.3]: edges at dead ends do not cancel), so they have the same row.

Consequences: `qE6`, `qX6` and all eleven exceptional quivers are not block-decomposable ([FeST, Thm 6.1:
"non-decomposable since each of them contains a subquiver mutation-equivalent to `E₆` or `X₆`"; [DO, Prop 6]
for `X₆`, `X₇`).  Checked by `decide` on explicit witnesses.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

variable {V : Type} [DecidableEq V]

namespace FibSys

variable (S : FibSys V)

lemma ind01_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind01 p = ind01 q := by
  unfold ind01; by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

/-- Vertices with the same fibre memberships have the same row. -/
lemma mat_eq_of_same {u u' : V} (h : ∀ j i, u ∈ S.F j i ↔ u' ∈ S.F j i) (v : V) : S.mat u v = S.mat u' v := by
  unfold mat
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ind01_eq (h j i), ind01_eq (h j (i + 1))]

lemma mem_unique {u : V} {j : S.J} {i i' : Fin 3} (h : u ∈ S.F j i) (h' : u ∈ S.F j i') : i = i' := by
  by_contra hne
  exact Finset.disjoint_left.1 (S.disj j i i' hne) h h'

/-- Two distinct vertices of one fibre have the same fibre memberships. -/
lemma same_of_pair {u u' : V} {j : S.J} {i : Fin 3} (hu : u ∈ S.F j i) (hu' : u' ∈ S.F j i) (hne : u ≠ u') :
    ∀ j' i', u ∈ S.F j' i' ↔ u' ∈ S.F j' i' := by
  have hcard : (S.F j i).card ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha, Finset.mem_singleton] at hu hu'
    exact hne (hu.trans hu'.symm)
  have key : ∀ {a b : V}, a ∈ S.F j i → b ∈ S.F j i → ∀ j' i', a ∈ S.F j' i' → b ∈ S.F j' i' := by
    intro a b ha hb j' i' ha'
    by_cases hj : j' = j
    · subst hj
      rw [← S.mem_unique ha ha']; exact hb
    · exact absurd (S.single j j' i i' a (Ne.symm hj) ha ha') hcard
  intro j' i'
  exact ⟨key hu hu' j' i', key hu' hu j' i'⟩

/-- A negative entry `S.mat x w < 0` comes from a triangle in which `w` lies in the fibre before `x`. -/
lemma exists_prev {x w : V} (h : S.mat x w < 0) : ∃ j i, w ∈ S.F j i ∧ x ∈ S.F j (i + 1) := by
  by_contra hno
  push_neg at hno
  have : 0 ≤ S.mat x w := by
    unfold mat
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    have h1 : ind01 (w ∈ S.F j i) * ind01 (x ∈ S.F j (i + 1)) = 0 := by
      unfold ind01
      by_cases hw : w ∈ S.F j i
      · rw [if_neg (hno j i hw)]; simp
      · rw [if_neg hw]; simp
    rw [h1, sub_zero]
    unfold ind01; split_ifs <;> norm_num
  linarith

/-- A positive entry `S.mat x w > 0` comes from a triangle in which `w` lies in the fibre after `x`. -/
lemma exists_next {x w : V} (h : 0 < S.mat x w) : ∃ j i, x ∈ S.F j i ∧ w ∈ S.F j (i + 1) := by
  by_contra hno
  push_neg at hno
  have : S.mat x w ≤ 0 := by
    unfold mat
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun i _ => ?_
    have h1 : ind01 (x ∈ S.F j i) * ind01 (w ∈ S.F j (i + 1)) = 0 := by
      unfold ind01
      by_cases hx : x ∈ S.F j i
      · rw [if_neg (hno j i hx)]; simp
      · rw [if_neg hx]; simp
    rw [h1, zero_sub, neg_nonpos]
    unfold ind01; split_ifs <;> norm_num
  linarith

/-- The triangles containing a vertex: at most two. -/
lemma card_tri_le (x : V) : (Finset.univ.filter (fun j : S.J => ∃ i, x ∈ S.F j i)).card ≤ 2 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨j1, h1, j2, h2, j3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
  obtain ⟨i1, m1⟩ := h1; obtain ⟨i2, m2⟩ := h2; obtain ⟨i3, m3⟩ := h3
  exact S.three j1 j2 j3 i1 i2 i3 x h12 h13 h23 m1 m2 m3

/-- Pigeonhole core: if every element of `U` (≥ 3 elements) lies in a fibre `F j i` with `x ∈ F j (i + d)`,
then two distinct elements of `U` lie in one fibre. -/
lemma pigeon (x : V) (d : Fin 3) (U : Finset V) (hU : ∀ w ∈ U, ∃ j i, w ∈ S.F j i ∧ x ∈ S.F j (i + d))
    (h3 : 3 ≤ U.card) : ∃ w ∈ U, ∃ w' ∈ U, w ≠ w' ∧ ∀ j i, w ∈ S.F j i ↔ w' ∈ S.F j i := by
  classical
  have hU' : ∀ w : {w // w ∈ U}, ∃ j i, w.1 ∈ S.F j i ∧ x ∈ S.F j (i + d) := fun w => hU w.1 w.2
  choose φ ψ hφ using hU'
  let β := {j : S.J // ∃ i, x ∈ S.F j i}
  let f : {w // w ∈ U} → β := fun w => ⟨φ w, ψ w + d, (hφ w).2⟩
  have hβ : Fintype.card β ≤ 2 := by
    rw [Fintype.card_subtype]; exact S.card_tri_le x
  have hα : Fintype.card {w // w ∈ U} = U.card := Fintype.card_coe U
  obtain ⟨w, w', hne, hj⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by omega)
  have hj' : φ w = φ w' := congrArg Subtype.val hj
  have e1 := (hφ w).1; have e2 := (hφ w).2
  have e3 := (hφ w').1; have e4 := (hφ w').2
  rw [hj'] at e1 e2
  have hi : ψ w + d = ψ w' + d := S.mem_unique e2 e4
  have hi' : ψ w = ψ w' := by simpa using hi
  rw [hi'] at e1
  have hne' : w.1 ≠ w'.1 := fun h => hne (Subtype.ext h)
  exact ⟨w.1, w.2, w'.1, w'.2, hne', S.same_of_pair e1 e3 hne'⟩

end FibSys

lemma Decomposable.exists_fibSys {B : Matrix V V ℤ} (h : Decomposable B) : ∃ S : FibSys V, S.mat = B := by
  obtain ⟨P, -, hm⟩ := h
  exact ⟨FibSys.ofDecomp P, (FibSys.ofDecomp_mat P).trans hm⟩

/-- **Twin lemma (in-neighbours).** -/
theorem Decomposable.twin_in {B : Matrix V V ℤ} (h : Decomposable B) (x : V) (U : Finset V)
    (hU : ∀ w ∈ U, B x w < 0) (h3 : 3 ≤ U.card) : ∃ w ∈ U, ∃ w' ∈ U, w ≠ w' ∧ ∀ v, B w v = B w' v := by
  obtain ⟨S, rfl⟩ := h.exists_fibSys
  obtain ⟨w, hw, w', hw', hne, hs⟩ := S.pigeon x 1 U (fun w hw => S.exists_prev (hU w hw)) h3
  exact ⟨w, hw, w', hw', hne, S.mat_eq_of_same hs⟩

/-- **Twin lemma (out-neighbours).** -/
theorem Decomposable.twin_out {B : Matrix V V ℤ} (h : Decomposable B) (x : V) (U : Finset V)
    (hU : ∀ w ∈ U, 0 < B x w) (h3 : 3 ≤ U.card) : ∃ w ∈ U, ∃ w' ∈ U, w ≠ w' ∧ ∀ v, B w v = B w' v := by
  obtain ⟨S, rfl⟩ := h.exists_fibSys
  have hU' : ∀ w ∈ U, ∃ j i, w ∈ S.F j i ∧ x ∈ S.F j (i + 2) := by
    intro w hw
    obtain ⟨j, i, hx, hw'⟩ := S.exists_next (hU w hw)
    exact ⟨j, i + 1, hw', by rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]; exact hx⟩
  obtain ⟨w, hw, w', hw', hne, hs⟩ := S.pigeon x 2 U hU' h3
  exact ⟨w, hw, w', hw', hne, S.mat_eq_of_same hs⟩

/-- Non-decomposability criterion: three in- or out-neighbours of one vertex with pairwise different rows. -/
theorem not_decomposable_of_triple {n : ℕ} (B : Mat n) (x a b c : Fin n)
    (hs : (B x a < 0 ∧ B x b < 0 ∧ B x c < 0) ∨ (0 < B x a ∧ 0 < B x b ∧ 0 < B x c))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (dab : ∃ v, B a v ≠ B b v) (dac : ∃ v, B a v ≠ B c v) (dbc : ∃ v, B b v ≠ B c v) : ¬ Decomposable B := by
  intro h
  have hcard : 3 ≤ ({a, b, c} : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have key : ∀ w ∈ ({a, b, c} : Finset (Fin n)), ∀ w' ∈ ({a, b, c} : Finset (Fin n)), w ≠ w' →
      ¬ ∀ v, B w v = B w' v := by
    intro w hw w' hw' hne heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
    all_goals first
      | exact hne rfl
      | (obtain ⟨v, hv⟩ := dab; exact hv (heq v))
      | (obtain ⟨v, hv⟩ := dac; exact hv (heq v))
      | (obtain ⟨v, hv⟩ := dbc; exact hv (heq v))
      | (obtain ⟨v, hv⟩ := dab; exact hv (heq v).symm)
      | (obtain ⟨v, hv⟩ := dac; exact hv (heq v).symm)
      | (obtain ⟨v, hv⟩ := dbc; exact hv (heq v).symm)
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨w, hw, w', hw', hne, heq⟩ := h.twin_in x {a, b, c} (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) hcard
    exact key w hw w' hw' hne heq
  · obtain ⟨w, hw, w', hw', hne, heq⟩ := h.twin_out x {a, b, c} (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) hcard
    exact key w hw w' hw' hne heq

/-! ### The exceptional quivers -/

theorem qE6_not_decomposable : ¬ Decomposable qE6 :=
  not_decomposable_of_triple _ 0 1 2 4 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩

theorem qE7_not_decomposable : ¬ Decomposable qE7 :=
  not_decomposable_of_triple _ 0 1 2 4 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩

theorem qE8_not_decomposable : ¬ Decomposable qE8 :=
  not_decomposable_of_triple _ 0 1 2 4 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩

theorem qtE6_not_decomposable : ¬ Decomposable qtE6 :=
  not_decomposable_of_triple _ 0 1 3 5 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩

theorem qtE7_not_decomposable : ¬ Decomposable qtE7 :=
  not_decomposable_of_triple _ 0 1 2 5 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩

theorem qtE8_not_decomposable : ¬ Decomposable qtE8 :=
  not_decomposable_of_triple _ 0 1 2 4 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩

theorem qE6ell_not_decomposable : ¬ Decomposable qE6ell :=
  not_decomposable_of_triple _ 0 2 4 6 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩

theorem qE7ell_not_decomposable : ¬ Decomposable qE7ell :=
  not_decomposable_of_triple _ 0 2 5 6 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩

theorem qE8ell_not_decomposable : ¬ Decomposable qE8ell :=
  not_decomposable_of_triple _ 0 2 4 5 (Or.inr ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩

theorem qX6_not_decomposable : ¬ Decomposable qX6 :=
  not_decomposable_of_triple _ 0 2 4 5 (Or.inl ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩

theorem qX7_not_decomposable : ¬ Decomposable qX7 :=
  not_decomposable_of_triple _ 0 2 4 6 (Or.inl ⟨by decide, by decide, by decide⟩) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩

/-- **The eleven exceptional quivers are not block-decomposable.** -/
theorem exceptional_not_decomposable : ∀ q ∈ exceptional, ¬ Decomposable q.2 := by
  intro q hq
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [qE6_not_decomposable, qE7_not_decomposable, qE8_not_decomposable, qtE6_not_decomposable,
    qtE7_not_decomposable, qtE8_not_decomposable, qE6ell_not_decomposable, qE7ell_not_decomposable,
    qE8ell_not_decomposable, qX6_not_decomposable, qX7_not_decomposable]

/-- Quivers mutation equivalent to a non-decomposable quiver are non-decomposable. -/
theorem not_decomposable_of_mutEquivTo {n m : ℕ} {B : Mat n} {B' : Mat m} (h : MutEquivTo B B')
    (hB' : ¬ Decomposable B') : ¬ Decomposable B := by
  intro hB
  obtain ⟨e, ks, π, hks⟩ := h
  apply hB'
  have h1 : Decomposable (fun i j => B (e i) (e j) : Mat m) := by
    have := hB.reindex e.symm
    simpa using this
  have h2 := (h1.gmutateSeq ks).grelabel π.symm
  have : Tang.grelabel π.symm (Tang.gmutateSeq ks (fun i j => B (e i) (e j) : Mat m)) = B' := by
    rw [show Tang.gmutateSeq ks (fun i j => B (e i) (e j) : Mat m) = mutateSeq ks (fun i j => B (e i) (e j))
      from rfl, hks]
    funext i j; simp [Tang.grelabel, relabel]
  rwa [this] at h2

/-- Quivers of exceptional type are not block-decomposable. -/
theorem IsExceptionalType.not_decomposable {n : ℕ} {B : Mat n} (h : IsExceptionalType B) : ¬ Decomposable B := by
  obtain ⟨q, hq, hB⟩ := h
  exact not_decomposable_of_mutEquivTo hB (exceptional_not_decomposable q hq)

end QuiverMutation.FeST
