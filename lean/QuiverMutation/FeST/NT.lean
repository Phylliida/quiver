import QuiverMutation.FeST.Triple

/-!
# Towards "no exact twins" in a minimal non-decomposable quiver (SURF5b)

Tools:
* `FibSys.restrict`: restriction of a fibre system to a vertex set (fibres intersected);
* `MND.fib_set`: every full subquiver on a proper vertex set has a fibre system (minimality);
* neighbour bounds in fibre systems (`card_nbr_le_four_of_pair`, `card_nbr_le_four_of_sat`);
* `MND.twin_nbr_le_four`: exact twins have at most four neighbours.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

namespace FibSys

variable (Φ : FibSys V)

/-- Restriction to the vertices satisfying `P`. -/
noncomputable def restrict (P : V → Prop) : FibSys V where
  J := Φ.J
  F := fun j i => (Φ.F j i).filter P
  card_le := fun j i => (Finset.card_filter_le _ _).trans (Φ.card_le j i)
  disj := fun j i i' h => Finset.disjoint_filter_filter (Φ.disj j i i' h)
  single := by
    intro j j' i i' v hjj h1 h2
    have h1' := (Finset.mem_filter.1 h1)
    have hc := Φ.single j j' i i' v hjj h1'.1 (Finset.mem_filter.1 h2).1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
    have hvw : v = w := by rw [hw] at h1'; exact Finset.mem_singleton.1 h1'.1
    rw [hw, Finset.filter_singleton, if_pos (hvw ▸ h1'.2)]; rfl
  three := fun j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3 =>
    Φ.three j1 j2 j3 i1 i2 i3 v h12 h13 h23 (Finset.mem_filter.1 m1).1 (Finset.mem_filter.1 m2).1
      (Finset.mem_filter.1 m3).1
  fJ := Φ.fJ

lemma restrict_mem (P : V → Prop) {x : V} (hx : P x) (j : Φ.J) (i : Fin 3) :
    x ∈ (Φ.restrict P).F j i ↔ x ∈ Φ.F j i := by
  simp [restrict, hx]

lemma restrict_not_mem (P : V → Prop) {x : V} (hx : ¬ P x) (j : (Φ.restrict P).J) (i : Fin 3) :
    x ∉ (Φ.restrict P).F j i := by
  simp [restrict, hx]

lemma restrict_mat (P : V → Prop) {x y : V} (hx : P x) (hy : P y) : (Φ.restrict P).mat x y = Φ.mat x y := by
  unfold mat
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ind01_eq (Φ.restrict_mem P hx j i), ind01_eq (Φ.restrict_mem P hy j (i + 1)),
    ind01_eq (Φ.restrict_mem P hy j i), ind01_eq (Φ.restrict_mem P hx j (i + 1))]

end FibSys

namespace FibSys

variable (Φ : FibSys V) [Fintype V]

/-- The neighbours of `a` in a fibre system. -/
noncomputable def nbr (a : V) : Finset V := Finset.univ.filter (fun z => Φ.mat a z ≠ 0)

/-- A vertex with a fibre-mate has at most four neighbours. -/
lemma card_nbr_le_four_of_pair {a a' : V} {j : Φ.J} {i : Fin 3} (ha : a ∈ Φ.F j i) (ha' : a' ∈ Φ.F j i)
    (haa : a ≠ a') : (Φ.nbr a).card ≤ 4 := by
  have hcard : (Φ.F j i).card ≠ 1 := by
    intro h1; obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    rw [hw, Finset.mem_singleton] at ha ha'; exact haa (ha.trans ha'.symm)
  have only : ∀ r, Φ.At a r → r = j := by
    rintro r ⟨l, hl⟩; by_contra hr; exact hcard (Φ.single j r i l a (Ne.symm hr) ha hl)
  have sub : Φ.nbr a ⊆ Φ.F j (i + 1) ∪ Φ.F j (i + 2) := by
    intro z hz
    have hz' : Φ.mat a z ≠ 0 := (Finset.mem_filter.1 hz).2
    obtain ⟨r, hr, hzr⟩ := Φ.exists_at_of_ne hz'
    have := only r hr; subst this
    obtain ⟨k, hk⟩ := hzr
    have hki : k ≠ i := by
      rintro rfl
      apply hz'
      rw [mat_eq_sum, Finset.sum_eq_single r]
      · rw [Φ.contrib_eval ha hk]; fin_cases k <;> decide
      · intro s _ hs; exact Φ.contrib_of_not_mem (fun l hl => hs (only s ⟨l, hl⟩)) z
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.mem_union]
    have : k = i + 1 ∨ k = i + 2 := by revert hki; fin_cases k <;> fin_cases i <;> decide
    rcases this with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  calc (Φ.nbr a).card ≤ (Φ.F j (i + 1) ∪ Φ.F j (i + 2)).card := Finset.card_le_card sub
    _ ≤ (Φ.F j (i + 1)).card + (Φ.F j (i + 2)).card := Finset.card_union_le _ _
    _ ≤ 4 := by have := Φ.card_le j (i + 1); have := Φ.card_le j (i + 2); omega

/-- A vertex all of whose neighbours lie in two triangles has at most four neighbours. -/
lemma card_nbr_le_four_of_sat {a : V} (hsat : ∀ z ∈ Φ.nbr a, ∃ r r', r ≠ r' ∧ Φ.At z r ∧ Φ.At z r') :
    (Φ.nbr a).card ≤ 4 := by
  -- each neighbour `z` picks a triangle at `a` containing it and its offset from `a`'s fibre
  have pick : ∀ z : {z // z ∈ Φ.nbr a}, ∃ r : {r : Φ.J // Φ.At a r}, ∃ d : {d : Fin 3 // d ≠ 0},
      ∃ i, a ∈ Φ.F r.1 i ∧ z.1 ∈ Φ.F r.1 (i + d.1) := by
    intro z
    have hz' : Φ.mat a z.1 ≠ 0 := (Finset.mem_filter.1 z.2).2
    obtain ⟨r, hr1, ⟨k, hk⟩⟩ := Φ.exists_at_of_ne hz'
    obtain ⟨i, hi⟩ := hr1
    have hki : k ≠ i := by
      intro e; subst e
      obtain ⟨r1, r2, h12, ⟨l1, m1⟩, ⟨l2, m2⟩⟩ := hsat z.1 z.2
      have hc : (Φ.F r k).card = 1 := by
        by_cases e : r = r1
        · subst e; exact Φ.single r r2 k l2 z.1 h12 hk m2
        · exact Φ.single r r1 k l1 z.1 e hk m1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
      rw [hw, Finset.mem_singleton] at hi hk
      rw [hk, ← hi] at hz'
      exact hz' (by have := Φ.mat_skew' a a; omega)
    refine ⟨⟨r, ⟨i, hi⟩⟩, ⟨k - i, by intro h; apply hki; rw [sub_eq_zero] at h; exact h⟩, i, hi, ?_⟩
    simp only [add_sub_cancel]; exact hk
  choose f g hfg using pick
  let F : {z // z ∈ Φ.nbr a} → {r : Φ.J // Φ.At a r} × {d : Fin 3 // d ≠ 0} := fun z => (f z, g z)
  have hinj : Function.Injective F := by
    intro z z' hzz
    simp only [F, Prod.mk.injEq] at hzz
    obtain ⟨e1, e2⟩ := hzz
    obtain ⟨i, hai, hzi⟩ := hfg z
    obtain ⟨i', hai', hzi'⟩ := hfg z'
    rw [e1, e2] at hzi
    rw [e1] at hai
    have hii : i = i' := Φ.mem_unique hai hai'
    subst hii
    by_contra hne
    have hne' : z.1 ≠ z'.1 := fun h => hne (Subtype.ext h)
    obtain ⟨r1, r2, h12, ⟨l1, m1⟩, ⟨l2, m2⟩⟩ := hsat z.1 z.2
    have hc : (Φ.F (f z').1 (i + (g z').1)).card = 1 := by
      by_cases e : (f z').1 = r1
      · rw [e] at hzi ⊢; exact Φ.single r1 r2 _ l2 z.1 h12 hzi m2
      · exact Φ.single _ r1 _ l1 z.1 e hzi m1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
    rw [hw, Finset.mem_singleton] at hzi hzi'
    exact hne' (hzi.trans hzi'.symm)
  have h1 := Fintype.card_le_of_injective F hinj
  have h2 : Fintype.card {r : Φ.J // Φ.At a r} ≤ 2 := by
    rw [Fintype.card_subtype]; convert Φ.card_tri_le a
  have h3 : Fintype.card {d : Fin 3 // d ≠ 0} = 2 := by decide
  rw [Fintype.card_prod, h3, Fintype.card_coe] at h1
  calc (Φ.nbr a).card ≤ Fintype.card {r : Φ.J // Φ.At a r} * 2 := h1
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 h2
    _ = 4 := rfl

end FibSys

variable [Fintype V]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- A fibre system of the full subquiver on a proper vertex set `P` (vertices outside `P` in no triangle). -/
lemma fib_set (P : V → Prop) {x : V} (hx : ¬ P x) :
    ∃ Φ : FibSys V, (∀ u v, P u → P v → Φ.mat u v = S u v) ∧ ∀ j i z, ¬ P z → z ∉ Φ.F j i := by
  obtain ⟨Φ, hΦ, -⟩ := h.fib x
  refine ⟨Φ.restrict P, fun u v hu hv => ?_, fun j i z hz => Φ.restrict_not_mem P hz j i⟩
  rw [Φ.restrict_mat P hu hv]
  exact hΦ u v (fun e => hx (e ▸ hu)) (fun e => hx (e ▸ hv))

/-- Rows of exact twins (sign `1`) agree everywhere. -/
lemma exact_row {a b : V} (hab : a ≠ b) (hex : Exact S a b 1) (z : V) : S a z = S b z := by
  by_cases hza : z = a
  · subst hza; rw [h.diag, hex.1.2]
  by_cases hzb : z = b
  · subst hzb; rw [h.diag, hex.1.1]
  rw [hex.2 z hza hzb, one_mul]

/-- **Exact twins have at most four neighbours** (minimality applied to a 7-vertex subquiver). -/
theorem twin_nbr_le_four {a b : V} (hab : a ≠ b) (hex : Exact S a b 1) :
    (Finset.univ.filter (fun z => S a z ≠ 0)).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C', hC', hC'5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Finset.univ.filter (fun z => S a z ≠ 0)).card
    by omega)
  have hPc' : (insert a (insert b C')).card ≤ 7 := by
    have := Finset.card_insert_le a (insert b C'); have := Finset.card_insert_le b C'; omega
  set P : Finset V := insert a (insert b C') with hP
  have hPc : P.card ≤ 7 := hPc'
  obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
    by_contra hall; push Not at hall
    have : (Finset.univ : Finset V) ⊆ P := fun z _ => hall z
    have := Finset.card_le_card this; rw [Finset.card_univ] at this; have := h.card8; omega
  obtain ⟨Θ, hΘ, hΘout⟩ := h.fib_set (· ∈ P) hx
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have out0 : ∀ u z, z ∉ P → Θ.mat u z = 0 := by
    intro u z hz
    rw [FibSys.mat_eq_sum]
    exact Finset.sum_eq_zero fun j _ => Θ.contrib_of_not_mem' (fun i => hΘout j i z hz) u
  have hrow : ∀ z, Θ.mat a z = Θ.mat b z := by
    intro z
    by_cases hz : z ∈ P
    · rw [hΘ a z haP hz, hΘ b z hbP hz, h.exact_row hab hex]
    · rw [out0 a z hz, out0 b z hz]
  have hsub : C' ⊆ Θ.nbr a := by
    intro z hz
    have hzP : z ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hΘ a z haP hzP]; exact (Finset.mem_filter.1 (hC' hz)).2
  have h5 : 5 ≤ (Θ.nbr a).card := hC'5 ▸ Finset.card_le_card hsub
  obtain ⟨m, hm⟩ : (C').Nonempty := Finset.card_pos.1 (by omega)
  have hmΘ : Θ.mat a m ≠ 0 := (Finset.mem_filter.1 (hsub hm)).2
  rcases Θ.twin_fibre_or_disjoint hab hrow hmΘ with ⟨j, i, ha, hb⟩ | hdis
  · have := Θ.card_nbr_le_four_of_pair ha hb hab; omega
  · have := Θ.card_nbr_le_four_of_sat (a := a) (fun z hz => by
      obtain ⟨j, j', h1, h2, h3, h4, -⟩ := Θ.twin_nbr_two hrow hdis (Finset.mem_filter.1 hz).2
      exact ⟨j, j', fun e => hdis j h1 (e ▸ h3), h2, h4⟩)
    omega

end MND

end QuiverMutation.FeST
