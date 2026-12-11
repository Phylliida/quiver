import QuiverMutation.FeST.FinalCrit
import QuiverMutation.FeST.MinNonDec

/-!
# Standing hypotheses of [FeST, §5] and the cut lemma (SURF5b)

`MND S`: `S` is skew-symmetric, minimal non-decomposable, and has at least 8 vertices.  Under `MND`,
`razval1` ([FeST, Prop 4.4]) becomes the **cut lemma** `MND.cut`: no vertex `b` separates a connected set `A`
with `3 ≤ |A| ≤ n - 3` from the rest.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Standing hypotheses of [FeST, §5] (a minimal non-decomposable quiver with at least 8 vertices). -/
structure MND (S : Matrix V V ℤ) : Prop where
  skew : ∀ u w, S w u = -S u w
  nondec : ¬ Decomposable S
  dec : ∀ u, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val)
  card8 : 8 ≤ Fintype.card V

/-- Paths staying in `U` until they leave it through `b`. -/
lemma reach_of_closed {S : Matrix V V ℤ} {U : Finset V} {b : V}
    (hsep : ∀ y ∈ U, ∀ z, z ∉ U → z ≠ b → S y z = 0) {y x : V} (hy : y ∈ U)
    (h : Relation.ReflTransGen (fun a c => S a c ≠ 0) y x) :
    (x ∈ U ∧ Relation.ReflTransGen (fun a c => a ∈ insert b U ∧ c ∈ insert b U ∧ S a c ≠ 0) y x) ∨
      Relation.ReflTransGen (fun a c => a ∈ insert b U ∧ c ∈ insert b U ∧ S a c ≠ 0) y b := by
  induction h with
  | refl => exact Or.inl ⟨hy, Relation.ReflTransGen.refl⟩
  | @tail x x' _ hxx ih =>
    rcases ih with ⟨hxU, hp⟩ | hp
    · by_cases hx'U : x' ∈ U
      · exact Or.inl ⟨hx'U, hp.tail ⟨Finset.mem_insert_of_mem hxU, Finset.mem_insert_of_mem hx'U, hxx⟩⟩
      · by_cases hx'b : x' = b
        · subst hx'b
          exact Or.inr (hp.tail ⟨Finset.mem_insert_of_mem hxU, Finset.mem_insert_self _ _, hxx⟩)
        · exact absurd (hsep x hxU x' hx'U hx'b) hxx
    · exact Or.inr hp

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

lemma diag (x : V) : S x x = 0 := by have := h.skew x x; omega

lemma ne_of_ne {x y : V} (hxy : S x y ≠ 0) : x ≠ y := by rintro rfl; exact hxy (h.diag x)

lemma symm_ne {x y : V} (hxy : S x y ≠ 0) : S y x ≠ 0 := by rw [h.skew]; exact neg_ne_zero.2 hxy

/-- A fibre system of `S ∖ x`. -/
lemma fib (x : V) : ∃ Φ : FibSys V, (∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) ∧ ∀ j i, x ∉ Φ.F j i := by
  obtain ⟨Φ, h1, h2⟩ := exists_fibSys_off x (h.dec x)
  exact ⟨Φ, h1, h2⟩

lemma conn : QConn S := MinNonDec.qconn h.skew ⟨h.nondec, h.dec⟩

/-- If all edges leaving `U` go to `b`, every vertex of `U` reaches `b` inside `U ∪ {b}` (given a vertex
outside `U ∪ {b}`). -/
lemma reach_b {U : Finset V} {b : V} (hsep : ∀ y ∈ U, ∀ z, z ∉ U → z ≠ b → S y z = 0) {z : V} (hzU : z ∉ U)
    (hzb : z ≠ b) {y : V} (hy : y ∈ U) :
    Relation.ReflTransGen (fun a c => a ∈ insert b U ∧ c ∈ insert b U ∧ S a c ≠ 0) y b := by
  rcases reach_of_closed hsep hy (h.conn y z) with ⟨hzU', -⟩ | hp
  · exact absurd hzU' hzU
  · exact hp

/-- **Cut lemma** (from `razval1`, [FeST, Prop 4.4]). -/
theorem cut (b : V) (A : Finset V) (hbA : b ∉ A) (hA3 : 3 ≤ A.card) (hAn : A.card + 3 ≤ Fintype.card V)
    (hAc : GConn S A) (hsep : ∀ y ∈ A, ∀ z, z ∉ A → z ≠ b → S y z = 0) : False := by
  set D : Finset V := Finset.univ \ insert b A with hD
  have memD : ∀ v, v ∈ D ↔ v ≠ b ∧ v ∉ A := by
    intro v; simp [hD, Finset.mem_insert]
  have hbD : b ∉ D := fun hb => ((memD b).1 hb).1 rfl
  have hcardD : D.card = Fintype.card V - (A.card + 1) := by
    rw [hD, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hbA]
  have hD2 : 2 ≤ D.card := by rw [hcardD]; omega
  have hsepD : ∀ y ∈ D, ∀ z, z ∉ D → z ≠ b → S y z = 0 := by
    intro y hy z hz hzb
    have hzA : z ∈ A := by by_contra hzA; exact hz ((memD z).2 ⟨hzb, hzA⟩)
    rw [h.skew]; rw [hsep z hzA y ((memD y).1 hy).2 ((memD y).1 hy).1]; rfl
  obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨d0, hd0⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
  have hDc : GConn S (insert b D) := by
    have rb : ∀ y ∈ insert b D, Relation.ReflTransGen
        (fun a c => a ∈ insert b D ∧ c ∈ insert b D ∧ S a c ≠ 0) y b := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · exact h.reach_b hsepD (fun h' => ((memD a0).1 h').2 ha0) (fun h' => hbA (h' ▸ ha0)) hy
    have hsym : Symmetric (fun a c => a ∈ insert b D ∧ c ∈ insert b D ∧ S a c ≠ 0) :=
      fun a c hac => ⟨hac.2.1, hac.1, h.symm_ne hac.2.2⟩
    intro x hx y hy
    exact (rb x hx).trans (Relation.ReflTransGen.symmetric hsym (rb y hy))
  have hbA' : ∃ x ∈ A, S b x ≠ 0 := by
    have hp := h.reach_b hsep (fun h' => ((memD d0).1 hd0).2 h') ((memD d0).1 hd0).1 ha0
    rcases Relation.ReflTransGen.cases_tail hp with hab | ⟨x, -, hx, -, hxb⟩
    · exact absurd (hab ▸ ha0) hbA
    · rcases Finset.mem_insert.1 hx with rfl | hxA
      · exact absurd (h.diag x) hxb
      · exact ⟨x, hxA, h.symm_ne hxb⟩
  refine h.nondec (razval1 h.skew h.dec b A D hbA hbD ?_ ?_ ?_ hA3 hD2 hAc hDc hbA')
  · exact Finset.disjoint_left.2 fun x hxA hxD => ((memD x).1 hxD).2 hxA
  · intro v hvb; by_cases hv : v ∈ A
    · exact Or.inl hv
    · exact Or.inr ((memD v).2 ⟨hvb, hv⟩)
  · intro x y hx hy; exact hsep x hx y ((memD y).1 hy).2 ((memD y).1 hy).1

end MND

end QuiverMutation.FeST
