import QuiverMutation.FeST.Matching
import QuiverMutation.FeST.Enum.Assembly
import QuiverMutation.FeST.Converse

/-!
# [FeST, Thm 5.2] and the classification of mutation-finite quivers (SURF5d)

* `MND.locCrit`: an MND quiver (minimal non-decomposable, `≥ 8` vertices) satisfies the local criterion
  `LocCrit` (simple arrows `MND.simple`, oriented triangles `MND.orient`, no diamonds `MND.matching`, no claws
  `MND.three`), hence is decomposable (`LocCrit.decomposable`) — a contradiction.
* **`fest_thm_5_2`** ([FeST, Thm 5.2]): a minimal non-decomposable quiver has at most 7 vertices.
* **`fest_classification`** ([FeST, Main Theorem / Thm 6.1]): a connected mutation-finite skew-symmetric quiver
  with at least 3 vertices is block-decomposable or mutation-equivalent to one of the eleven exceptional quivers
  `E₆, E₇, E₈, Ẽ₆, Ẽ₇, Ẽ₈, E₆^(1,1), E₇^(1,1), E₈^(1,1), X₆, X₇`.
* `fest_classification_iff`, `fest_main_theorem`: the equivalences, with the converse
  `mutFinite_of_decomposable_or_exceptional`; in `fest_main_theorem` block-decomposability is replaced by
  "signed adjacency matrix of an ideal triangulation of a (connected) bordered surface"
  (`decomposable_iff_gluing_conn`, [FST, Thm 13.3]).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation QuiverMutation.Surfaces Classical

namespace MND

variable {V : Type} [DecidableEq V] [Fintype V] {S : Matrix V V ℤ} (h : MND S)
include h

/-- An MND quiver satisfies the local criterion. -/
theorem locCrit : LocCrit S where
  skew := h.skew
  simple := h.simple
  orient := h.orient
  matching := h.matching
  three := fun v a b c ha hb hc hab hac hbc => h.three v a b c ha hb hc hab hac hbc

/-- There is no MND quiver. -/
theorem elim : False := h.nondec h.locCrit.decomposable

end MND

/-- **[FeST, Thm 5.2]**: every minimal non-decomposable quiver has at most seven vertices. -/
theorem fest_thm_5_2 {V : Type} [DecidableEq V] [Fintype V] {S : Matrix V V ℤ} (hS : ∀ u w, S w u = -S u w)
    (h : MinNonDec S) : Fintype.card V ≤ 7 := by
  by_contra h8
  push Not at h8
  exact (MND.mk hS h.1 h.2 (by omega)).elim

/-- **Classification of mutation-finite quivers** ([FeST, Main Theorem and Thm 6.1]): a connected
skew-symmetric mutation-finite quiver with at least three vertices is block-decomposable or of exceptional
type (mutation equivalent to one of `E₆, E₇, E₈, Ẽ₆, Ẽ₇, Ẽ₈, E₆^(1,1), E₇^(1,1), E₈^(1,1), X₆, X₇`). -/
theorem fest_classification {n : ℕ} (S : Mat n) (hS : IsSkew S) (hc : QConn S) (hn : 3 ≤ n)
    (hf : MutFinite S) : Decomposable S ∨ IsExceptionalType S := by
  by_cases hd : Decomposable S
  · exact Or.inl hd
  right
  obtain ⟨U, hU⟩ := exists_minNonDec S hd
  have hUs : ∀ v w, restr S U w v = -restr S U v w := fun v w => hS v.1 w.1
  have hUc := MinNonDec.qconn hUs hU
  have h2 : ∀ i j, |S i j| ≤ 2 := fun i j => by
    have := (fest_thm_2_6 S hS hc hn).1 hf [] i j
    simpa [mutateSeq] using this
  have hU3 : 3 ≤ U.card := by
    by_contra hlt
    push Not at hlt
    exact hU.1 (Enum.decomposable_of_card_le_two (restr S U) hUs (fun v w => h2 _ _)
      (by rw [Fintype.card_coe]; omega))
  have hU7 : U.card ≤ 7 := by
    have := fest_thm_5_2 hUs hU
    rwa [Fintype.card_coe] at this
  exact Enum.exceptional_of_nondec_sub S hS hc hf U hU3 hU7 hUc hU.1

/-- **[FeST, Main Theorem]** (block-decomposable form): a connected skew-symmetric quiver with at least three
vertices is mutation-finite iff it is block-decomposable or of exceptional type. -/
theorem fest_classification_iff {n : ℕ} (S : Mat n) (hS : IsSkew S) (hc : QConn S) (hn : 3 ≤ n) :
    MutFinite S ↔ Decomposable S ∨ IsExceptionalType S :=
  ⟨fest_classification S hS hc hn, mutFinite_of_decomposable_or_exceptional S⟩

/-- **[FeST, Main Theorem]** (surface form): a connected skew-symmetric quiver with at least three vertices is
mutation-finite iff it is (up to relabelling) the signed adjacency matrix of an ideal triangulation of a
connected bordered surface with marked points, or mutation equivalent to one of the eleven exceptional
quivers. -/
theorem fest_main_theorem {n : ℕ} (S : Mat n) (hS : IsSkew S) (hc : QConn S) (hn : 3 ≤ n) :
    MutFinite S ↔
      (∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (G : Gluing D) (e : Fin n ≃ Arc G.α),
        G.Connected ∧ ∀ v w, G.Bmat (e v) (e w) = S v w) ∨ IsExceptionalType S := by
  rw [fest_classification_iff S hS hc hn, decomposable_iff_gluing_conn S hc]

end QuiverMutation.FeST
