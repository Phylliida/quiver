import QuiverMutation.FeST.Exceptional

/-!
# The "if" direction of the FeST classification (SURF3, FeST part (2))

[FeST, Main Theorem and Thm 6.1], converse direction: signed adjacency matrices of ideal triangulations
([FST, Cor 12.2]) and quivers mutation equivalent to one of the eleven exceptional quivers ([DO]) are
mutation-finite.
-/

namespace QuiverMutation.FeST

open QuiverMutation.Surfaces

/-- **Converse of the FeST classification**: a quiver which is (up to relabelling) the signed adjacency
matrix of an ideal triangulation, or which is mutation equivalent to one of `E₆, E₇, E₈, Ẽ₆, Ẽ₇, Ẽ₈,
E₆^(1,1), E₇^(1,1), E₈^(1,1), X₆, X₇`, has a finite mutation class. -/
theorem mutFinite_of_surface_or_exceptional {n : ℕ} (B : Mat n)
    (h : (∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (G : Gluing D) (e : Fin n ≃ Arc G.α),
      ∀ v w, G.Bmat (e v) (e w) = B v w) ∨ IsExceptionalType B) : MutFinite B := by
  rcases h with ⟨D, _, _, G, e, hB⟩ | h
  · exact mutFinite_of_gluing G e hB
  · exact h.mutFinite

/-- Block-decomposable quivers and quivers of exceptional type are mutation-finite. -/
theorem mutFinite_of_decomposable_or_exceptional {n : ℕ} (B : Mat n)
    (h : Decomposable B ∨ IsExceptionalType B) : MutFinite B := by
  rcases h with h | h
  · exact h.mutFinite
  · exact h.mutFinite

end QuiverMutation.FeST
