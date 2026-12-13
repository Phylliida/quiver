import QuiverMutation.CEFam.Geometry
import QuiverMutation.Ren.Pair38

/-!
# Geometry of the 38-vertex representatives (COMPUTABLE-FAMILIES.md §2)

The representatives of `NormRoute.universal_pairs38` are the frame quivers
`tgtN3 (renRelsOfFP P) ξRen u` (`u` a word in the two generators), of size
`NSC3of (GN …).length = 38`. They are connected and all-even, have the same support and the same
labelled kernel over `ℚ`, rank `22` and corank `16`. These are properties of the representatives,
not a claim that mutation preserves kernel or support.
-/

namespace CEFam.Geometry

open Tang QuiverMutation Matrix NormRoute WordProblem

/-- **Geometry shared by the 38-vertex representatives** (COMPUTABLE-FAMILIES.md §2). -/
theorem geometry38 (P : Ren.SmallPresentationStatements.FP 2 3) :
    NSC3of (GN (renRelsOfFP P) ξRen).length = 38 ∧
    ∀ u v : Word 2,
      ((tgtN3 (renRelsOfFP P) ξRen u).map (Int.cast : ℤ → ℚ)).rank = 22 ∧
      Module.finrank ℚ (LinearMap.ker
        ((tgtN3 (renRelsOfFP P) ξRen u).map (Int.cast : ℤ → ℚ)).mulVecLin) = 16 ∧
      (∀ i j, Even (tgtN3 (renRelsOfFP P) ξRen u i j)) ∧
      (∀ i j, Relation.ReflTransGen (fun a b => tgtN3 (renRelsOfFP P) ξRen u a b ≠ 0) i j) ∧
      (∀ i j, tgtN3 (renRelsOfFP P) ξRen u i j = 0 ↔ tgtN3 (renRelsOfFP P) ξRen v i j = 0) ∧
      (∀ x, (tgtN3 (renRelsOfFP P) ξRen u).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 ↔
        (tgtN3 (renRelsOfFP P) ξRen v).map (Int.cast : ℤ → ℚ) *ᵥ x = 0) := by
  have hlen : (renRelsOfFP P).length = 3 := renRelsOfFP_length P
  have hodd : Odd (renRelsOfFP P).length := by rw [hlen]; decide
  have hN : NSC3of (GN (renRelsOfFP P) ξRen).length = 38 := by rw [NSC3of_GN, hlen]
  have hm : (GN (renRelsOfFP P) ξRen).length = 9 := by
    have := NSC3of_eq (GN (renRelsOfFP P) ξRen).length; omega
  refine ⟨hN, fun u v => ?_⟩
  have hr : ((tgtN3 (renRelsOfFP P) ξRen u).map (Int.cast : ℤ → ℚ)).rank = 22 :=
    (rank_tgt (renRelsOfFP P) ξRen hodd u).trans (by rw [hm])
  refine ⟨hr, ?_, even_tgt _ _ u, connected_tgt _ _ u, support_tgt _ _ u v,
    ker_tgt _ _ hodd u v⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    ((tgtN3 (renRelsOfFP P) ξRen u).map (Int.cast : ℤ → ℚ)).mulVecLin
  unfold Matrix.rank at hr
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

end CEFam.Geometry
