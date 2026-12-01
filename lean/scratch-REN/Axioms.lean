import QuiverMutation.Ren.UniversalGroup.Higman.Theorem
import QuiverMutation.Ren.Main
import QuiverMutation.Ren.Bridge
import QuiverMutation.Ren.QuiverN

/-! # Axiom audit of the Ren backport (milestone R4)

Every result below must depend only on `[propext, Classical.choice, Quot.sound]`.
Run with `lake env lean scratch-REN/Axioms.lean` from `lean/`. -/

-- R1: Higman's embedding theorem
#print axioms Ren.UniversalGroup.higman_embedding
#print axioms Ren.UniversalGroup.effective_two_generator_embedding
#print axioms Ren.UniversalGroup.exists_finitely_presented_universal_group

-- R2: the four public theorems of `SmallPresentation.lean` (`Ren/Main.lean`)
#print axioms Ren.SmallPresentationStatements.exists_two_three_universal_with_abelianization_Z
#print axioms Ren.SmallPresentationStatements.exists_two_four_universal_adian_rabin_family
#print axioms Ren.SmallPresentationStatements.exists_torsion_free_two_four_with_abelianization
#print axioms Ren.SmallPresentationStatements.exists_torsion_free_two_five_adian_rabin_family

-- R3: the bridge
#print axioms Tang.ren_undecidable_quiver
#print axioms Tang.ren_torsionfree_undecidable_quiver

-- R5: the norm route
#print axioms NormRoute.ren_undecidable_quiver40
#print axioms NormRoute.ren_undecidable_quiver38
