import QuiverMutation.BBH.Erratum
import QuiverMutation.BBH.Thm42c
import QuiverMutation.BBH.SlicesDense
import QuiverMutation.BBH.SlicesFD
import QuiverMutation.BBH.Thm51Closure
import QuiverMutation.BBH.Thm51False
import QuiverMutation.BBH.Appendix

/-! Axiom check for the BBH2 headline theorems (expected: `propext`, `Classical.choice`,
`Quot.sound`). -/

open QuiverMutation.BBH

-- erratum
#print axioms bbh_erratum
-- Lemma 4.1
#print axioms slice_ellipse
#print axioms isBounded_slice
#print axioms slice_empty_iff
#print axioms slice_orbit_dense
#print axioms slice_no_fundamental_domain
#print axioms slice_two_lines
#print axioms slice_two_trivial
#print axioms slice_two_swap
#print axioms slice_two_translate
#print axioms bbh_lemma_4_1b_fd
#print axioms slice_hyperbola
#print axioms slice_lines_of_eq
#print axioms bbh_lemma_4_1c_components
#print axioms slice_orbit_unbounded
#print axioms bbh_lemma_4_1c_fd
-- Theorem 4.2
#print axioms gradM_eq_zero_iff
#print axioms origin_isolated_VC0
#print axioms bbh_thm_4_2a_smooth
#print axioms bbh_thm_4_2a_cone
#print axioms bbh_thm_4_2b
#print axioms bbh_thm_4_2c
#print axioms bbh_thm_4_2d_compact
#print axioms bbh_thm_4_2d_zero
#print axioms bbh_thm_4_2d_false
#print axioms bbh_thm_4_2e_false
-- Theorem 5.1
#print axioms real_clusterCyclic_iff
#print axioms inFR_unique
#print axioms bbh_thm_5_1a
#print axioms bbh_thm_5_1a_false
#print axioms two_F_points_in_closure
#print axioms bbh_thm_5_1b
-- Appendix
#print axioms happel_sum
#print axioms bbh_appendix_happel_side
#print axioms bbh_appendix_orbit
