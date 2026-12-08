import QuiverMutation.BBH.Finite
import QuiverMutation.BBH.Roots
import QuiverMutation.BBH.Coxeter

/-! Axiom check for the BBH headline theorems (expected: `propext`, `Classical.choice`, `Quot.sound`). -/

open QuiverMutation.BBH

-- quiver level (Basic, Classify)
#print axioms isAcyclic_cycQ_iff
#print axioms bbh_mutation_rule
#print axioms bbh_markov_mutation_invariant
#print axioms markovC_mutate0
#print axioms bbh_thm_1_2
#print axioms bbh_mutationCyclic_iff
#print axioms bbh_thm_1_1
#print axioms bbh_thm_1_1_list
#print axioms bbh_lemma_3_3a
#print axioms bbh_appendix_markov
-- orbit level (Orbit, Theorems, Extra, Finite)
#print axioms bbh_lemma_3_1
#print axioms exists_inF_of_inST
#print axioms inF_unique
#print axioms bbh_lemma_5_2a
#print axioms bbh_lemma_5_2b
#print axioms bbh_lemma_5_2c
#print axioms bbh_thm_1_2_3
#print axioms bbh_thm_1_2_5
#print axioms bbh_lemma_3_3b
#print axioms bbh_acyclic_iff_orbit_nonpos
#print axioms bbh_lemma_2_1a
#print axioms bbh_lemma_2_1b
#print axioms bbh_lemma_2_1c
#print axioms bbh_lemma_2_1d
#print axioms bbh_lemma_2_1e
#print axioms bbh_lemma_2_1f
#print axioms bbh_cor_1_3_1
#print axioms bbh_cor_1_3_2
#print axioms bbh_cor_5_3
#print axioms bbh_infinitely_many_orbits_four
-- m± (Roots), Coxeter
#print axioms bbh_thm_1_2_4
#print axioms bbh_thm_1_1_4
#print axioms bbh_trace_coxeter
#print axioms bbh_charpoly_coxeter
#print axioms bbh_lemma_3_2
