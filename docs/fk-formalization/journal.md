# Removing the axiom fuKeller_gvec_mutation — coordinator journal

Started 2026-11-20 at the user's request ("yes let's do fu keller next"), after Speyer–Thomas was
formalized (docs/st-formalization/). Same workflow: blueprint agent, then milestone agents strictly
one at a time; coordinator verifies (build, no sorry, #print axioms) and commits.

Axiom: `lean/QuiverMutation/Axioms/FuKeller.lean` (Fu–Keller Thm 6.3(e) = FZ IV Conj 7.12, acyclic,
principal coefficients). Consumers (with clusterModel_exists): theoremB', TF.theoremB, tauShift,
select_pass', select_exists', perronNO', chain.

Queue:
1. [running] Blueprint agent → docs/fk-formalization/BLUEPRINT.md.
