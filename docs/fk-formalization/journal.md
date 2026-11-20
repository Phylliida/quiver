# Removing the axiom fuKeller_gvec_mutation — coordinator journal

Started 2026-11-20 at the user's request ("yes let's do fu keller next"), after Speyer–Thomas was
formalized (docs/st-formalization/). Same workflow: blueprint agent, then milestone agents strictly
one at a time; coordinator verifies (build, no sorry, #print axioms) and commits.

Axiom: `lean/QuiverMutation/Axioms/FuKeller.lean` (Fu–Keller Thm 6.3(e) = FZ IV Conj 7.12, acyclic,
principal coefficients). Consumers (with clusterModel_exists): theoremB', TF.theoremB, tauShift,
select_pass', select_exists', perronNO', chain.

Queue:
1. [done] Blueprint → BLUEPRINT.md. Axiom used once (hasGVecAt_backFrom in FKChain.lean →
   backFrom_neg_round → Lemma D → tauShift/theoremB'/select/perronNO/chain). Literature route (NZ +
   FZ IV) needs sign-coherence of c-vectors for patterns started at EVERY seed of the classes of
   B⁰ and −B⁰ (SCBoth); Lean has it only for the acyclic initial seed (ST). Phase I (M1–M7,
   ~2.2–3k lines): FK from SCBoth. Phase II (prove SCBoth, DWZ/GHKK/categorical): ≥20k lines.
   → decision needed from user (swap FK for a sign-coherence axiom / Phase II / Route B / stop).
- 2026-11-20: user: 'I don't mind using the existing proof from the literature, no need to avoid the axiom' → told blueprint agent: Route A only (formalize the literature proof of FK 6.3(e)/FZ IV Conj 7.12; any source, cheapest on top of current Lean), skip Route B.
