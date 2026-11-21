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
   → user chose Phase I + Phase II.
2. [running] Phase I M1: FK/Defs.lean, FK/RootNZ.lean.
3. [queued] Phase II scoping blueprint (prove SCMutAcyclic). Then Phase I M2..M6, M7 swap after Phase II.
- 2026-11-20: user: 'I don't mind using the existing proof from the literature, no need to avoid the axiom' → told blueprint agent: Route A only (formalize the literature proof of FK 6.3(e)/FZ IV Conj 7.12; any source, cheapest on top of current Lean), skip Route B.
- 2026-11-20: user chose 'Phase I + Phase II' (full removal). Phase I M1 launched now; Phase II scoping blueprint
  to be launched when an agent slot frees (adjacent-descent Lean agent running; max two agents).
- 2026-11-20: both agents (FK M1, adjacent D) stopped by user accidentally; could not resume; relaunched fresh (FK M1 continues from drafts Defs.lean/RootNZ.lean; D from scratch).

## 2026-11-20 (post-compact)
- FK M1 resume agent reported done (no Lean changes; PROGRESS.md new). Verifying: lake build FK.RootNZ, grep sorry/axiom, #print axioms, closure. Then commit, launch FK M2 + Phase II scoping blueprint when slots allow (adj-D agent still running => 1 slot).
- M1 verified (build ok, 27 decls standard axioms, closure 38 modules w/o FuKeller/FKChain/ClusterIndex/ClusterCat). Committing; launching M2 agent next.
- M1 committed 08950d0. M2 agent launched (FK/LeftEndGen.lean, journal M2-journal.md). Phase II scoping blueprint queued for when adj-D agent finishes.
- D committed 6083c5e. Phase II scoping blueprint agent launched (PHASE2-BLUEPRINT.md, phase2-scoping-journal.md). Running: M2 + Phase II scoping (2 agents).
- M2 agent reported done (LeftEndGen.lean 343 lines). Verifying.
- M2 verified (build ok, 54 FK constants standard axioms). Committing; launching M3.
- M2 committed 70521a0; M3 agent launched. Dependency check: theoremA does not import tu_arrow; AStep.isUnitri no; exists_astep_of_pos, prop_descent, adj_descent_correct, theoremBp, axis_chamber all use tu_arrow (arrow form of Thm M).
- M3 agent done (Duality.lean 196 lines). Verifying.
- M3 verified (68 FK constants standard axioms). Committing; launching M4.
- M3 committed b020dba; M4 agent launched (FK/Transition.lean). Phase II scoping still running.
- M4 agent done (Transition.lean 132 lines). Verifying.
- M4 verified (87 FK constants incl internal, standard axioms; closure clean). Committing; launching M5.
- M4 committed 1be3181; M5 agent launched (FK/Transport.lean).
- Phase II scoping done: PHASE2-BLUEPRINT.md (GHKK via Nakanishi monograph; Stage A ~1.6-2.6k lines to gate G1, Stage B 12-25k; total ~20k). Key finding: all consumers also need clusterModel_exists, so Phase II only shortens axiom lists 2->1; Option Z (strengthen ClusterCat axiom w/ Dehy-Keller index sign-coherence, 300-600 lines) needs user approval. AWAITING USER DECISION. Usage limit hit 2026-11-20; M5 agent stopped (resume from M5-journal.md).
- 2026-11-20 limit reset: resuming M5 with a fresh agent from M5-journal.md. Phase II decision still pending with user.
- M5 verified by orchestrator (file complete when agent stopped): build ok, 182 FK constants standard axioms, closure clean. PROGRESS M5 section written. Committing; launching M6.
- M5 committed d6e9e01; M6 agent launched (FK/Separation.lean, FK/Main.lean). Phase II decision pending with user.
- USER DECISION 2026-11-20: remove ALL axioms eventually, whatever it takes, no half measures. Option Z rejected. Next: joint scoping of clusterModel_exists removal + Phase II route choice.
- Launched unified scoping agent (docs/axiom-removal/BLUEPRINT.md): both axioms, key question whether clusterModel_exists consumers can be rewritten combinatorially (Phase I + SC + ST) vs concrete cluster category; routes U1 GHKK+rewrite, U2 cluster category, U3 other. Phase II Stage A on hold until it reports.
User memory: goal = zero axioms, no half measures.
- M6 agent done (Separation 307, Main 69). Verifying.
- M6 verified (225 FK constants standard axioms; closure clean). PHASE I COMPLETE. M7 swap waits on SCBoth source (Phase II, per unified scoping).

## 2026-11-20 unified scoping result
- docs/axiom-removal/BLUEPRINT.md: route U0 (no category, no Phase II): (F1) Lemma D sign form via ST order + Neumann series + Weyl lemma (new, I checked the argument), (F2) source-round re-rooting via LeftEnd, port consumers to classes, delete both axioms. ~4.5k lines, M-A1..M-A8, gates G0-G4. G0 needs user confirm (U0; deleting unused FK axiom = removal). Starting M-A1 (Weyl lemma) now.
- M-A1 agent launched (Comb/Weyl.lean).
- M-A1 done (Comb/Weyl.lean 467, 33 decls). Verifying.
- M-A1 verified (77 constants standard axioms, closure clean). Committing; launching M-A2 (F1, DualSign).
- c1ef6d0 M-A1 committed; M-A2 agent launched (Comb/DualSign.lean, gate G1 after). Running: termination agent + M-A2.
- M-A2 done: F1 fully proved (DualSign 493 lines; M-A1+A2 = 960 < 2.3k) => G1 PASS. Verifying.
- M-A2 verified (122 Comb constants standard axioms; closure clean). G1 PASS. Committing; launching M-A3 (Reroot).
- 907cf05 M-A2 committed (G1 pass); M-A3 agent launched (Comb/Reroot). Running: termination + M-A3. Pending user answer: add items 1-5 (select/finite/components/small n/asserts) to adj.sage?
- M-A3 verified (235 Comb constants standard axioms; closure clean). Committing. G2 reached: M-A4 needs user approval to edit/delete existing cluster files.
- USER G2 APPROVAL (16:22): proceed with M-A4+ (rewire existing files); at M-A8 move old files to a backup folder instead of deleting.
- M-A4 agent launched (Comb/TauShift + rewire SignStable/TheoremBT2/Discharged; no deletions). Running: termination (first-found) + M-A4.
- M-A4 verified: full lake build OK (8507), tauShift/theoremB'/TF.theoremB/TF.signstable standard axioms. Committing. Next: M-A5 (select, lambda+ side).
- d33ec1f M-A4 committed; M-A5 agent launched. kerB_selected tests running.
- HANDOFF written in docs/adjacent-descent/journal.md (usage-limit pause). Running: termination(SELECT search), proof, M-A5.
- M-A5 done (PerronSign 126 + edits). Verifying full build + axioms.
- M-A5 verified (full build 8508 OK; select_pass/unique/exists/perronNO primed axiom-free). Committing; launching M-A6.
- 9401472 M-A5 committed; M-A6 agent launched (SelectMinus). Running: termination(SELECT search) + M-A6.
- M-A6 done. Verifying full build + axioms.
- M-A6 verified; committing; launching M-A7 (chain).
- 26dab81 M-A6 committed; M-A7 agent launched (chain). Pending user decision on pipeline fix (subquiver filter + R1/R3, or cap).
- M-A7 done: chain axiom-free; clusterModel_exists unused; FK axiom used only by object layer + unused leftovers. Verifying.
- M-A7 verified (chain axiom-free). Committing; launching M-A8 (re-point leftovers, move 9 object-layer files to lean/old/, delete axioms from build, docs).
- 6575760 M-A7 committed; M-A8 agent launched (move object layer to lean/old/, zero axioms, docs).
- M-A8 done (9 files git mv to lean/old/, ObjectLevel.lean, docs). Verifying.
- M-A8 verified: full build 8500 OK, no axiom decls, Tests/Axioms all standard (7396 constants). ZERO AXIOMS. Committing.
