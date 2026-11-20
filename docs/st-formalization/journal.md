# Journal: formalizing Speyer–Thomas's own proof (axiom `speyerThomas`)

User (2026-11-19): "let's spin up agents one at a time to formalize Speyer-Thomas's own proof".
Previously estimated: faithful route is very large (path algebras, Ext, exceptional sequences,
braid group, Igusa–Schiffler, derived/cluster categories, CK/FK dictionary); user chose it anyway.

## Process
- Agents strictly one at a time (user + memory: max two; here explicitly serial).
- Each agent: one milestone, new leaf Lean files only, `lake build` clean, no sorry, reports
  `#print axioms`; journal in this directory; no commits (coordinator reviews and commits).
- Target: replace `axiom speyerThomas` (lean/QuiverMutation/Axioms/Literature.lean) by a theorem
  with the same statement, proved from Mathlib only.

## Queue
1. [done] Blueprint agent → BLUEPRINT.md (1037 lines). Key: ST Thm 1.4 needs NO cluster categories
   (Reading–Speyer covering + ST framework); concrete Rep model over a field, no derived category.
   Milestones M1–M13 (+ fallback F1–F5); ~13–20k lines with descent lemma (M11), 25–40k without.
2. [done] M1: ST/Prelim.lean (343) + ST/Rep.lean (835); euler needs hskew too; extra M2 interface
   (homPost/extPost/…, SES row exactness, RepIso); snake-lemma probe in PROGRESS.md.
3. [done, reviewed by coordinator 2026-11-19: proof checked] M11: descent lemma proved on paper (descent.md): mutate at a
   paired term of minimal dimension; every class weakly shrinks. Fallback F1–F5 not needed (if proof holds).
4. [done] M2: ST/SubRep.lean (203) + ST/LES.lean (695): ker/coker/im, both 6-term sequences, connecting
   maps (connPre = minus pushout), Ext¹ bifunctor, right exactness, IsTri.ext_left/right/cls as blueprint.
5. [done] M3: ST/Ext1.lean (1017): mono_or_epi, univMap*_mono_or_epi, hom_eq_zero_or_ext_eq_zero (only
   needs Ext¹(F,E)=0), homExt_acyclic (any exceptional sequence), universal extensions, M11 exports.
6. [done] M4: ST/Mutation.lean (1147): lmutD/rmutD, specs exactly as blueprint, L4.6 both directions,
   L4.7 in general degree form (agent reports [ST] L4.7 literally false for κ≠1 — UNVERIFIED by coordinator;
   L4.18 only uses κ=1), lmut/rmut_adj and block versions for M6.
7. [done] M5: ST/Noncrossing.lean (633): baseNC, gram_unitri, conditions (statements = blueprint),
   linear independence exports for M12b, sorting/positives-first, NC API.
8. [done] M6: ST/CanMutate.lean (824): passSet/ncMut/cmut = blueprint; IsNoncrossing.ncMut ([ST L4.18], no
   hskew/hup needed), cls_ncMut, isRealRoot_ncMut, passSet table, descent exports.
9. [done] M7: ST/OnlyIf.lean (191): speyerThomas_onlyIf, type = axiom forward direction (with_reducible rfl,
   re-checked by coordinator), std axioms only. Axiom NOT split (user: wait for the whole proof).
10. [done] M8: ST/HurwitzBasic/HurwitzWords/Hurwitz.lean (1712): hurwitz_transitive (gap in IS L1.10 filled);
    axioms re-checked by coordinator (std only).
11. [done] M9: ST/Braid.lean (282): braidAct, cls_braidWord (exact), exists_noncrossing_of_conditions
    (= blueprint), IS Thm 4.1 (2)⇒(1), [ST §8] as IsExcSeq.isNoncrossing (implicit step made explicit).
12. [done] M10: ST/Reach.lean (348): Reachable, NCConnected (with real-root hyp), reachable_cmut_iff,
    speyerThomas_if_of_connected; coordinator checked: onlyIf + if_of_connected (given NCConnected) =
    axiom's exact statement (with_reducible rfl). Only NCConnected remains (M12).
13. [done] M12a: ST/Chain.lean (256) no_nonneg_chain, no_local_min; ST/SignedSimple.lean (178)
    exists_simple_of_gram (Lemma 6). Statements = descent.md; no gaps.
14. [done] M12b: ST/Descent.lean (546): size, ncMut_descent, ncConnected (std axioms); descent.md had no gap.
15. [done] M13 (coordinator): ST/Main.lean speyerThomas' (statement = former axiom); Axioms/Literature.lean
    imports ST.Main and defines theorem speyerThomas := speyerThomas'. Full lake build OK (8483 jobs).
    #print axioms: speyerThomas, decideSimpleC_iff, decideC_correct, decideMA_iff, decideME_iff,
    decideSimple_iff, theoremA, TF.theoremBp, thmP, B33_mutationAcyclic → [propext, Classical.choice, Quot.sound].
    Remaining axioms (clusterModel_exists, fuKeller_gvec_mutation) only on Theorem B / select / chain.
**PROJECT COMPLETE: Speyer–Thomas Thm 1.4 formalized; decidability axiom-free.**
   Queue: M3, M4, M5, M6, M7 (only-if done), M8, M9, M10, M12a, M12b, M13.
   Queue after: M11 paper spike (decides 15k vs 30k path, blueprint recommends early), then M2...
   Open question for user: split the axiom after M7 (needs edits to existing files).

## Log
- 2026-11-19: directory created; blueprint agent launched.
- 2026-11-19: blueprint done and committed; M1 agent launched.
- 2026-11-19: M1 verified (lake build clean, no sorry, std axioms only, no Literature import) and committed; M11 launched.
- 2026-11-19: M11 finished; files committed unreviewed (usage limit). Review descent.md before relying on it.
- 2026-11-19: descent.md reviewed (Lemma 2 HR+right exactness, Lemma 3 infinite descent, Lemma 4, Lemma 5 class formulas, Lemma 6 matrix induction, J(k) table vs blueprint §2(B)) — correct. Blueprint status note added. M2 launched.
- 2026-11-19: M2 verified (build clean, no sorry, std axioms, imports clean) and committed; M3 launched.
- 2026-11-19: M3 verified (build clean, statements = blueprint, std axioms) and committed; M4 launched.
- 2026-11-20: M4 verified (build clean, spec = blueprint, std axioms) and committed; M5 launched.
- 2026-11-20: M5 verified and committed; M6 launched.
- 2026-11-20: M6 verified and committed; M7 launched.
- 2026-11-20: M7 verified (type equality with axiom's .1 re-checked) and committed; M8 launched. Part I (only if) complete.
- 2026-11-20: M8 build verified and committed (usage limit; axioms per agent report). M9 not yet launched.
- 2026-11-20 (resumed): re-check M8 axioms, launch M9, read Tang 2611.00163 vs our work.
- 2026-11-20: M9 verified and committed; M10 launched.
- 2026-11-20: M10 verified and committed; M12a launched.
- 2026-11-20: M12a verified (build, std axioms, no clashes) and committed; M12b launched.
- 2026-11-20: M12b verified and committed. M13 done by coordinator directly (small).
- 2026-11-20: Literature.lean now imports ST.Main; speyerThomas := speyerThomas'. Full lake build running.
- 2026-11-20: M13 done; README/AXIOMS.md and both writeups updated; committed.
