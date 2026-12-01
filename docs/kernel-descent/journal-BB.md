# journal-BB: Busy-Beaver corollary (length / weight bounds not computable)
(2026-11-30) Task received. Step 0: read MutEquiv def (ReflClass.lean), REMutEquiv computability patterns.
- plan: wordsUpTo (Nat.rec) + foldl any + primrec_exists_fintype (list induction over univ.toList) ⇒ ComputablePred Within; matSize primrec; shortening by pigeonhole (Fin n→Fin n→Fin(2M+1) codes) ⇒ weight→length.
- writing KDesc/BusyBeaver.lean
- build KDesc/BusyBeaver.lean (try 1)
- BB fix round 1
- KDesc/BusyBeaver.lean BUILDS. Writing KLR/BusyBeaver.lean
- KLR/BusyBeaver.lean BUILDS. Axioms + smoke check scratch-BB/
## BB DONE (2026-11-30): both files build; standard axioms (scratch-BB/AxiomsBB.lean); no sorry/axiom/native_decide.
- KDesc/BusyBeaver.lean: matSize, MutEquivWithin, InBox, MutEquivBounded; primrec_matSize; wordsUpTo (+mem, primrec);
  primrec_exists_fintype; withinTest, withinTest_iff, primrec_withinTest, computablePred_within;
  not_computable_length_bound; boxCode, shorten (pigeonhole loop cut), within_of_bounded ((2M+1)^(n*n));
  not_computable_weight_bound. Docstring: Busy-Beaver analogy + KDesc contrast.
- KLR/BusyBeaver.lean: klr_mutation_distance_not_computably_bounded, klr_mutation_weight_not_computably_bounded
  (klrSource, 244), klr_strictPos_{distance,weight}_not_computably_bounded (srcQSPtwo klrRels),
  strictSource_264_not_computably_bounded (∃ B₀ : Mat 264, v, IsStrictSource ∧ ¬length ∧ ¬weight).
- Smoke: withinTest on A2 returns expected values. Nothing committed.
