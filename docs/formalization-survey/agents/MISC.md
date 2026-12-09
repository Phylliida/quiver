# MISC agent journal

## Goal
C-matrix dichotomy (DECIDABILITY.md, "queued for Lean"; source FLAT-DECIDABILITY.md §Queue item 1:
"For klrSource: ¬(seed membership decidable ∧ C-matrices computably bounded)"). Prove in Lean, unconditional.
Lean dir: lean/QuiverMutation/CMatDichotomy/. Docs: docs/formalization-survey/misc/.

## Current state
- 2026-12-08: **C-matrix dichotomy DONE** (all of CMatDichotomy/ builds; 17 headline thms std axioms only).
  Stopped at coordinator's request (agent-count limit). CEP-free (r+3)-norm assessment NOT started.

## Plan
1. Explore library: Basic (mutate, mutateSeq, relabel), ReflClass MutEquiv, Tang mutEquiv_undecidable (Primcodable Mat?),
   KLR klrSource_undecidable, KDesc/BusyBeaver computablePred_within, principal-coefficient seeds (seedOf, FK, ClusterAlg).
2. Write misc/PLAN.md, message main.
3. Formalize.

## HANDOFF
Done (build: `lake build QuiverMutation.CMatDichotomy.CheckAxioms`, 770 lines, no sorry/axiom/native_decide):
- Search.lean: boxList (primrec, mem_boxList), computable_any, computablePred_exists_mem, computablePred_exists_fintype,
  primrec_relabel, relabelCols.
- SeedRE.lean: IsPrincipalSeed B₀ B C := ∃ ks, seedOf B₀ ks = ⟨B,C⟩; IsPrincipalSeedUpTo (∃ ks π, seedOf B₀ ks =
  ⟨relabel π B, relabelCols π C⟩); seedPair primrec; rePred_isPrincipalSeed, rePred_isPrincipalSeedUpTo.
- Dichotomy.lean: CMatBoundedBy B₀ f := ∀ ks, ∃ C, InBox (f (mutateSeq ks B₀)) C ∧ IsPrincipalSeed B₀ (mutateSeq ks B₀) C;
  CMatBoundedUpTo; cmat_dichotomy (hund : ¬ComputablePred (MutEquiv B₀ ·)) : ¬(ComputablePred seedMem ∧ ∃ f, Computable f
  ∧ CMatBoundedBy B₀ f); _upTo, _re, _upTo_re, not_computable_cmat_bound(_upTo).
- PathBound.lean: shorten_gen (pigeonhole), seed_shorten, computablePred_seedWithin,
  computablePred_isPrincipalSeed_of_pathBounded, cmat_dichotomy_path.
- Instances.lean: klrSource_cmat_dichotomy (244; RE ∧ ¬(dec ∧ bound), labelled and up-to), klrSource_no_computable_cmat_bound(_upTo),
  klrSource_cmat_dichotomy_path, klrSourceN_cmat_dichotomy (64), klrSourceN3_cmat_dichotomy (62), exists_cmat_dichotomy_38.
Next (if resumed): second MISC item = short assessment of the CEP-free (r+3)-norm theorem
(docs/size-reduction/NORM-ROUTE-BRIEF.md + OPEN-PROBLEMS row); write assessment first, report if research-level.

## Log
- 2026-12-08: coordinator approved plan. Requests: (1) seed membership r.e. (REPred), (2) corollary for klrSource:
  decidable membership ⇒ no computable C-bound in terms of B. After CMatDichotomy: assess CEP-free (r+3)-norm theorem
  (docs/size-reduction/NORM-ROUTE-BRIEF.md, OPEN-PROBLEMS row); short assessment first; if research-level, report only.
- 2026-12-08: Search.lean (boxList, computable_any, computablePred_exists_mem/fintype, primrec_relabel(Cols)) BUILDS.
  SeedRE.lean (IsPrincipalSeed, IsPrincipalSeedUpTo, seedPair primrec, rePred_isPrincipalSeed(UpTo)) BUILDS.
  Next: Dichotomy.lean (generic thms), Instances.lean (244/64/62/38), CheckAxioms.lean.
- 2026-12-08: Dichotomy.lean + Instances.lean + CheckAxioms.lean BUILD; all 14 headline thms std axioms only.
  Doing optional extra: PathBound.lean (generic pigeonhole shortening for seeds; path-bounded ⇒ seed membership
  decidable; cmat_dichotomy_path). Then docs/formalization-survey/misc/RESULT note + CEP-free assessment.
- 2026-12-08: PathBound.lean + klrSource path instance BUILD, axioms std. Coordinator asked to stop (agent limit). HANDOFF written.
