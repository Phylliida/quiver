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

# MISC2 (continuation, 2026-12-09)

## Goal (MISC2)
1. C-alone dichotomy, unconditional: `IsCMat B₀ C := ∃ ks, (seedOf B₀ ks).C = C`; for skew B₀ with undecidable class:
   r.e. ∧ ¬(decidable ∧ computable bound f(B) on C realizing B); path form with C-matrices only.
   Key library facts: `SignCoh.rootSC_of_isSkew` (SignCoh/Facet.lean), `FK.exchange_eq'` (FK/RootNZ.lean):
   `(seedOf R q).B = Cᵀ * R * C` given IsSkew R, RootSC R. `Tang.primrec_finMatMul` (Tang/IntPrimrec.lean).
2. Assessment only: docs/formalization-survey/misc/CEPFREE-ASSESSMENT.md (NORM-ROUTE-BRIEF + OPEN-PROBLEMS row).

## Plan (MISC2)
- New file CMatDichotomy/COnly.lean: IsCMat, rePred_isCMat, isPrincipalSeed_iff_isCMat (skew), primrec of C ↦ CᵀB₀C,
  computablePred equivalence, cmatC_dichotomy(_re), up-to-relabelling variant, entry bound |B_t| ≤ n²M²K
  (C bounds B), CPathBoundedBy → SeedPathBoundedBy, cmatC_dichotomy_path.
- New file CMatDichotomy/COnlyInstances.lean: klrSource (244), N (64), N3 (62), 38.
- Update CheckAxioms.lean. Then CEPFREE-ASSESSMENT.md.

## Log (MISC2)
- 2026-12-09: read COMMON, HANDOFF, Dichotomy/PathBound/SeedRE/Instances. Plan above. Starting COnly.lean.

# MISC3 (continuation, 2026-12-11)

## Goal (MISC3)
Same as MISC2: (1) C-alone dichotomy, complete; instances 244/64/62/38. (2) CEPFREE-ASSESSMENT.md (+formalize if feasible).

## Log (MISC3)
- 2026-12-11: read COMMON + journal. Step 1: build CheckAxioms + COnly*.lean (WIP from 942aefbd).
- 2026-12-11: BUILD CHECK: CheckAxioms, COnly, COnlyInstances all build (no sorry/axiom/native_decide); all 37
  #print axioms in CheckAxioms = [propext, Classical.choice, Quot.sound]. MISC2's WIP was in fact complete:
  COnly.lean (306 l.): IsCMat, IsCMatUpTo, rePred_isCMat(UpTo), exchange_eq_cmat (B_t = C_tᵀB₀C_t, all skew B₀),
  seedOf_eq_of_C_eq, isPrincipalSeed(UpTo)_iff, computablePred_isCMat(UpTo)_iff, CMatOnlyBoundedBy/UpTo,
  cmatC_dichotomy(_upTo), inBox_exchange_of_inBox_cmat (|b| ≤ n²M²K), CPathBoundedBy, cmatC_dichotomy_path.
  COnlyInstances.lean (72 l.): klrSource (244: labelled+upTo+RE, path), N (64), N3 (62), exists 38 (incl. path).
  Reviewed statements: faithful to goal 1. GOAL 1 DONE. Next: status msg to main, then CEPFREE-ASSESSMENT.md.
- 2026-12-11 GOAL 2 findings: the CEP-free (r+3)-norm theorem is ALREADY PROVED IN LEAN (norm route N2,
  2026-12-01): `NormRoute.normThm` (NormFwd.lean:323) = norm_fwd + norm_rev; CEP replaced by
  `NormRoute.symm_twist_mem_iff` (SymCEP.lean:209, σ-closed window lemma via `SmallCancel.Embed.subst_mem_iff`);
  certificates winHyp_col (k+1=6), winHyp_klrN (4), winHyp_renN (3, Ren/QuiverN.lean); used by
  undecidable_quiverN/N3 → Collatz 56/54, KLR 64/62, Ren 40/38. OPEN-PROBLEMS row 30 + REPORT §3.8 + QUEUE are stale.
  Hypothesis hW (WinHyp) discharged only for k ≤ 5 generators; plan: small file CMatDichotomy/CEPFree.lean with
  WinHyp restriction lemma + unconditional `normThm_le5` (k ≤ 5, any rels). Uniform all-k family: not done.
- IDEA (35-vertex CEP-free, PROVER-PROMPT-CEPFREE-35 (★)): quotient F₀ = ℤ*C₂ by T³: C₃*C₂ = J₀ ⋊ C₃ with
  G_j ↦ s_{j mod 3}; θ acts as σ (swap s1,s2), T as 3-cycle ρ ⇒ S₃ = ⟨ρ,σ⟩ acts on letters. E ↠ (J₀/⟨⟨S₃·ψ(R)⟩⟩) ⋊ ℤ.
  Needs S₃-closed window certificate (6(k+1)=18 words for Ren) + 6-copy version of symm_twist_mem_iff. Checking
  certificate existence numerically (script docs/formalization-survey/misc/scripts/s3_window_search.py).
- 2026-12-11: CMatDichotomy/CEPFree.lean BUILDS (winHyp_comp, hhIdx(_injective), hh_comp_castLE, ξLe,
  winHyp_hh_castLE, TL3 (r+3 norms), nsubJ_TLN_eq, **normThm_le5**: k ≤ 5 unconditional, r+3 norms); added to
  CheckAxioms (std axioms). s3_window_search.py: S₃-closed W=3 certificates exist at n=90/L=14 and 102/16
  (cost 0 in <1.4k SA iters); 78/12 stuck at cost 2. Next: write misc/CEPFREE-ASSESSMENT.md, final report.
- 2026-12-11: wrote docs/formalization-survey/misc/CEPFREE-ASSESSMENT.md. DONE (both goals).

## HANDOFF (MISC3)
- Build: `lake build QuiverMutation.CMatDichotomy.CheckAxioms` (42 #print axioms, all std). Files: COnly.lean (306),
  COnlyInstances.lean (72), CEPFree.lean (105, new), CheckAxioms.lean (+CEPFree lines).
- Goal 1 done (MISC2 code verified). Goal 2: (r+3)-norm thm already CEP-free in Lean (normThm, N2); new normThm_le5.
- Possible next task (needs coordinator OK): CEP-free (★) of PROVER-PROMPT-CEPFREE-35 via T³-quotient + S₃-closed
  certificate (assessment §4: gaps G1–G4).
