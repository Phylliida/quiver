# SPEC agent journal

## Goal
Reviewer-facing specification: `lean/QuiverMutation/Spec/Spec.lean` (imports only Mathlib; readable definitions +
`def specX : Prop` headlines + sanity examples), `Spec/Check.lean` (proves `checkX : Spec.specX` via bridges,
`#print axioms`), `scripts/spec_gate.sh` (build, axioms, SHA-256 pin in `Spec/SPEC_DIGEST`, forbidden-token scan),
`docs/SPEC.md` (reviewer guide + table).

## Current state
- 2026-12-11 DONE: Spec.lean (617+ lines, Mathlib only, 20 headlines, 10 sanity examples), Check.lean (20 checkX, all
  [propext, Classical.choice, Quot.sound]), scripts/spec_gate.sh PASS, SPEC_DIGEST pinned 81260d55..., docs/SPEC.md.
- Not done: ComputablePred companions for MA / decideME (no Primrec proof of any decider, no computable length bound);
  Kac (c); explicit 54-vertex Collatz pair; least_cert_exp; braid orbit, Speyer-Thomas, FPST, restoring groups, PA-indep.
- After ANY edit of Spec.lean: review, then `scripts/spec_gate.sh --pin`.

## Plan
1. Read SURVEY-2026-12, INDEX-EARLIER, RESULTS, QUEUE; pick ~15-25 headlines.
2. For each headline: locate library theorem + its definitions (selective grep).
3. Draft Spec.lean; build; status message to main.
4. Check.lean with bridges, build, axioms; status message.
5. gate script, SPEC.md, final report.

## Log
- Read survey docs. Library facts: Basic.lean defs readable (Mat=Matrix (Fin n)(Fin n) ℤ, mutate in pos-form,
  mutateSeq foldl, relabel=submatrix σ σ, IsAcyclic via UpperLabelled relabel, MutEquiv ∃ ks π, mutateSeq ks B = relabel π B').
- **Cost model issue**: library `Costed` (DecideCost.lean) is a tick/time-credit writer (val, cost), costs placed by hand
  (giToMeqC's cost is even a closed formula `cLow p`). An existential "∃ decider with cost ≤ poly" over such a model is
  VACUOUS (cost 0 + classical decide). Decision: complexity specs are PREDICATES ON THE ALGORITHM
  (`specX (D : ...) : Prop`), Check instantiates with the library algorithm (decidePolyN6, tangReduceC, meqViaGI, giToMeqC).
  SPEC.md must say: reviewer additionally audits tick placement of those named algorithms + they are compiled defs.
- Undecidability: library Primcodable (Mat N) := Primcodable.finArrow (Tang/REMutEquiv.lean) -> spec same instance.
- Collatz quiverN3: target depends on collatzWord n (group-word construction): existential form vacuous, explicit form too
  big for spec -> SKIP (document). CollatzCycle is user WIP -> skip. least_cert_exp: technical lemma, many hyps -> skip.
- Statement shapes collected: buanMarshReiten, finiteType_classification (Dynkin), fest_main_theorem (Gluing/Bmat),
  kac_theorem (PhiN, IsKMPosRoot gcm), rho_ge_lehmer (+ lehmer_unique, lehmerPoly), esc_counterexample, congruence_not_complete
  (companion), bbh_mutationCyclic_iff (markovC), positivity_principal/initial, laurent_phenomenon_sum, RootSC (FK/Defs, Seeds).
- Phases: (1) cheap bridges: CK,BMR,BBH,Tang,62,FN,McMullen,SC,MA-in-P,NP,GI; (2) Laurent/positivity; (3) FinType,Kac,FeST,ESC.
- Writing Spec.lean draft (phase 1+2 + FinType). Spec mutate in sgn-form (FZ), bridge lemma sgn x*max(xy,0) = pos-form.
  Cluster algebra in spec: same carrier as library (FractionRing (AddMonoidAlgebra ℚ (ℤⁿ×ℤⁿ))), seeds = (ExtMat (Fin n ⊕ Fin n) × Fin n, x).
- Spec.lean builds (lake build QuiverMutation.Spec.Spec). Status message sent to main. Starting Check.lean.
- Coordinator (msg): approved algorithm-predicate specs; asked (1) ComputablePred companions for MA/decideME -> replied NOT cheap
  (no Primrec proof of any decider, no computable length bound); (2) SPEC.md "how to read the cost model" paragraph (TODO);
  (3) Collatz computable target -> use NormRoute.collatz_quiver38 (Ren/Collatz38.lean) + Ren.ren_undecidable_quiver38 (Ren/QuiverN.lean).
- Check.lean builds: 20 checkX, all [propext, Classical.choice, Quot.sound]. Gotcha: inside `namespace Spec.Check` with
  `open QuiverMutation`, bare `MutEquiv` resolves to Spec.MutEquiv -> always qualify library names.
- spec_gate.sh written + PASS (18 specs; I mis-said 20 to main). SPEC_DIGEST pinned 4fe80d13... Token scan: 0 hits after
  stripping comments/strings; raw grep 4 hits, all in docstrings/comments (Tang/MainS:155, Ren/...Code:396 'admit',
  Ren/.../Reflections:81 'admit', COQ2/FourVertex:15).
- Kac: library Rep (ST/) is a bundled type-valued structure; bridging = heavy -> deprioritized. Next: docs/SPEC.md, then FeST if budget.
- docs/SPEC.md written. FeST added (spec: Surface.Gluing mirror of FST Rem 2.8 + Bmat, 11 exceptional as ofArrows lists,
  MutationFinite); checkFeST builds, std axioms (bridge: gluingOfLib/ToLib, exceptional_eq := rfl). 19 headlines now.
  TODO: re-pin digest, update SPEC.md (FeST row; remove from 'not in spec'), then Kac if budget.
- Gate re-pinned (19 specs, PASS, digest 61ea744e...). Now adding Kac: spec Rep mirrors ST.Rep (V : Fin n → Type + instances,
  arr), Iso, sum, IsZero (Subsingleton), Indecomposable, dim, HasIndecomposables N (pairwise non-iso); roots via spec
  simpleReflection (IsRealRoot inductive, fundamental set, W-orbit). Bridges: repToLib/repOfLib (rfl), RepCl.mk/out, mk_eq_iff.
- Kac added + checkKac builds, std axioms (20 headlines). Next: re-pin, gate, SPEC.md rows for FeST/Kac.
- Renumbered Spec sections (6 Kac, 7 FeST, 8 ESC, 9 undecidability, 10 complexity, 11 sanity); fixed uncertain citations
  (FN/Tang titles removed, McMullen Thm 1.1 with 1.5 as in library). Gate PASS with 20 specs. Final report sent.
