# M1 journal (Phase I: roots, hypotheses, NZ basics at any root)

## 2026-11-20 — start
- Read BLUEPRINT.md in full; read Basic, Seeds, NZ, GMat, LeftEnd, NegPattern, ClusterDegree
  (CoherentPath), Axioms/FuKeller.lean (gMut), FKChain.lean (backFrom) as text only.
- Plan:
  - `FK/Defs.lean`: imports only `QuiverMutation.Seeds` (all defs need just seedOf/mutate/pos/
    IsSkew/IsAcyclic). Defs: RootSC, SCBoth, SCMutAcyclic, gMut (verbatim), backFrom (verbatim), oppC.
  - `FK/RootNZ.lean`: imports Defs, NegPattern (→ ClusterDegree → ClusterAlg → GMat → NZ),
    LeftEnd. Theorems as listed in the blueprint, proofs copied from GMat/NZ/NegPattern with
    `cvec_signCoherent` replaced by `hsc`.
- Name-resolution caution: inside `theorem SCBoth.mutate`, unqualified `mutate` may resolve to the
  theorem itself; write `QuiverMutation.mutate` there.
- `isSkew_neg` lives in FKChain (forbidden); define a local copy in FK.
- 10:15 wrote Defs.lean + RootNZ.lean drafts; first build
- build OK, no FK warnings (renamed unused hR → _hR in gmat_transpose_mul_cmat', push_neg → push Not); axioms standard; closure OK. FK.backFrom = backFrom is NOT elaborator-rfl (structural recursion); delta+rfl or funext+induction works (scratch M1Rfl2.lean). Next: #eval numerical check of oppC orientation, (1.12), (1.16), gvec_transition, (♠) with the Lean defs.

## 2026-11-20 — continuation (second M1 agent; previous agent stopped by accident)
- Re-read BLUEPRINT §0, §2–§4 (M1), journals, drafts, Axioms/FuKeller.lean and FKChain.lean (text).
- Draft vs M1 list: all 17 items present (plus helpers SCBoth.mutSeq, SCBoth.oppC_signCoherent,
  isSkew_neg, isAcyclic_neg_of_isAcyclic, seedOf_oppC_B, cmat_append_singleton', cmat_col_ne_zero',
  oppC_nil, backFrom_nil, backFrom_cons). gMut/backFrom bodies are character-identical to the originals.
- Plan: rebuild; run M1Check.lean (axioms + closure); run M1Num.lean (numerics, not yet run);
  re-check M1Rfl2.lean (backFrom bridge) and add gMut rfl; write PROGRESS.md.
- Rebuild OK; fresh `lake env lean` on both FK files: zero messages. M1Check: 4 forbidden modules absent,
  all 25 decls standard axioms (gMut/backFrom none).
- PITFALL (important for M7): a bridge lemma declared as `theorem FK.foo` inside
  `namespace QuiverMutation` elaborates with `QuiverMutation.FK` open, so bare `backFrom`/`gMut`
  resolve to the FK copies and the "bridge" is trivially `FK.backFrom = FK.backFrom`. Use fully
  qualified names (scratch M1Bridge.lean: `gMut_bridge` by `rfl`, no axioms; `backFrom_bridge`
  pointwise by induction + `FK.backFrom_cons`, no axioms; funext version uses Quot.sound).
  Plain `rfl` fails for backFrom (and per `cons` case too); `delta FK.backFrom backFrom; rfl` works.
- Next: run M1Num.lean (numerics with the Lean defs).
- Numerics with the Lean defs (M1Num_t.lean template, QD/KD = max |q|, |ks|): |q|≤1 (16 cases),
  |q|≤2,|ks|≤1 (208), |q|≤3,|ks|≤2 (2080 cases, 100 s): zero failures of SC-at-root, (1.12),
  (1.16), gvec_transition, (♠). |q|≤4,|ks|≤2 (original M1Num.lean) timed out at 500 s: function
  matrices make #eval exponential in path depth.
- Nothing missing from the M1 list; no Lean edits needed. Next: write PROGRESS.md.
- Wrote docs/fk-formalization/PROGRESS.md (M1 section: files, actual statements, deviations,
  acceptance, numerics, M7 bridge + namespace pitfall, notes for M2). M1 DONE; nothing committed.
