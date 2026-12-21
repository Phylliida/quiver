# TLPSURF4 journal (affine type A)

## Goal
Formalize the TLP criterion for affine type A (annuli) in `lean/QuiverMutation/TLPSurf/` (new files `Ann*.lean`,
`AffineA.lean`; namespace `QuiverMutation.TLP.Annulus`): milestone M3 of `docs/formalization-survey/agents/TLPSURF.md`.
Types A and D are done and committed (`TypeA.lean` `tlp_typeA_iff`; `TypeD.lean` `tlp_typeD_iff`). Read the M3 design in
`TLPSURF.md` ("M2/M3 design and handoff") and the reusable pieces listed at the end of `TLPSURF2.md` ("TLPSURF3
session"): the family lemmas in `Deg.lean` (one-step degree tracking, family ⇒ `TLPOnline`), gauge certificates in
`DGauge.lean` (`GCert`), and the words-avoiding-two-labels technique (`test_by_word`, `test_by_word2`).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of affine type A" (the cyclic list, the
test, changes of the list, preparing comparisons, necessary bounds between families, sufficiency); status
`P10-RESULTS.md` item 15 (hand-checked; numerical 1,136/1,136, lookahead reruns identical). Reference implementation:
`docs/prover-prompts-2026-12-19/checks/p10_affine_a.py`.

Headline: `tlp_affineA_iff`: for a triangulation of the annulus (choose the model: bridges and the two boundary
families, sectors with bases), TLP ⇔ ∃ heights p with the reference-degree relation on arrows and (1) spread ≤ 1,
(2) every peripheral height ≤ every bridge height, (3) on each boundary with ≥ 4 marked points all peripheral heights
equal. Also `tlpOnline_affineA` and `tlp_iff_tlpOnline_affineA` if the proof gives them. Add to `TLPSurf/Index.lean` and
`TLPSurf/CheckAxioms.lean` (back up the old versions to `lean/old/TLPSurf/` before editing).

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLP4, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- Do not change committed headline statements in `TLPSurf/` (type A, type D). Never edit `lean/QuiverMutation/Spec/`,
  `lean/QuiverMutation/TLP/`, `lean/QuiverMutation/Surfaces/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report; the coordinator launches a successor from this journal.
- If a statement is false as written, stop and report with evidence.

## Current state
Not started (2026-12-20).

## Plan
Model (annulus triangulations, flips, flip = mutation) → gauges → sufficiency → reference order → necessity →
`tlp_affineA_iff`.

## Log
