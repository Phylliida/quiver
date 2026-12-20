# TLPSURF2 journal (successor of TLPSURF: type D, then affine A)

## Goal
Continue the formalization in `lean/QuiverMutation/TLPSurf/` started by TLPSURF. Type A (M1) is done and committed
(`TLPSurf/TypeA.lean`, `tlp_typeA_iff`). Your milestones are TLPSURF's **M2 (type D)** and, if it fits, **M3
(affine A)**, exactly as specified in `docs/formalization-survey/agents/TLPSURF.md`. That journal has the M2/M3
design, the handoff and the exact next step (a new `DFace.lean` with apexes and sectors for `IsDTri`); read it fully
first. Built and committed already: `Deg.lean` (model-independent degree tracking, family ⇒ `TLPOnline`),
`DModel.lean` (tagged arcs, compatibility, `IsDTri`, radius existence, spoke form vs folded), `DMat.lean` (`polyD`,
skewness).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D" and "All ranks of affine
type A"; status `P10-RESULTS.md` items 14–15.

Headlines: `tlp_typeD_iff` (and `tlpOnline_typeD`), then `tlp_affineA_iff`; add them to `TLPSurf/Index.lean` and
`TLPSurf/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP3, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- You may edit files in `lean/QuiverMutation/TLPSurf/` (including TLPSURF's M2 files and Index/CheckAxioms) but do
  not change the statements of committed type A headlines. Never edit `lean/QuiverMutation/Spec/`,
  `lean/QuiverMutation/TLP/`, `lean/QuiverMutation/Surfaces/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, update Current state with the exact next step,
  and send the final report; the coordinator will launch a successor from this journal.
- If a statement is false as written, stop and report with evidence.

## Current state
Not started (2026-12-20). Resume from TLPSURF.md's handoff.

## Plan
M2: DFace → flips (three types) with flip = mutation → gauges → sufficiency → necessity → `tlp_typeD_iff`. Then M3.

## Log
