# TLP5 journal (two-index words in arbitrary rank)

## Goal
Milestone M1 of `docs/formalization-survey/agents/TLP3.md` / `TLP4.md`, in `lean/QuiverMutation/TLPRank4/` (new files
`TwoIndex*.lean`): a computable `twoIndexOK B o f s : Bool` with `twoIndexOK_iff`: for skew-symmetric mutation-acyclic
B of any size, o in the totally proper class (InLambda / TotallyProper) and indices f ≠ s, `twoIndexOK B o f s = true ↔`
every word on the letters {f, s} has a run from o ending linearly proper (`LRun`, `LinProper` from `TLP/Defs.lean`).
Follow the step-by-step plan in `TLP4.md`, section "M1 plan" (TLP4 wrote it after finishing M4). Reuse `Jump.lean`,
`Walk.lean` (affine jumps, walks) and TLP3's `sol_iff_satAll` / `solCons` and line lemmas (`Line`, `Seq`, `ZLine`).
Source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Acceleration for words on two indices in arbitrary rank" and
"Computing the whole table for the two-index restriction"; reference code `checks/p10_alternating.py`
(`all_two_index_words`; agreed 204/204 with brute force). If the cost is reachable, add a step bound in the `Costed`
style of `DecideFastCost.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLPSURF4, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- New files only in `TLPRank4/`; `Index.lean`/`CheckAxioms.lean`: add one import line plus appended lines (back up
  first to `lean/old/TLPRank4/tlp5-backup/`). Do not change committed headline statements. Never edit
  `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report.
- If a statement is false as written, stop and report with evidence.

## Current state
Not started (2026-12-20).

## Log
