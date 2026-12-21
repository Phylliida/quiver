# TLP4 journal (two-index words in all ranks; polynomial rank-≤4 test)

## Goal
Finish milestones M1 and M4 of `docs/formalization-survey/agents/TLP3.md`, in `lean/QuiverMutation/TLPRank4/` (new
files only; do not change committed headline statements). TLP3's final state and the list of what is missing are in
`TLP3.md` (end) and `docs/formalization-survey/QUEUE.md` (row TLP3).

- **M1 two-index words in arbitrary rank** (`TLPRank4/TwoIndex*.lean`): for indices f ≠ s, a computable
  `twoIndexOK B o f s : Bool` with `twoIndexOK_iff`: `= true ↔` every word on the letters {f, s} has a run from o
  ending linearly proper (`LRun`, `LinProper` from `TLP/Defs.lean`), for mutation-acyclic skew-symmetric B of any size
  and o in the totally proper class. Source: P10-PROOF "Acceleration for words on two indices in arbitrary rank" and
  "Computing the whole table for the two-index restriction"; reference code `checks/p10_alternating.py`
  (`all_two_index_words`). Missing pieces per TLP3: exact update of the reachable cut-set families along the line
  (≤ 4 states per position), exactness of compressing stable stretches (R^j = R² for r ≥ 2), periodicity for r ≤ 1,
  final graph search. Existing tools: `sol_iff_satAll`/`solCons` (exact test for a fixed word), the rank-4 line
  lemmas in `Line/Seq/ZLine`.
- **M4 polynomial rank-≤4 test** (`TLPRank4/DecideFast.lean`): a computable test equivalent to `tlpRank4Test` whose
  number of positions scanned is polynomial in the bit size (the affine skip for weight r = 2 from the source), with
  `tlpRank4Fast_iff` and an explicit bound on the number of positions (state it as a theorem about a step counter,
  as the library does elsewhere, e.g. the `Costed`/tick pattern in `DecideCost.lean`).

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLPSURF4, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not touch
  the CollatzCycle WIP files or `lean/scratch-*`. Update `TLPRank4/Index.lean`/`CheckAxioms.lean` only by appending
  (back up first to `lean/old/TLPRank4/`).
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report.
- If a statement is false as written, stop and report with evidence.

## Current state
Not started (2026-12-20).

## Plan
M4 first if it is the smaller step, else M1; report after each.

## Log
