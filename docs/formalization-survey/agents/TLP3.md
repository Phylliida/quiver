# TLP3 journal (rank ≤ 4 and two-index words)

## Goal
Formalize, in `lean/QuiverMutation/TLPRank4/` (namespace `QuiverMutation.TLP`), the rank-≤4 recognition of totally
linearly proper (TLP) orders and the two-index-word algorithm. Builds on the committed TLP library in
`lean/QuiverMutation/TLP/` (do not edit it): `Defs` (`LWEquiv`, `PlusAt`, `MinusAt`, `LinProper`, `mutPlus`,
`mutMinus`, `LStep`, `LRun`, `TLP`, `TLPOnline`, `cutDeg`), `Cyclic` (`tlp_cyclic_totallyProper`), `L2`
(`linProper_iff_not_cut_cut`, prescribed windings), `Polytope` (heights `IsHeight`, `Sol`, `run_iff_sol`,
`tlp_iff_sol_height`, `tlp_inf/sup`), `Projection` (forward update, `tlp_iff_no_stall`), `Seed`
(`exists_tlp_of_mutationAcyclic`), `Acyc`, `Star`.

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, sections "Acceleration for words on two indices
in arbitrary rank" (+ "Computing the whole table for the two-index restriction") and "Full recognition on at most
four vertices" ("Intervals from freezing a pair", "Width lemma", "Triangle inequalities and extension across one
mutation"). Status: `P10-RESULTS.md` items 6 and 7 (hand-checked; numerical checks listed there). Reference
implementations: `docs/prover-prompts-2026-12-19/checks/p10_alternating.py` (`all_two_index_words`, `tlp_rank4`).

Milestones (headlines unconditional apart from problem hypotheses: `IsSkew B`, `MutationAcyclic B`, n ≤ 4):
- **M1 two-index words** (`TLPRank4/TwoIndex.lean`): for indices f ≠ s, the restriction of the TLP condition to
  words in {f, s}: the recurrence x_{t+1} = r[x_t]₊ − x_{t−1} along alternating words, the compression of long
  stretches, and a computable decision procedure `twoIndexOK B o f s` with
  `twoIndexOK_iff : twoIndexOK B o f s = true ↔ ∀ w ∈ words on {f, s}, ∃ lift of w from o ending linearly proper`.
- **M2 frozen-pair intervals and width lemma** (`TLPRank4/Width.lean`): the intervals C_ij from freezing a pair,
  the width lemma C_ij + C_ji ≥ 1 (n ≤ 4), covariance.
- **M3 rank ≤ 4 theorem** (`TLPRank4/Main.lean`): `tlp_rank4_iff`: for mutation-acyclic B with n ≤ 4,
  TLP B o ↔ (prescribed windings ∧ every two-index word passes) (equivalently all frozen-pair bounds hold in the
  order's own gauge); hence TLP is decidable for n ≤ 4 (`decidable_tlp_rank4` via a computable test).
  Also `tlpOnline_iff_tlp_rank4` (online = lookahead for n ≤ 4) if the proof gives it.
- **M4 (cost)**: if feasible, a polynomial bound (in bit size) on the two-index procedure in the library's
  `Costed` tick model; otherwise report precisely what is missing.
- `TLPRank4/Index.lean`, `TLPRank4/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLPSURF, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not
  touch the CollatzCycle WIP files or `lean/scratch-*`.
- If a statement is false as written, stop and report with evidence (do not weaken silently).

## Current state
Not started.

## Plan
M1 → M4.

## Log
