# TLP2 journal

## Goal
Second part of the TLP formalization, in `lean/QuiverMutation/TLP/` (namespace `QuiverMutation.TLP`), building on
TLP1's committed files `TLP/Defs.lean` (definitions: `LWEquiv`, `PlusAt`, `MinusAt`, `LinProper`, `mutPlus`,
`mutMinus`, `LStep`, `LRun`, `TLP`, `TLPOnline`, `cutDeg`), `TLP/Cyclic.lean`, `TLP/L2.lean`, `TLP/Polytope.lean`.
TLP1 is still working in `TLP/` on `TLP/Projection.lean`: **do not edit any existing TLP file**; create only new
files named `TLP/Seed*.lean`, `TLP/Acyc*.lean`, `TLP/Star*.lean`, and your own `TLP/CheckAxiomsSeed.lean`.

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, section "Acyclic quivers, stars and the count
(L1)" (Proposition, Necessity, Sufficiency, stars); status in `P10-RESULTS.md` items 1, 2, 4. Neville–Thomas
definitions/theorems: repo root `spth.tex` (Thm 5.1, Thm 5.2).

Milestones (each headline unconditional apart from problem hypotheses such as `IsSkew`, `UpperLabelled`):
- **M1 seed orders are linearly proper and propagate (NT Thm 5.2)** (`TLP/Seed.lean`): for an acyclic initial
  B⁰ (upper labelled) and any mutation word, the noncrossing order of the c-vectors of the seed (positive columns
  first, Gram matrix CᵀEC upper unitriangular) is linearly proper for the seed's exchange matrix, and a proper
  mutation with the sign of c_k carries it to the seed order of the next seed. Reuse `SeedOrder.lean`
  (`seedGram`, `seedOrder`, `cvec_generate`), `ProperOrders.lean` (`thmP`), `Paper/Order/Compatible.lean`
  (`IsSeedOrder`), `Swap.lean` (`SeedOrderProps`), NZ/ST sign-coherence. Consequences: **seed orders are TLP**
  (`seedOrder_tlp`, even `TLPOnline`), and **NT Thm 5.1**: every mutation-acyclic B has a TLP order
  (`exists_tlp_of_mutationAcyclic`).
- **M2 acyclic characterization** (`TLP/Acyc.lean`): for acyclic B, an order is TLP iff on each connected component
  the cut degrees are d(i → j) = h_j − h_i with h ∈ {0,1}, i.e. iff it is (up to linear wiggles) a tearing of a
  topological order (`tlp_acyclic_iff`). Sufficiency: tearings are seed orders (P10-PROOF, reverse arrows between
  prefix and suffix, mutate the prefix as sinks). Necessity: induced-path obstruction, TLP restricts to induced
  subquivers.
- **M3 stars and NT Cor 1.31** (`TLP/Star.lean`): for the star with k incoming leaves and one outgoing leaf (any
  positive weights), the TLP wiggle classes are exactly 2^k + 1 (`star_tlp_card`); for k = 2 (weights 2) no cyclic
  ordering has all five TLP classes among its tearings (`nt_cor_1_31_false`).
- `TLP/CheckAxiomsSeed.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP1). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLP.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, never run `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files
  or `lean/scratch-*`.
- If a statement is false as written, stop and report with evidence (do not weaken silently).

## Current state
Not started.

## Plan
M1 → M3.

## Log
