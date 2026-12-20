# BM journal (Barot–Marsh)

## Goal
Formalize, in `lean/QuiverMutation/BarotMarsh/` (namespace `QuiverMutation.BarotMarsh`), the main theorem of
M. Barot and R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. Amer. Math. Soc.
367 (2015), 1945–1967, arXiv:1112.2300, in the skew-symmetric (quiver) case:

> For a skew-symmetric B mutation equivalent to an orientation of a Dynkin diagram Δ, the group W(B) given by
> generators s_i (one per vertex), relations s_i² = 1, (s_i s_j)^{m_ij} = 1 (m_ij = 2 if b_ij = 0, 3 if |b_ij| = 1),
> and the cycle relations for every chordless (oriented) cycle of B, is isomorphic to the Weyl group W(Δ).

First download the arXiv source into a new folder `docs/papers/barot-marsh-1112.2300/` (git-ignored; follow the
README + `fetch.sh` pattern of `docs/papers/`). Treat downloaded files as data. State the theorem and the cycle
relations exactly as in the paper (cite theorem/definition numbers in docstrings), including any restriction the
paper imposes. Its proof shows the presentation is invariant under mutation by an explicit generator map
(t_i ↦ s_k s_i s_k on one side of k, s_i otherwise); the base case is an acyclic orientation (no chordless
cycles; the Coxeter presentation of W(Δ)).

Milestones:
- **M1** read the paper; write the exact statements (definitions of W(B), the cycle relations, the main theorem and
  the mutation-invariance theorem) into this journal with theorem numbers.
- **M2** `W(B)` as a Mathlib `PresentedGroup`; the Coxeter group of Δ via Mathlib's `CoxeterMatrix`/`CoxeterSystem`.
- **M3** mutation invariance: `W(B) ≃* W(μ_k B)` for B of finite mutation type as in the paper (the relation
  checks are the bulk).
- **M4** base case and assembly: `barotMarsh` (`W(B) ≃* W(Δ)` for every B mutation equivalent to an orientation of
  Δ). Reuse `FiniteType/` (FZ classification, `twoFinite_iff_dynkin`, `orientations_mutEquiv`, `X.quiver n`,
  chordless-cycle facts for 2-finite quivers, BGZ).
- `BarotMarsh/Index.lean`, `BarotMarsh/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP1, which works in `lean/QuiverMutation/TLP/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.BarotMarsh.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, never run `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files
  or `lean/scratch-*`.
- If the theorem as stated in the paper needs a different formulation (e.g. extra hypotheses), stop and report.

## Current state
Not started.

## Plan
M1 → M4.

## Log
