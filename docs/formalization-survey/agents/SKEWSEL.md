# SKEWSEL journal (M2 certificates + M3 rest: SELECT, chambers, caps; skew-symmetrizable decider)

## Goal
(M2) `CertificateS.Valid.mutationAcyclic` (species Theorem A, certificate soundness).
(M3 rest) `select_stageS` with chamber/caps layer, suffix S, in `lean/QuiverMutation/SkewSel/`.
Docs are in `docs/formalization-survey/skew-sel/`. M2 uses the full `Skew.speyerThomasS` from
`QuiverMutation.Skew.ST.MainS`. Report M2 to the coordinator before starting SELECT.
Rules: COMMON.md (no subagents, no git writes, zero axioms, no hypotheses, no transcripts, context economy).

## HANDOFF
- M2 builds with `lake build QuiverMutation.SkewSel.CheckAxioms` under Lean 4.30.0-rc2. All twelve
  checks report `[propext, Classical.choice, Quot.sound]`.
- Import `QuiverMutation.SkewSel.CertificateS` for `CertificateS.Valid.mutationAcyclic` and the
  stronger `CertificateS.Valid.exists_seed_C`. `c.Valid d0 d B` takes the source symmetrizer `d0`
  in `c.B0` coordinates and the input symmetrizer `d` in `B` coordinates. The Gram diagonal
  is `d ∘ c.σ`. The common-symmetrizer specialization uses `c.Valid d d B`.
- `TheoremAS.lean` constructs `B0` from the weighted Gram matrix via `quiverOfGramS` and obtains
  a certificate from checked roots using `theoremA_coreS` or `theoremA_from_coordinatesS`.
  The latter accepts a matrix `M` preserving the Euler companion, as required for Coxeter powers.
- `CheckerS.lean` and `CheckRootS.lean` prove soundness and completeness for the Boolean and
  costed checks. The default costed checker uses height-bounded descent. The faster root test
  can use `checkWithRootsCS` once its correctness and bit-cost proofs are available from M4.
  The later certificate stage can supply real-root proofs using `isRealRootB_iffS` or the
  reflection-transport argument for its constructed basis.

## Current state
M2 certificate soundness, Gram construction with checked roots, and the two checker correctness
proofs are complete. SELECT and chamber work is the next separately queued milestone.

## Plan
1. Define `CertificateS (n)` as `(B0, r, σ)` with external source and input weights `d0`, `d`.
   `Valid` checks the triangular Euler Gram matrix with diagonal `d (σ a)`, the root and sign
   conditions, and the weighted exchange equality. Deduce the Coxeter product from the Gram lemma.
2. Use Speyer–Thomas to produce a seed. `rootLen_cvec` and the diagonal condition identify
   `d0 (ℓ a)` with `d (σ a)` for the seed's column permutation `ℓ`. Cancel the positive weights
   in the exchange equality and recover the mutation and relabelling witness.
3. Port the Boolean checker using simple-reflection descent. Reuse the positivity and height
   lemmas from `Skew/ST/{ReflS,ChainS}`. Check the Gram-based construction and the costed checker interface.

## Log
- 2026-12-09: read COMMON.md, BLUEPRINT.md, SKEWP.md. Created dirs.
- Continuation read the M2 audit and source templates. The direct exchange proof needs diagonal
  matching to cancel the two weights. Keep `d0` in the upper-labelled seed coordinates and `d`
  in the input coordinates so relabelling across different root lengths is supported. The blueprint's
  common-symmetrizer equations specialize to `d0 = d`. Next build `CertificateS.lean`.
- `CertificateS.lean` builds. `Valid.coxeter` derives the ST reflection product from the checked Gram
  and root conditions. `Valid.exists_seed_C` retains the precise seed permutation, and
  `Valid.mutationAcyclic` has only the validity premise.
- The existing `rootDescent` and `isRealRootB` compute simple reflections on any Cartan matrix.
  Reuse them in `CheckerS.lean` with the species positivity and primitivity proofs from M1. Keep
  the finite algebraic checks together so `CheckRootS` can reuse them with a costed root test.
- The Boolean checker reuses `Checker.rootDescent` through the existing namespace, so its costed
  implementation can reuse `isRealRootC` and its step bound. Add `CheckRootS.lean` with the exact
  backend and a parameter for a certified replacement root test. The root cost in the default
  bound depends on the height of the candidate vectors.
- `CheckerS.lean` and `CheckRootS.lean` build. The Boolean and default costed checkers decide validity.
  `val_checkWithRootsCS` and `cost_checkWithRootsCS_le` expose the interface for a faster exact root test.
- For `TheoremAS.lean`, reconstruct `B0` from a triangular `G` using the divisible rows of `Gᵀ - G`.
  An Euler Gram equality with `companionAtS d B σ`, real roots, and `StOk` give the certificate.
  Sorting by the key `i` for a positive root and `n+i` for a negative root inverts only pairs that
  `StOk` makes orthogonal. This preserves triangularity and gives the required sign order.
  Coordinates of the form `P*r_a = g • M e_a` with `Mᵀ U M = U` imply the Euler Gram equality.
- `TheoremAS.lean` implements the Gram-to-certificate construction and its coordinate form. Add the
  axiom checks for the direct witness, the constructor, and the checker, then verify the final build.
- Final build verified. Five new Lean files total 475 lines, including the axiom check.
  The theorem with the seed witness keeps the certified `c`-vector order and recovers `B` by
  `ℓ.symm.trans c.σ`. The certificate checks use the triangular Gram condition in place of a
  separate computation of the reflection product, which `Valid.coxeter` proves.
