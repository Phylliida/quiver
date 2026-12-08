# MIRA2S journal (Stair26 growth source)

## Goal
`GrowthSource` instance `stairSource` from Stair26 (Mira-Cult/math, after Kapila's 51-state beeper):
(1) transcribe the 26-state table in the library TM format + `decide` check against the table string;
(2) prove Stair26 beeps forever from blank tape (own proof, following their skeleton);
(3) beep times eventually dominate every F_α (α<ε₀) in `GrowthSource` form;
(4) `stair_independence`, `stair_family_mutEquiv` by instantiating `PAIndep/Family.lean`.
Lean dir `lean/QuiverMutation/PAIndepStair/`; blueprint `docs/formalization-survey/mira2/STAIR-BLUEPRINT.md`.

GrowthSource fields (PAIndep/Family.lean:35): `stage : ℕ → ℕ → Bool`, `computable : Computable₂ stage`,
`total : ∀ n, ∃ t, stage n t = true`, `dominates : ∀ α K, ∃ n, K ≤ n ∧ ∀ t ≤ E0.F α n, stage n t = false`.

## Current state
2026-12-08: blueprint written (mira2/STAIR-BLUEPRINT.md) and sent to coordinator. Starting Table + Word.
Validation scripts (not part of proofs): /tmp/mira2s-scripts/{sim.py,sigma.py,norm.py}.

## Plan (see blueprint §4 for files)
1. Table.lean (transcription + own parser + decide). 2. Word.lean (cost, smooth, clip, cutW, stair, nextW).
3. Sigma.lean, Greedy.lean (ordinal half). 4. Plays.lean, Battle.lean (Kapila 6.17-6.19, markers, growth).
5. Tape/Phases/CutLaw (machine half). 6. Source.lean, Main.lean, CheckAxioms.lean.

## Log
- 2026-12-08 Read M26/PROOF.md (their written proof), their Lean skeleton (decl names/docstrings only).
  Key: machine = glyph tape (T,V pairs; X=10 U=11 O=01 G=00), settled tape encodes chronological word W;
  cut law C_{z+1}(Y) on W = Y0^z (no marks), all-zero 0^ζ -> staircase of size ζ+2 with 2 marks;
  blank -> (0) at t=40 with marks at 11,15. Growth via Kapila Thm 6.19 (plays: descents with norm <= t+i,
  length >= H_α(t/(8N(α)))) + limit markers ω²α+ω·r + exact greedy optimum (Prop 6.12 analogue for SF).
  Downloaded Kapila PDF to docs/papers/kapila-2611.00281/kapila-v1.pdf (hexagonmath.org).
  MY DESIGN IDEA (ordinal side): define σ : E0 → List ℕ (smoothed canonical word) recursively on CNF;
  SF := range σ; rank of SF word := σ⁻¹. Needed: σ strictly monotone (CNF < ⇒ lex <); SF closed under
  prefix + last-digit lowering; cut-structure lemma (U(c-1)B^m ∈ SF, cofinal in α); greedy by lex argument
  (V=U(c-1)V' with V' exceeding B^∞ contradicts cofinality; clipped prefix is lex-max of cost n+1).
- 2026-12-08 Simulator confirms word model exactly (restart keeps h, positive cut moves h by -2; marks only
  in restarts; stair r = clipped prefix of 1,2,3.. with cost exactly r). sigma.py confirms σ monotone,
  prefix/lowering closure, greedy = lexmax over SF (cost<=19). norm.py: ‖λ[y]‖<=(y+1)‖λ‖, normal-sum law.
  Blueprint written + sent.
