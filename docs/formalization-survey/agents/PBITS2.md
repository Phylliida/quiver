# PBITS2 — bit sizes inside the fold solver

## Goal (coordinator, 2026-12-23)
Close the one gap left by PBITS (journal `agents/PBITS.md`, files `lean/QuiverMutation/SimpleDesc/PhaseBits*.lean`):
bound the intermediate rationals of the linear solver `Affine.gsolve` (`lean/QuiverMutation/Affine/MacroF.lean`)
as it is called by the PHASE fold `foldT` (`SimpleDesc/PhaseRule.lean`) on the system `G_FF w = p_F`.

Deliverable (new files `lean/QuiverMutation/SimpleDesc/PhaseBitsSolve*.lean` only):
1. A general lemma about `gsolve k M r` for an integer matrix `M` (entries `|M i j| ≤ a`) and an integer right-hand
   side (`|r i| ≤ b`): every rational computed in the recursion (each reduced matrix entry
   `M (i.succAbove j) l.succ − M (i.succAbove j) 0 / M i 0 * M i l.succ`, each reduced right-hand side, each pivot
   quotient, each partial sum and value of the back substitution) has numerator and denominator bounded by an
   explicit function of `k`, `a`, `b` (polynomial bit size, e.g. `≤ (k·a)^k · max(b,1) · k!`-type bounds), via the
   classical fact that the entries after elimination are ratios of minors of the augmented matrix (Schur complement
   / Sylvester identity / Bareiss), with any row permutation chosen by `find?`. State it in a form that a later
   bit-cost proof can use (bounds on the values passed to each arithmetic operation in the recursion).
2. The PHASE instance: with `a = 12` (`AffSit.G_le`) and `b` from `phaseBits_state`, every such intermediate value
   in a PHASE fold is at most `bitV s n Z` (or an explicit bound of the same order; if `bitV`'s constant 2000 is
   not enough, define a slightly larger `bitV'` and state the headline with it). Headline `phaseBits_solve`, same
   hypotheses as `phaseBits_fold`.
Add the headlines to a new `PhaseBitsSolveCheckAxioms.lean` with `#print axioms`.

Do not edit existing files (PhaseBits* are committed; PhaseCost* and PhaseCostK* belong to PCOST, Evict* to LEVICT3).

## Current state
(not started)

## Plan

## Log
