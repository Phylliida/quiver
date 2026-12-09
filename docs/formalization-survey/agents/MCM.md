# MCM journal (McMullen: Coxeter spectral radius >= Lehmer)

## Goal
Phase 1: blueprint docs/formalization-survey/mcm/BLUEPRINT.md (McMullen 2002 proof structure for
Coxeter transformation of connected acyclic quiver with indefinite Cartan form: rho >= lambda_Lehmer).
Phase 2: formalize `rho_ge_lehmer` in lean/QuiverMutation/McMullen/ (any orientation; close or report gap).
Status msgs to main after Phase 1 and after bipartite case.

## HANDOFF
- Phase 1 design done (see mcm/BLUEPRINT.md). Key facts:
  * McMullen Thm 5.1 (any Coxeter element, any nonneg symmetric adjacency incl. multi-edges) recast in M-matrix
    form: if y>=0, y!=0, A_adj y >= a y and a*sqrt t >= t+1 then NOT Pos(Amat U t). Proof: Pos M => z>=0, M^T z=1
    (M^-1 >= 0 via WildPSD.nonneg_of_mulVec_nonneg); P=(t+1)I-M>=0; sqrt(P_ij P_ji)=sqrt t*A_ij (U upper
    triangular); g=sqrt(u z); Cauchy-Schwarz => sqrt t A g < (t+1) g; pair with y.
  * Combinatorics: copy UGPattern.lean (nopat only used in pat_false) with new witness LWit (real y, col sums
    <= -c y), c = alphaL-2; 16 rational patterns with 100*(C w) <= -w; T126 exact Perron vector in alphaL.
  * coxeter B = s_0...s_{n-1} wrt cartan B only depends on |B|: drop UpperLabelled by B+ (upper-ization).

## Current state
- Created dirs. Reading library + paper.

## Plan
1. Download paper; read relevant sections.
2. Survey library: WildGap.lean, PerronFrobenius.lean, BipartiteSpec.lean, RingelSpec, UGPattern.
3. Blueprint.

## Log
- 2026-12-08 start.
