# CONGMA journal

## Goal
1. For each of the 11 genuine census pairs (Q,Q') of acyclic rank-4 quivers: Lean proofs (a) companions integrally congruent
   (explicit g, IsUnit det, decide), (b) not MutEquiv (via CK.mutEquiv_iff_reflEquiv + decidable refl-equiv test).
2. Headline: integral congruence of Lambda-companions strictly coarser than signed braid orbit on mutation-acyclic quivers.
3. docs/formalization-survey/congma/PAIRS.md with provenance; FN big pair braid orbit only if complete proof.

## Current state
- DONE goals 1,2: lean/QuiverMutation/CongMA/Pairs.lean builds (lake build QuiverMutation.CongMA.Pairs), CheckAxioms.lean:
  congruence_strictly_coarser, genuine_pairs, genuine_ok, intCongr_of_inBraidOrbit, not_mutEquiv_of_arrowCount: [propext, Classical.choice, Quot.sound].
- DONE goal 3: docs/formalization-survey/congma/PAIRS.md. FN big pair: OPEN (no proof either way; see PAIRS.md).
- Remaining: final report.

## Plan
- understand census conventions (e16_opptype.py, e17_congr_general.gp, output format)
- library: companion convention, FNPair/Big.lean, GIUp canonC / eq_of_tw, CK.mutEquiv_iff_reflEquiv, CK/Cor1

## Log

1. Census conventions (src/e16_opptype.py, src/acyc.py, out_e15b_W5.txt): tuple a=(b12,b13,b14,b23,b24,b34) >= 0, arrows i->j
   (i<j) of weight a_ij; U(a) = [[1,-a0,-a1,-a2],[0,1,-a3,-a4],[0,0,1,-a5],[0,0,0,1]] = library `companion B_a` (identity order is
   topological, B_a upper labelled). Congruence checked as g^T U_a g = U_b (same as FNPair/Big `gFNᵀ * companion * gFN`).
   refl_class = min canonical form (up to relabel) over sink/source reflection class. opposite-type: refl_class(a) == refl_class(-b)
   (Q_b refl-equivalent to Q_a^op); GENUINE: neither same nor opposite. Rerun of e16 on all outputs: 11 GENUINE, all in
   out_e15b_W5.txt lines 145,146,199,200,203,211,212,213,214,216,217 (82+3+10 opp elsewhere = 85 + 11 = 96).
   Families (congruence classes): F1 {A1=(0,0,3,5,0,5),(0,0,3,5,1,3),(0,0,3,5,3,1)}, F2 {(0,0,4,5,0,5),(0,0,4,5,1,3),(0,0,4,5,3,1)},
   F3 {(0,1,4,5,5,0),(0,1,4,4,1,3)}, F4 {(0,3,4,5,1,1),(0,1,5,4,3,1),(1,0,3,5,0,2),(1,0,5,3,0,2)}, F5 {(0,2,5,5,4,0),(1,2,4,4,0,1),(1,0,4,4,2,1)}.
2. KEY: in every genuine pair the underlying weighted graphs differ; even arrowCount (sum |b_ij|) differs (26v24, 28v26, 30v26, 28v22,
   32v24). Reflections preserve |B| up to relabel (Inv.reflEquiv_abs) => ¬ReflEquiv, also vs opposite (-Q'). No canonC needed.
3. Plan Lean: COQ.IntCongr (U' = G U Gᵀ, G unit) reused; cert lemma from gᵀ U g = U' + IsUnit det. braid orbit => IntCongr for
   companions (CK.colMat_gram + det companion = 1 => det colMat = ±1). Headline: ∃ Q Q' acyclic, ∀ o∈Λ(Q), o'∈Λ(Q'): IntCongr ∧
   ¬InBraidOrbit (Λ-companions of one Q are all in one orbit by CK.braidOrbit_of_mutEquiv with Q~Q, hence congruent).
4. FN big pair (optional): idea = Hurwitz action on upper-unitriangular Gram matrices mod p is well defined; finite orbit mod p as
   bitmask closure certificate. Check numerically first (python) whether some p separates. Only if quick.
5. Pairs.lean written + built first try modulo smallPair_mem (no DecidableEq CPair; used List.Mem constructors). genuine_ok by decide ~ secs.
6. FN big pair: Gram-level Hurwitz orbit mod m (congma/scripts/hurwitz_modm.c, fn_modp_orbit.py, census_modp_orbit.py):
   U(Q2,rev) mod m in orbit of U(Q1,rev) mod m for all m<=21, 23, 25, 27 (orbit sizes factor by CRT, e.g. m=6: 1600=25*64).
   Test separates census pair 5 at m=5,7 (not vacuous). Earlier E14 (journal 426-443): integer flood cap 1e7, frame test mod<=9: nothing.
   => recorded as OPEN; not pursued further (not quick).
