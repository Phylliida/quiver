# SDESC journal

## Goal
Phase 1: self-contained proof `docs/adjacent-descent/simple-poly/SDESC-PROOF.md` of the simple root-descent rule
(ONE-WAY or LAZY): (i) termination + correctness (obtuse root basis or correct rejection), (ii) explicit polynomial
update bound, (iii) polynomial bit sizes. Exact-arithmetic random test script (ranks 3-8, affine + indefinite).
Status message to main after Phase 1.
Phase 2: Lean in `lean/QuiverMutation/SimpleDesc/`: computable rule on integer matrices, correctness in library
root-system language, update bound, Costed cost bound; stretch: `decidePolySimple` like `E2E/A_XN6.lean`.
`SimpleDesc/CheckAxioms.lean`.

## Current state
2026-12-12: started. Read COMMON.md and the six notes (LOCAL, STATELESS, GRAM, PARTNER, LAZY, ONE-WAY).

## Plan
1. Analyse the ONE-WAY rule + LAZY's sharper count; find gaps.
2. Write SDESC-PROOF.md, test script.
3. Status message.

## Design decisions (Phase 1)
- Rule = ONE-WAY partner descent with three repairs: (a) **radical check**: accept partner z only if
  (x+z, e_j) <= 0 for all eligible j (then supp(x+z) is affine and x+z is its null vector); this reduces the
  count to GRAM's argument (no crossing estimates, no 231 bound needed); (b) **cap** CAP=2(n+1)^3 additions in the
  search (classification-free termination); (c) eligibility threshold K=2(n+1)^3+1 instead of 6n
  (classification-free: ||d||_1 <= 2(s+1)^3+1 via the search chain + library `card_classes_le`).
- Stretches via quarter-bit bins beta(h)=floor(log2 h^4): small step = no bin changes. #large <= 4n(l+1).
- Indefinite path estimate via library `pattern_lemma` (witness <=10 nodes, entries <=231).
- PD chunk bound via library `play_length_sq` (4n^2).
- Correctness on valid inputs: library `pair_pos_of_obtuse` (discriminant), `dyer_simple_system`.
- Bound: O(n^15 Z^2) classification-free (O(n^8 Z^2) with classification marks<=6 and K=2n+30).

## Log
- 2026-12-12 start. Checked GRAM analysis in detail: sound once shifts use radical null vectors.
- Wrote `docs/adjacent-descent/simple-poly/sdesc_check.py` (rule + proof-quantity checks). Runs 40x(3 fam)x(n=3..8)
  seed 7: all pass (14713 steps, 11943 shifts, stretch max 1318, kind-2 intervals checked). Job sdesc-check-60 running.
- Bound derived: N <= 1.3e5 n^6 (n+1)^9 Z^2, Z = bitlen(H0). Writing SDESC-PROOF.md next.
- Wrote SDESC-PROOF.md (§0-12).
- Job sdesc-check-60 (seed 11) FAILED 'shift component not affine': SCRIPT BUG, not a gap. Instance: n=5, family
  affine, seed 11 run order (see /tmp/sdesc_repro.py logic), step 14: pivot 0, C={0,1,2,4} = triangle A2~ {0,1,2}
  plus pendant 4 (indefinite), supp delta={0,1,2} affine, delta=(1,1,1,0,0), (delta,e_4)=-1 <= 0 so the radical
  check passes. This is exactly Lemma 3.4 (supp delta affine, C may be larger/indefinite; kind I has priority).
  The stress check wrongly assumed C affine for every shift. Fixed: kind-2 stress uses shifts with PSD C only; added
  checks of Lemma 3.4 (supp delta affine with null vector delta) and Lemma 3.3 (PSD C => C = supp delta) at every shift.
  Rerun as job sdesc-check-60b (seeds 11, 12): all checks pass both seeds (shift_indefC 63/12, intervals2 6114/5443,
  maxratio 1.27e-13). Affine max updates/Z = 0.43..5.8 for n=3..8 (1660 updates, Z=288 at n=7 vs bound 3.9e22).
  Added explicit paragraph on shifts with indefinite C after Lemma 3.4, and §12 results.
- PHASE 1 DONE. Next: status message, then Phase 2 (Lean).

## Phase 2 plan (Lean, lean/QuiverMutation/SimpleDesc/)
1. Rule.lean: computable `step`/`run` on (E : Mat n, h : Vec n) with fuel; pair choice via List.argmin on Lex key.
2. Basic.lean: step matrix Ms, E' = Msᵀ E Ms, h' = h ᵥ* Ms, det = ±1, unit diagonal, heights positive/nonincreasing.
3. Roots.lean: strings (Lemma 2.1), W/Φ preservation (2.2).
4. Valid.lean: Lemmas 2.4-2.6 via `pair_pos_of_obtuse`, `dyer_simple_system`.
5. Affine.lean: Lemmas 3.1-3.5 (reuse AffData, card_classes_le).
6. Stretch/Chunk/Bound: §4-9 (pattern_lemma, play_length_sq). 7. Cost.lean, CheckAxioms.lean.
