# REPORT: polytime. The round-9 REDUCE strategy, implemented and tested
*2026-11-28. Code in `code/`, raw outputs in `out/`, running log in `NOTES.md`. Spec: STOPPING-CONDITION.md A.4.
Proof: prover-logs-8. (Saved by the main session from the agent's final message.)*

## Summary
- **Implemented:** REDUCE(y,S), exactly the A.4 pseudocode, with an exact closed-form affine macro
  (prover-logs-8 §4) and two naive macros. Plugged into the exact ACCEL-R of thmg, with heights in Z[ρ].
- **T1:** closed macro = naive play with the same g on 2,272 integer-game macros (Ã₁, Ãₖ, D̃ₖ, Ẽ₆,₇,₈; levels
  l<0, l=0, l>0; endpoints exhausted, first T in C, first T outside C) and on 565 macros at frames (Z[ρ]). Up to
  296,565 firings in one macro (84,415 at frames). 0 mismatches.
- **T2:** 30,000 random games, 1,024 adversarial searches and the 9,620 ugr games; ranks 2–10, all signatures,
  X ≤ 640. 0 illegal firings; every endpoint verified as a T-position.
  - Steps: ≤3.8(X+1) for r≤4, ≤18.2(X+1) for r≤8, ≤30.9(X+1) for r=10 (T₂,₅,₅). Proved: c(r)(X+1),
    c(r) ≈ 10²³–10²⁷.
  - Phases ≤ ~0.72(X+1)+O(1) in every family; max 0.734 at X=480. This is 1/log₂φ²: the witness is the path with
    edge weights −1, −2 (the (2,3,∞) triangle group).
- **T3:** 205,506 exact ACCEL-R+REDUCE descents at O⁺, n=4–8.
  - All ends = Descent / exact ACCEL; 0 NoProgress, 0 errors, 0 timeouts.
  - ≤688 macros per descent, ≤5.0(X+1) (only at X<12). ≤10 REDUCE steps per top reduction (≤4 at n=4).
  - macros/T_cap ≤ 2·10⁻³⁰; entry bits / log₂E_* bound ≤ 2.3·10⁻⁴.
- **No counterexample, no discrepancy.** Surprise: REDUCE is less efficient than the straight-line play (SLP):
  mean 1.8×, up to 28× on hill-climbed games. The cause is single-root firing of finite components (~69 firings
  per phase on T₂,₅,₅).
  - At frames: ≤4× SLP-ACCEL-R macros, and up to 150× fewer where the SLP code has no closed form for the larger
    affine blocks (n=6 e2 seed 778, s=2381/2048: 9 vs 1355).

## 1. Implementation
- **`code/reduce.py`.** Game `(A,p,h,H)` with heights in any ordered ring (IntOps; RhoOps for Z[ρ]).
  - Tracks the displacement c, with y_end = y − Σc_σσ.
  - `fire` raises `Illegal` unless p>0 and H−p·h>0.
  - Phase loop exactly as A.4: least positive σ; exact-inertia PSD test; component C; finite = least-positive
    sweep with a T-test before each firing; affine = one macro, then a T-test.
  - Steps: each single firing = 1; each affine macro = 1 (empty macros also counted separately). Finite sweeps
    checked ≤ |Φ⁺(C)|: 0 violations.
  - `verify()`: positions = p₀−Σc_σA[σ]; height = H₀−Σc_σh_σ > 0; c ≥ 0; endpoint is a T-position.
- **Key remark.** The prover's ray f_i(t) = (1+lt)g_i − t·p_i is the SLP λ_T = f′+Ty restricted to C, with
  f′-positions −g and t = T/(1−lT). So the closed macro must equal the naive restricted SLP with the same g.
- **Closed macro.**
  - Alcove location: root-lattice rounding plus a numbers-game fold on the normalised point.
  - Group action on all positions and the height: Kac translation via `ugr/affine.AffineBlock.apply`.
  - Crossing counts: floor sums over the |Φ⁺| progressions.
  - First T: exponential search plus bisection on t (the predicate "H≤0 or T" is monotone), then exact
    enumeration of the last ≤48 crossing times.
  - Exhausted endpoint (l<0): the dominant representative at t = −1/l.
  - Deviations from §4: search on t, not on the crossing index. A packet at the critical crossing makes REDUCE
    redraw g instead of building a local gallery (never occurred: 0 packets, 0 ties in all runs). ugr's `locate`
    was replaced (too slow on Ẽ₈, X=200).
- **Other macro modes:** `naive-slp`, `naive-least`, and `both` (asserts closed = naive-slp).
- **`code/accelr_reduce.py`.** Subclass of thmg `XAccelR`; thick steps unchanged; episode reduction =
  `reduce_game` on Gram(S) with Z[ρ] heights. Checks:
  - NoProgress (Γ unchanged after the episode);
  - each new row: height = φ(row), positions = pairings with S;
  - `verify()` after every REDUCE;
  - max entry bits of the state.
- **Exact vs float.**
  - Exact: positions (ints), ray parameters (Fractions), heights (ints or Z[ρ] with exact signs via Rho
    refinement + exact zero test), inertia.
  - Float: only X (log₂ of exact heights, ~10⁻⁶ relative) and the printed ratios.

## 2. T1
| test | instances | macros compared | max firings | result |
|---|---|---|---|---|
| t1_validate (int, r 2–9, planted Ã/D̃/Ẽ + random, X≤20) | 6000 | 2272 | 296,565 | 0 err, 0 verify fails; 15 naive caps |
| t1b_frames (Z[ρ]: e2 n4, deep n4, e2 n5) | 300 quivers, 2550 descents | 565 | 84,415 | 0 err, 0 caps |

**Coverage of the 2,272 integer-game macros:**

| by type | count |
|---|---|
| Ã₁ | 542 |
| Ãₖ | 454 |
| D̃ₖ | 405 |
| Ẽ₆,₇,₈ | 294 |
| inside random matrices | 577 |

| by level | count |
|---|---|
| l<0 | 282 |
| l=0 | 162 |
| l>0 | 1613 |
| empty macros | 215 |

| by endpoint | count |
|---|---|
| exhausted | 112 |
| first T in C | 926 |
| first T outside C | 1019 |

REDUCE with `naive-least` on 5,985 games: all endpoints verified.

## 3. T2
**3.1 Random:** `t2_random.py` → `out/t2_random.jsonl`. 30,000 games: random 14,488, planted affine 5,054,
Lorentzian (incl. ugr "outside" entries) 5,205, ≥2 negative eigenvalues 5,253. X ∈ {10, 40, 100, 200, 400};
0 failures.

| r | games | max steps/(X+1) | mean | max phases/(X+1) | max resets/(X+1) | max sel/phase | longest finite sweep |
|---|---|---|---|---|---|---|---|
| 2 | 4201 | 0.73 | 0.20 | 0.455 | 0.366 | 2 | 1 |
| 3 | 3365 | 2.14 | 0.28 | 0.713 | 0.711 | 3 | 3 |
| 4 | 5193 | 3.77 | 0.41 | 0.743 | 0.733 | 4 | 8 |
| 5 | 4356 | 5.28 | 0.46 | 0.711 | 0.708 | 5 | 14 |
| 6 | 4235 | 8.25 | 0.54 | 0.713 | 0.711 | 6 | 27 |
| 7 | 4387 | 11.97 | 0.59 | 0.711 | 0.708 | 7 | 24 |
| 8 | 4263 | 18.19 | 0.66 | 0.713 | 0.711 | 8 | 54 |

| negative eigenvalues | max steps/(X+1) | max phases/(X+1) |
|---|---|---|
| 0 | 3.46 | 0.09 |
| 1 | 18.19 | 0.74 |
| 2 | 4.52 | 0.71 |
| 3 | 2.49 | 0.71 |
| 4 | 1.40 | 0.36 |

ugr `slp_aff` on the same games: mean 0.32(X+1), max 3.09(X+1) (an incompressible finite game at X=10).
REDUCE/SLP: mean 1.77, max 64.

**3.2 Adversarial:**
- `t2_search` (800 searches, r 3–8, all entry sets) + search2 (160 searches, r 4–10, entries 0/1/2, phases
  objective): max steps/(X+1) 8.38 / 8.95 at X=60 / 480; max phases/(X+1) 0.820 / 0.734 at X=60 / 480.
  REDUCE/SLP ≤ 27.7.
- steps(480)/steps(60): median 8.1 (linear growth would be 7.9).
- `t2_salem` (64 searches):
  - T₂,₅,₅: 30.9(X+1) steps, 0.40 phases/(X+1).
  - T₃,₄,₄: 19.0(X+1).
  - Salem trees with affine sub-diagrams (T₂,₃,₇, T₂,₄,₅, T₃,₃,₄, …): ≤0.45(X+1), 1–7 phases; one affine
    macro reaches T.

**3.3 Same games as ugr:** `t2_ugr_same.py`, 9,620 games; e3 heights replayed (A, p, X all matched).

| source | runs | REDUCE max steps/(X+1) | max phases/(X+1) | ugr SLP max/(X+1) | REDUCE/SLP mean (max) |
|---|---|---|---|---|---|
| e1 | 4000 | 1.16 | 0.39 | 0.76 | 1.17 (55.5) |
| e2 | 1920 | 1.05 | 0.43 | 122 | 0.79 (3.2) |
| e3 | 1500 | 1.61 | 0.55 | 50.9 | 0.94 (3.7) |
| e3big | 1500 | 2.37 | 0.67 | 488 | 0.95 (6.7) |
| e3bigX | 1500 | 2.51 | 0.71 | 79.7 | 0.89 (4.8) |
| e4 | 1600 | 2.57 | 0.72 | 1.04 | 0.97 (7.0) |
| e6 | 960 | 2.12 | 0.71 | 0.79 | 0.92 (7.4) |

**3.4 Phase ceiling.**
- Observed: phases ≲ X/log₂φ² + O(1).
- Extremal witness: the 3-node path with edge weights −1, −2. The rank-6 worst instance (seed 535) charges 34 of
  its first 40 resets to it.
- Steps per phase grow with r: average 78 on T₂,₅,₅; worst single phase 115. Per-phase bound: (r+1)(r²+122).
- The φ² phase bound is CONJECTURED (data only).

## 4. T3 (`t3_frames.py`; generators of thmg x2_validate; every grid value; reference = Descent if log₂β≤24, else exact ACCEL)
| n | quivers (skipped) | descents | = reference | NoProgress | err | X max | macros max | macros/(X+1) max | REDUCE steps/ep max | phases/resets per ep max | episodes | eps with ≥2 neg Gram | eps with affine macro | vs SLP-ACCEL-R fewer/equal/more |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 8046 (334) | 61696 | 61696 | 0 | 0 | 2701 | 654 | 1.90 | 4 | 2/1 | 130768 | 0 | 11437 | 23/49361/12312 |
| 5 | 3524 (59) | 34650 | 34650 | 0 | 0 | 2618 | 660 | 3.14 | 7 | 2/1 | 126152 | 277 | 12426 | 66/22241/12343 |
| 6 | 3589 (19) | 42840 | 42840 | 0 | 0 | 2651 | 648 | 3.53 | 8 | 3/2 | 239163 | 3302 | 24627 | 173/20759/21908 |
| 7 | 3642 (2) | 50960 | 50960 | 0 | 0 | 2579 | 688 | 4.09 | 8 | 3/2 | 401100 | 18217 | 43819 | 223/18551/32186 |
| 8 | 961 (1) | 15360 | 15360 | 0 | 0 | 2436 | 110 | 5.01 | 10 | 3/2 | 169987 | 16270 | 19526 | 69/3863/11428 |

- All ends equal the SLP-ACCEL-R end. Max ratio REDUCE/SLP macros = 4; max SLP/REDUCE = 150.
- Max macros/T_cap = 2.0·10⁻³⁰; max entry bits / log₂E_* bound = 2.3·10⁻⁴ (entry tracking on all n≥5 runs and
  10,872 n=4 runs).
- The largest macros/(X+1) occur at X<12. Most macros: hyp generator (thick-step alternations).

## 5. Worst instances (integer games, H = min(h)·2^X)
1. T₂,₅,₅ (`t2_salem` seed 7): node 0 adjacent to 1, 2, 6; paths 2–3–4–5 and 6–7–8–9; all edges −1.
   p = [4,−3,−3,3,1,−4,−4,2,−94,91], h = 1. X=480: 14,848 steps, 190 phases.
2. `t2_random` seed 5161 (T₃,₃,₄ tree): A = [[2,0,0,−1,0,0,0,0],[0,2,0,−1,0,−1,0,0],[0,0,2,0,0,−1,−1,0],
   [−1,−1,0,2,0,0,0,0],[0,0,0,0,2,−1,0,−1],[0,−1,−1,0,−1,2,0,0],[0,0,−1,0,0,0,2,0],[0,0,0,0,−1,0,0,2]],
   p = [2894,−2349,2868,2232,−562,−1791,−2050,2901], h = [5,5,1,1,5,3,4,5]. X=400: 7,294 steps (18.2(X+1));
   SLP 616.
3. Phases: `t2_search2` seed 1075: A = [[2,0,−1,−1],[0,2,−2,−2],[−1,−2,2,0],[−1,−2,0,2]], p = [2,2,−192,−3],
   h = [5,8,4,5]. 353 phases at X=480. Rank-3 version: `t2_search` seed 232, A = [[2,−1,0],[−1,2,−2],[0,−2,2]],
   p = [−2,3,−4], h = 1: 347 phases.
4. T3 worst cases: see §4. Rerun with `t3_frames.py OUT GEN n SEED 1`.

## 6. Discrepancies
None. No closed/naive mismatch, no illegal firing, no endpoint that is not a T-position, no end differing from
the reference, no NoProgress, no packet, no finite sweep longer than |Φ⁺(C)|.

## 7. Open
1. Audit the closed macro.
2. A proof of the φ²-per-phase bound (conjectured from data).
3. Integrate XAccelRReduce with T_cap / E_* into mutation_acyclic.py.
4. n ≥ 9.
5. Compress finite sweeps into one step (needs a matching change to the proof's step count). (Note from the main
   session: the Lean formalization already counts a whole PSD-component play as one macro step.)
6. The finite-type branch (A.6 caveat 1) is untouched. (Since then: solved by the one-vertex extension
   algorithm, PROVER-INSIGHTS round 12.)

## 8. Files
| path | content |
|---|---|
| `code/reduce.py` | REDUCE, affine macros, `verify`, `c_bound` |
| `code/gen.py` | game generators |
| `code/accelr_reduce.py` | exact ACCEL-R with REDUCE |
| `code/t1_validate.py`, `code/t1b_frames.py` | T1 |
| `code/t2_random.py`, `code/t2_search.py`, `code/t2_salem.py`, `code/t2_ugr_same.py` | T2 |
| `code/t3_frames.py`, `code/run_t3_n4.sh`, `code/run_t3_all.sh` | T3 |
| `code/summarize_*.py` | the tables above |
| `out/*` | raw records (`t2_random_oldlocate.jsonl` = first T2a run, before the `locate` replacement) |
