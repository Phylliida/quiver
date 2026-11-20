# Journal: step count for the bounded decision procedure (Lean)

User request (2026-11-19): "can you formalize in lean that it will always give YES or NO in
finite time? (and how many steps)" — about `mutation_acyclic_bounded.py` = Lean `decideMA'`
(DecideExp.lean) with the closed-form box X = (n+β+2)^(5(n+3)^4).

## Current state
- Termination is automatic in Lean (decideMA' is a total computable function), correctness
  `decideMA'_iff` uses only `speyerThomas`. Pair count `decideMA'_search_le` (no axioms).
- Missing: a cost model and a step bound for the whole run (BFS + checks + root descents).

## Plan
New leaf file `lean/QuiverMutation/DecideCost.lean` (imports DecideExp; no upstream edits).
1. `Costed α` = value + step count (writer monad over ℕ). `bind` adds costs.
2. Cost model: unit-cost integer RAM. Basic linear-algebra ops charged by the naive
   operation count (dot 2n, mulVec 2n², matMul 2n³, mutate ≤ 10n², box test 2n², matrix
   equality n², list membership |S|·n²). Control flow (BFS rounds, loops over sets, the
   data-dependent root descent with fuel = height) goes through the monad, so the count
   follows the program.
3. `decideC B : Costed Bool` with X = (n+β+2)^(5(n+3)^4) (as in the Python), K = max(β,2).
   - BFS: (2K+1)^{n²}+1 rounds on Finsets (val = bfsStep), round cost charged per element.
   - search: anyF over reach, matBox X (B0), matBox X (r), univ perms; checkC.
4. Theorems: `decideC_correct : (decideC B).val = true ↔ MutationAcyclic B` (speyerThomas only),
   `decideC_cost : (decideC B).cost ≤ (n+β+2)^(C·(n+3)^6)` (no axioms), C ≈ 13–14.
5. Report; commit.

## Log
- 2026-11-19: journal started; reading DecideExp/Checker/Roots for reusable lemmas.
- Design fixed: `Costed` = writer monad; values by pure Lean functions, steps by `tick k` next to
  them (tick/time-credit method). Loops as monad loops: `allC` (list), `anyF` (Finset scan, cost
  Σ (w + cost)), `iterC` (rounds), `rootDescentC` (fuel recursion, mirrors `rootDescent`).
  Charges: mutate 12n², box 2n², BFS round |S|·n·(14n² + |S|(n+1)n² + 1), root round 3n²+n,
  reflection step 2n, isRealRoot 5n, checkBase = 8n²+18n³+8n⁴ (sum of named parts), box element
  n², perm n, initial 3n²+5(n+3)⁴+12. X = certBox n β = (n+β+2)^(5(n+3)^4) (closed form, like the
  Python), correctness via smallData_mono + certBound'_le. Target bound q^(13(n+3)^6).
  Exponent check: search ≤ L·b²·n!·(3n²+n+cc), cc ≤ 49 q⁴ X ⇒ ≤ q^(11(n+3)^6); BFS ≤ L³q⁸.
- sz* helper lemmas in DecideExp are private → copy into new file.
- DecideCost.lean part 1 compiles (`lake env lean`): Costed, allC/anyF/iterC, rootDescentC (val +
  cost ≤ fuel(3n²+3n)), isRealRootC (cost ≤ 5n + nX(3n²+3n)), checkC (val = check, cost bound),
  certSearchC (val), bfsStepC, decideC, val_decideC, decideC_correct. Lesson: omega treats
  products as atoms but normalizes `3*n*n` oddly; use calc + ring for the recursive step.
- Next: cost_bfs_le, cost bound for the search, final decideC_cost ≤ q^(13(n+3)^6).
- DecideCost.lean compiles fully with `lake env lean` (no warnings): decideC_correct,
  decideC_cost ≤ (n+β+2)^(13(n+3)^6). Helper lemmas: expo_facts/init/bfs/search, rounds_le,
  bfs_total, search_total, nest_le. Lessons: `set` caused isDefEq timeouts → use `generalize`;
  omega needs syntactically equal atoms (eta-reduced `certSearchC X` vs `fun M => ...`).
- Next: add to QuiverMutation.lean, `lake build`, #print axioms, commit, report.
- Audit of ticks: raised upper labelling to 2n², +1 index test per pair in obtuse/posFirst,
  identity matrix n² per reflection product, BFS per-pair 15n² (copy of S); cc bound now 64q⁴X.
  lake build OK, no warnings in DecideCost, no sorry. Axioms: decideC_correct = speyerThomas;
  decideC_cost, val_decideC = none (Lean's three only). README row added. Committing.
- 2026-11-19 (later): user asked for a Python file that acts identically to the Lean.
  Plan: `mutation_acyclic_bounded_lean.py` = literal transcription of DecideCost.lean returning
  (val, cost): same loops (all B0 ∈ matBox, all r ∈ matBox, all perms, full scans), same ticks.
  Exact shortcuts only: BFS stops at the fixed point and adds the remaining rounds' (identical)
  cost; optional small X. Cross-check: Lean #eval of the same components with small X on
  n = 1, 2 must give identical (val, cost).
- Python transcription written; matches Lean #eval of decideCX (decideC with box X) exactly on
  n = 0 (X = 0, 1) and n = 1 (X = 0, 1, 2). Full decideCX at n = 2 does not finish in Lean:
  Finset.union keeps the new (deeper) closure representatives, so after 626 BFS rounds matrix
  entries are 626-deep closures (exponential). Workaround: compare components at n = 2
  (certSearchC per quiver, iterC for a few rounds) instead.
- Rank-2 component check: certSearchC (X = 0, 1; five quivers) and iterC rounds 0–3 (three
  quivers) give identical (val, cost) in Lean #eval and Python. Composition check: Python total
  for b1, X = 1 is 3149 + (146 + 625·340) + 2·(4 + 4924476) = 10064755 = decide_c output.
  Harness files in docs/decide-cost-crosscheck/ (run leanfaith*.lean with `lake env lean` from
  lean/, pyfaith*.py with python3). Committed.
