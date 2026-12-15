# DCOST2 journal

## Goal
Lean-verified O(n^5 Z) cost bound for `decideDyadic` (DyadicDecide/Decide.lean), Z B := limitD B.
- `decideDyadicC (B : Mat n) : Costed Bool`, `val_decideDyadicC`.
- `cost_decideDyadicC_le : (decideDyadicC B).cost ≤ C * n^5 * Z B` (n ≥ 1).
- Coordinator refinement: headline = C1·n^5·Z (descent + heights over precision loop) + P_winding(n) +
  P_unit(n, size B) + other preprocessing, each explicit; then corollary C·n^5·Z via Z ≥ n^6/2. Report the
  exact operation count per component (worst case, dominant term), esp. the unit branch (true round count).
- Bit-size theorem for the whole run; explicit polynomial bit cost.
DCOST1 does the descent `reduceDC` (DyadicDescent/CostSpec.lean, `CostStmt`).
Files: lean/QuiverMutation/DyadicDecide/Cost*.lean; headlines CostCheckAxioms.lean.
Paper notes: docs/dyadic-descent/COST-PROOF.md (NOT yet written).

## Current state
PAUSED by coordinator (user low on tokens), 2026-12-14. No Lean files and no COST-PROOF.md written yet.
Only reading done. Phase-1 status message to main NOT yet sent.

## HANDOFF (read this first)
Files read: COMMON.md; DyadicDecide/Decide.lean (full), Select.lean, Exact.lean, Heights.lean (full),
Basic.lean (peel/isAcyclicB, isConnectedB, decideCompD); DecideTop.lean (decideCompC + cost_decideCompC_le
precedent, ticks (n+2)^4 per component); DecideCost.lean header (Costed, tick, allC, anyF, iterC);
UnitAlgoCost.lean (cost_decideUnitC_le: ≤ PU n s = 64 (n+2)^9 (s+1), s = Nat.size (maxAbs B));
ExactOracle.lean (rootTest, signOf, signCost); SelectSigns.lean (sgnAt = signOf with q = 1, bracket [0, rowS Φ]);
LinAlg/Cost.lean header (bit-cost model there, NOT the unit model); headers of Heights*.lean, Guarantee.lean.

### Component map of `decideDyadic` (what must be costed)
- `decideCompD`: closure + subM per component (precedent tick (n+2)^4); recursion. Use a superadditive
  induction: cost(n) ≤ A·n^5 + Σ_comp D-cost, with m^5 + k^5 ≤ (m+k)^5 and Z(sub) ≤ Z(B) (capExp monotone,
  maxAbs_subM_le, Nat.size monotone). NOT the precedent's n·bound(n) form (that gives n^6 Z).
- `isAcyclicB` = peel: ≤ n rounds × find? over n vertices × ∀ w ∈ rem: O(n^3) comparisons.
- `decideUnitC`: existing bound 64 (n+2)^9 (s+1) uses the FUEL n^3+1 rounds per game; coordinator wants the
  true round count reported (not yet analysed; see UnitAlgoDefs.lean `fuel`, `gameC`, DECIDE-SPEC §2).
  Even the fuel bound fits: (n+2)^9 (s+1) ≤ c·n^5·Z since Z ≥ capExp n · size(n(1+β)) ≥ (n^6/2)·max(1,s).
- `selectD`: Wind.windingOrder (BFS, GF(2) chordless basis, Gauss–Jordan over ℚ on k ≤ n^2/2 unknowns,
  Bellman–Ford n+1 rounds), exactOrder ×2 (charL = berk, adjL = adjC, rootCert with kRho bisections, sgnR
  queries: derivL, firstRow ×2 (≤ 2n^2 queries), qPoly), zSigns (n queries), linExt (Kahn), lamTest/rowSigns.
- `precLoop`: ≤ ~log2 Z + 2 calls; each call heightsD e bits then DyadicDescent.reduceD (DCOST1) then
  isConnectedB (O(n^2·n) closure).
- `heightsD`: pairsOf (2n sgnR queries, recomputed EVERY call), hLoop with fuel hFuel = size(wNeed)+1,
  W = bits+8 doubling; each round: rhoBracket U (kW = W + size(rowS Φ)) recomputed FROM SCRATCH (bisection
  with rootTest = Taylor shift of degree-n charpoly), irootCeil (binary search, ~W(n+1) iterations, each a
  (n+1)-th power), boundsP, ivMul + rdP/ruP (floor shifts), roundHE (a general rational floor division).

### Findings so far (potential obstructions to the literal C·n^5·Z target — to report to main)
(A) Rational normalization. If each ℚ op is charged with gcd normalization (cost ≥ bit length B), the
    bisections cost Σ_j n^2·(n·j) ~ n^3 k^2 for k steps; heights refines to W ~ Z bits ⇒ Θ(n^3 Z^2) ≫ n^5 Z.
    Same for sgnR queries: k ~ n^3 log β steps ⇒ ~n^9 log^2 β per query (quadratic in log β, Z is linear).
    Fix (honest, unit-cost model): all bisection/heights rationals are DYADIC; represent as (integer, exponent),
    rootTest at c/2^j via the integer polynomial 2^{jn} f((c+Y)/2^j) ⇒ O(n^2) integer ops per bisection step,
    no gcd. Only Gauss–Jordan (winding) and roundHE (one floor division per row per call) are general ℚ.
    Needs the user's/coordinator's OK that ticks may be justified by this dyadic integer implementation.
(B) log Z factor on per-call overhead. precLoop makes up to ~log2 Z calls; each heightsD call recomputes
    pairsOf (2n sgnR queries, each k ~ n^3 log β bisection steps ⇒ ~2n^6 log β unit ops) and rhoBracket
    (≥ size(rowS Φ) ~ n log β steps per round), and the Liouville precision K_e = wNeed − bits ~ n^4 log β
    is paid per call. Total extra ~ n^6 log β · log Z vs n^5 Z ~ n^11 log β / 2: ratio ~ 2 log Z / n^5 → ∞ for
    doubly exponential β (fixed n). So the literal ∀-input bound C·n^5·Z is FALSE for the code as written
    unless the costed version caches pairsOf (depends only on e) and refines the bracket incrementally
    (bisect (k+j) = j more steps after bisect k) — same value, needs val-lemmas. Even then per-call terms
    ∝ K_e from irootCeil (~W(n+1) iterations) and rdP shifts at W ≥ K_e remain × log Z calls, unless shown
    small; constants: exceed only when log2 Z ≳ n^5/(2c) (n = 3: Z ≈ 1438·size(3(1+β)) ≥ 2876).
(C) hLoop fuel exhaustion on adversarial (negative) inputs. Success at W ≈ wNeed is proved only on positive
    instances (HeightsPos `heightsD_spec`, Liouville for ρ = true eigenvalue). On other inputs the bisection
    limit r* = inf{m : rootTest m} is a root of some f^{(k)} (or 0/S), not necessarily of f; if hTry keeps
    failing the loop runs all hFuel rounds: W_max = (bits+8)·2^{size(wNeed)} ≈ 2(bits+8)·wNeed ~ Z^2 ⇒
    Θ(n^2 Z^2) unit ops even with dyadic arithmetic. Partial argument found: sgnR(a) ≠ 0 implies a(r*) ≠ 0
    rigorously (|a(lo_k)| ≥ L/2, |a'| ≤ len·X, width·len·X ≤ L/4 ⇒ |a(r*)| ≥ L/4), and t = 2^{1/(n+1)} ∉ ℚ(r*)
    (deg r* ≤ n), so x_i(r*) = t·a(r*)b(r*)·(±) + Q_i(r*) ≠ 0 on every input where pairsOf succeeds; but a
    uniform Liouville bound for r* a root of f^{(k)} (non-monic, leading coeff C(n,k)) is NOT in the library and
    wNeed (defined for ρ) may be too small for it ⇒ the cost bound on every input needs either this new
    Liouville bound with an explicit W cap ≤ c·(bits + K'), or accepting a Z^2 worst case. MUST REPORT.

### Next steps (when resumed)
1. Send main the Phase-1 status with (A)(B)(C) and per-component counts; ask: dyadic-representation ticks OK?
   caching pairsOf/bracket OK? how to treat (C) (prove Liouville at r*, or report Z^2 worst case)?
2. Analyse decideUnitC true round count (UnitAlgoDefs.lean: games with fuel n^3+1; ancestor loop ≤ |H| < n).
3. Count windingOrder (Winding*.lean: bfs O(n^2), fam/GF(2) basis, gaussJordan on k ≤ n^2/2 unknowns
   = Θ(k^3) = Θ(n^6) ℚ ops with Edmonds-size entries ≤ k log k bits, Bellman–Ford (n+1)·|cons|).
4. Count exactOrder: berk/adjC costs (LinAlg/CharpolyCost.lean, unit or bit model?), kRho, sgnR queries.
5. Write docs/dyadic-descent/COST-PROOF.md; then Lean Cost*.lean.

## Log
- 2026-12-14: read files listed above; identified obstructions (A)(B)(C); paused by coordinator before writing
  COST-PROOF.md or any Lean.
