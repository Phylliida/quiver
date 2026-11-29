# Costed SELECT (`SelectCost.lean`): progress notes

Goal: `candidatesC : Mat n → Costed (List (Perm (Fin n)))` with `.val = candidates`, cost `≤ SelP n (Nat.size (maxAbs B'))`
(explicit polynomial), tick convention of `DecideCost.lean`; signOf charged by `Exact.signCost`, Berkowitz/adjugate by
`LinAlg.berkC`/`adjC`; bit-size bounds for all integers handled.

## 2026-11-29 plan
- File imports `DecideWild` (reuse `betaW`, `ePhi`, `Sb`, `betaB`, `abs_Phi_le`, `rowS_Phi_le`, `abs_adjC_le`, `tupC`).
- `cwTgtC`: same well-founded recursion as `cwTgt`, tick `nodeC L = c (L+1)^3` per node (findDup/findChord by the
  `splits` enumeration + windTarget). Node count `≤ L^3 + 1`: dup split `L1+L2 = L`, `L1,L2 ≥ 1`; chord split
  `L1+L2 = L+2`, `L1,L2 ≥ 3`. Value bound `|cwTgt T| ≤ |T|` (actually `≤ max 0 (|T|-2)`).
- `bfsC` (n rounds, tick per round), `kapC` (n² closed walks of length ≤ 2n+1), `bfIterC` (monadic loop, tick per
  round `3n²+n`), fuel `bfFuel w ≤ poly(n)` since `|κ| ≤ 2n+1` → `lambdaOrderC` cost is poly(n) only (no β).
- `perronSignC`: U, Φ (tick `cPre`), `berkC`, `adjC`, `rowS`, `n²` signOf for goodRow + `n` signOf for zPoly,
  each charged `Exact.signCost`; bounded via `Exact.signCost_le` → `signCostB` → explicit poly via 2-power bounds.
- `perronExtC`: extW (tick), `bfIterC` with fuel n², sort (tick).
- Bit sizes: theorem collecting bounds for κ, w, fuel, BF iterates, Φ, rowS, companionInv, zPoly/adjEntry coefficients.

## 2026-11-29 progress
- DONE `cwTgtC` + `cwTgtC_spec` (val, cost `≤ cwB L = (L³+1)·8(L+1)³`, `|cwTgt| ≤ L-2`), equation lemmas
  `cwTgt_dup/short/chord/leaf` (avoid `split` on the plain `cwTgt` match: use these instead).
- NEXT: `bfsC`, `kapC`, `bfIterC`, `lambdaOrderC` (+ BF iterate bounds), then `perronSignC`, `perronExtC`.
- DONE (compiles, no sorry): `bfsC`, `kapC` (`|κ| ≤ 2n`), `bfIterC`, `bfRound_iter_bounds`, `bfIter_eq_iter`,
  `lambdaOrderC_spec` (cost `≤ lamP n`, no β), `perronExtC_spec` (`≤ extP n`), `perronSignC` + `val_perronSignC`,
  `cost_perronSignC_le_psP` (via `signCost_le` → `signCostB_le_sigB` with `S ≤ 2^aS`, `λ ≤ 2^cZ`),
  `candidatesC`, `val_candidatesC`, `cost_candidatesC_le : cost ≤ SelP n (Nat.size (maxAbs B'))`.
- NEXT: bit-size theorem (`SelBits n s = 4 (n+1)^3 (s+1)`), clean monomial bound for `SelP`, import + axioms.
- DONE bit sizes: `LamBits`/`ExtBits`/`SignBits` (Props), `lamBits_le` (`16(n+1)^8`), `extBits_le`, `signBits_le`,
  headline `select_bits` (all `≤ 2^(SelBits n s)`, `SelBits n s = 4(n+1)^3(s+1)`), `bits_le_SelBits`.
- NEXT: monomial bound `SelP n s ≤ 2^19 (n+1)^18 (s+1)^3` (developing in scratch with copied ℕ definitions).
- DONE `SelP_le : SelP n s ≤ 2^19 (n+1)^18 (s+1)^3`, `cost_candidatesC_le_monomial`, `decidePWS` (SELECT charged)
  with `cost_decidePWS_le ≤ SelP + costW`. Import added to `QuiverMutation.lean`; `lake build QuiverMutation.SelectCost`
  OK; axioms of all headline theorems: propext, Classical.choice, Quot.sound.
- Review fixes in progress: `sortTick` must include inverting the rank table (`n²`): `n + n·(5n)`; strengthen
  `SignBits` to sums of absolute values (covers all partial sums of the unit-charged dot products) and sublists of
  the reflection list (prefix or suffix evaluation order).
- DONE review fixes: `sortTick n = n + n·(5n)` (rank table + its inverse); `lamP ≤ 549 (n+1)^8`, `extP ≤ 14 (n+1)^4`,
  `psP ≤ 277526 (n+1)^18 (s+1)^3`, so still `SelP ≤ 2^19 (n+1)^18 (s+1)^3`. `SignBits` now bounds sums of absolute
  values of the terms of every unit-charged matrix product entry (prefix/suffix products of reflections via
  sublists `reflList`, `N^k N`, `Σ_k N^k`, the `z` coefficients); `LamBits` also bounds `N κ`.
- FINAL: `lake build QuiverMutation.SelectCost` OK, no sorry/axiom/native_decide/decide; all headline theorems use
  only propext, Classical.choice, Quot.sound.

## Summary of the statements (namespace `QuiverMutation.SelC`)
- `val_candidatesC (B') : (candidatesC B').val = candidates B'`
- `cost_candidatesC_le (B') : (candidatesC B').cost ≤ SelP n (Nat.size (maxAbs B'))`, `SelP = lamP + psP + extP`
- `SelP_le n s : SelP n s ≤ 2^19 (n+1)^18 (s+1)^3`; `cost_candidatesC_le_monomial`
- `select_bits B' r o sg : LamBits B' r X ∧ ExtBits B' o sg X ∧ SignBits B' o X`, `X = 2^(SelBits n s)`,
  `SelBits n s = 4 (n+1)^3 (s+1)`; `bits_le_SelBits : |x| ≤ X → bits x ≤ SelBits n s + 1`
- `decidePWS` (= `decidePW` with SELECT charged): `val_decidePWS`, `cost_decidePWS_le ≤ SelP + costW`.
