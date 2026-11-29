# DecideWild Lean notes

Goal: computable `decidePW : Mat n → Costed Bool`, soundness, completeness (connected wild), polynomial cost.
Main file: lean/QuiverMutation/DecideWild.lean

## Journal
- 2026-11-29: started. Reading SelectStage, CertStage, DecideCost, OracleData, ExactCost.
- Finding (BARRIER): `cost_checkC_le` is LINEAR in the entry box X (root test = descent with fuel = height).
  With rows bounded by (Λ²cCⁿ)²BnC = 2^{poly}, checkC costs 2^{poly} unit steps. Descent length = depth-1 of
  the row as a real root of B0; no polynomial depth bound is available (and likely false: Kronecker-type
  subsystems give depth ~ β). So "poly cost via checkC" is impossible as posed. Plan: build pipeline
  generic in the root-test fuel; decide later between full checkC (unconditional completeness, exp cost)
  and capped fuel (poly cost, conditional completeness).
- Other findings: (1) `Affine.CFP n a s X Co` is LINEAR in the entry bound `a` (value, not size) -> as stated,
  the macro cost bound is polynomial in maxAbs B', i.e. exponential in size. Need a size-a variant of
  `Affine.bits_le` for a poly closed form. (2) `candidates` (SELECT) has no costed version: uncharged.
  (3) cert_stage only gives ∃ τ, ∃ π'. Plan: copy cert_stage into `cert_stage_alg` exposing hRR, nonzero,
  sign-coherence, StOk of the row signs; theoremA_core_at with explicit computable τ = partPerm (stable
  partition by Nonneg); transfer from cert_stage's π' to the computed `UserImpl.tri_order` order.
- Files: DecideWildCert.lean (cert-level lemmas), DecideWild.lean (algorithm + theorems).
- DecideWildCert.lean compiles: partPerm (+first/prod), theoremA_core_at, certTau, check_of_signs_at,
  reorder lemmas + check_reorder, CertFactsAlg, cert_stage_alg (copied proof of cert_stage).
- Design: oracle uses data-independent S := Sb n β ≥ rowS Φ (needs |Φ| ≤ EΦ = (n(1+2β))^n) so that the
  oracle cost is a function of (n, β). Bs entries ≤ (2(n+1)(EΦ+1))^n (LinAlg.abs_adjCoeff_le_nat).
- DecideWild.lean: algorithm defs (decidePW, runSeed, runOne, certStageC, searchC, tryG, neumannC) compile,
  computable. Soundness `decidePW_sound` DONE. Completeness pieces done: geomS/neumann_inv, tryG_val,
  searchC_complete, certStageC_complete. Next: abs_reflProd_le, oracle construction, runOne_complete,
  decidePW_complete.
- 2026-11-29: `decidePW_sound` and `decidePW_complete` DONE (standard axioms only). Next: cost.
  Cost plan: (a) structured bound costW n β (explicit defs, uses oracleCost with uniform j=2n, CFP' with
  size a), (b) closed form. checkC term is n·capW·(3n²+3n) per check: exponential (barrier).
- DecideWildCost.lean: Affine.CFPS (size-a macro bound, CF_le_CFPS), Accel.cost_accelC_affFS, oracle charge
  CoW (uniform in j ≤ 2n), layer costs cTry/cSearch/cCert/cRun/cSeed, `cost_decidePW_le : cost ≤ costW n β`
  (β = betaW B'). Compiles. Next: closed form (Pol) and the split poly part + root-descent part.
- Closed-form plan (DecideWildPoly.lean): Z = n + size β + 2; P-algebra (x ≤ Z^k) and L-algebra
  (x ≤ 2^(Z^k)) with autoParam exponent side goals; split costW = poly part (Xc := 0) + root part
  Nch·(fuelW+1)·2n²(3n²+3n)·capW; capW ≤ 2^(Z^14).
- 2026-11-29: ALL headline theorems compile (standard axioms only): decidePW_sound, decidePW_complete,
  cost_decidePW_le (structured), cost_decidePW_split, costP_decidePW_le (poly part ≤ (n+s+3)^269),
  cost_decidePW_poly (≤ PolW = (n+s+3)^269 + (n+s+3)^23·2^((n+s+3)^14)). Imports added to
  QuiverMutation.lean. Remaining: warnings cleanup, final notes.

## FINAL STATE (2026-11-29) — all four files build; `lake build QuiverMutation` succeeds; no sorry/axiom
Files: lean/QuiverMutation/DecideWildCert.lean (721 lines), DecideWild.lean (732), DecideWildCost.lean (388),
DecideWildPoly.lean (603). Imports added to lean/QuiverMutation.lean.

### Headline theorems (namespace QuiverMutation.DecideW), axioms [propext, Classical.choice, Quot.sound]
- `decidePW_sound : IsSkew B' → (decidePW B').val = true → MutationAcyclic B'`
- `decidePW_complete : IsSkew B' → IsConnected B' → IsSkew B0 → UpperLabelled B0 → IsConnected B0 →
   IsWild B0 → (sd : SpectralData B0) → mutateSeq ks B0 = relabel π B' → (decidePW B').val = true`
- `cost_decidePW_le : (decidePW B').cost ≤ costW n (betaW B')`   (structured, β = max 1 (maxAbs B'))
- `cost_decidePW_split : cost ≤ costP n β + rootW n β * capW n β`
- `costP_decidePW_le : costP n β ≤ (n + size(maxAbs B') + 3)^269`        (all but root descents)
- `cost_decidePW_poly : cost ≤ PolW n (size (maxAbs B'))`,
   `PolW n s = (n+s+3)^269 + (n+s+3)^23 * 2^((n+s+3)^14)`.
  Supporting: `rootW_le : rootW ≤ Z^23`, `capW_le : capW ≤ 2^(Z^14)`, `CoW_le ≤ Z^121`, `CFPS_le ≤ Z^160`,
  `cIter_le ≤ Z^201` (Z = n + size β + 2).

### Algorithm outline (DecideWild.lean)
decidePW B' = anyL (candidates B') (runSeed B')
runSeed: tick(cPre + cParam); U = companionAt B' σ; fch ← berkC n Φ; Bs ← adjC n Φ (Φ = reflProd (U+Uᵀ));
  anyL (choices n) (runOne U fch Bs β), choices = (r₊, r₋, σ∈{±1}, ε∈{±1}, j ≤ 2n): 4n²(2n+1) runs.
runOne: O = rawO (Exact.rawOracle fch n (2n+1) Sb 0 Sb Bs r₊ r₋ ε j, negated if σ = -1);
  Γ0 = normPosC O e_a; accelC O (U+Uᵀ) (affMacroF … xW) (capOK eW) eW ubW budW univ Γ0;
  on `some (Γ'', _)`: certStageC.
certStageC: tri_order (Γ U Γᵀ) → list l, P = colMat (Γ ∘ l.getD); Ginv = geomS (1 − PᵀUP) n (Neumann);
  Pinv = Ginv·PᵀU; searchC (fuel = size mStar) from M = Φ: R = Pinv·M, cap |R| ≤ capW, try g = ±1:
  rows r_k = g·R e_k, τ = partPerm (Nonneg ∘ r), checkC ⟨quiverOfGram (PᵀUP), r∘τ, τ⟩ (Uᵀ−U); else M := M².
Parameters: Sb = n·(n(1+2β))ⁿ + 1, xW = size BnC, eW = BnC·n!·max(1,BnC)ⁿ, ubW = ubd n BnC,
  budW = n·xW + n(ubW+1)(n·xW+1), capW = (Λ²cCNⁿ)²·BnC, fuelW = size mStar.

### Extra hypotheses: none beyond the task's for soundness/completeness. Caveats for the cost:
1. ROOT-DESCENT BARRIER: checkC's real-root test (rootDescent, fuel = height) costs ≤ n·X·(3n²+3n) for rows
   in the box X, LINEAR in X. Rows are ≤ capW ≤ 2^(Z^14), so the root part rootW·capW is exponential.
   No polynomial bound on descent lengths is available (descent length = depth−1; c-vectors with Kronecker-
   type components have depth ~ entries). A polynomial-time real-root certificate is the missing piece.
2. SELECT (`candidates B'`) is a plain function with no costed version: uncharged.
3. Affine.CFP was linear in the entry bound `a`; replaced by `CFPS` (size a), proof copied (CF_le_CFPS).
4. Not executable in practice (#eval on a rank-2 quiver did not finish in 10 min; PSD witness search etc.).
