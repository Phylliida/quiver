# Blueprint: the simple-basis search rule — soundness and completeness (2026-11-29)

Source: prover round 25 (`docs/adjacent-descent/PROVER-INSIGHTS.md` R25). Goal (user, 2026-11-29): prove the rule
**sound** (never fires on a run that ends obtuse) and **complete** (the descent plus this rule halts on every input),
first on paper (this file), then in Lean. It is an alternative backstop to the structural rules and to the entry cap,
needing **no size constant**.

## 0. The rule (set version)

Notation as in the Lean program: `U` unitriangular (`IsUnitri`), `χ = U`, `ψ = beaconOfR U s v₊ v₋`, states `Γ t` (visited
families, columns `Fin n → Vec n`), `colMat`.

**Candidates.** A *candidate* is a pair `(N, S)` with
* `N : Mat n`, integral, `N ≥ 0`, strictly upper triangular; put `B = 1 − N` (an acyclic Euler form);
* `S : Mat n` integral and invertible over `ℤ`, with `Sᵀ B S = U` (an integral congruence from `U` to `B`);
* `d := ψ ⬝ S⁻¹` satisfies `d > 0` entrywise (`ψ` is positive on the candidate simples, the columns of `S⁻¹`).

**Surviving candidates.** `Cand t = {(N, S) candidate : ∀ s ≤ t, ∀ k, S *ᵥ Γ s k ≥ 0}` (every visited vector so far
has nonnegative coordinates in the candidate simple basis).

**Rule.** `SearchFires t :⇔ Cand t = ∅`. In the loop, carry the surviving set as part of the loop state
(`Cand (t+1) = Cand t ∩ {S : S·Γ(t+1) ≥ 0}`), or define it from the iterate index (the plain run is deterministic).

**Implementation remark (not needed for the theorems).** The prover's depth-first search with monotone residual
pruning enumerates `Cand` incrementally at polynomial cost per iteration (one search action per iteration; a
candidate passing the static tests is held while `S·Γ t ≥ 0`). Soundness and halting below transfer to it verbatim;
the set version is the mathematical core.

## 1. Soundness

**Theorem S.** If the run ends at an obtuse visited family `CT` with `IsUnitri (gram U CT)` and positive heights
(the hypotheses of `allRules_contra` / `shadow_of_visited`), then `Cand t ≠ ∅` for every `t`.

**Proof.** Take `S = (colMat CT)⁻¹` (integral: `CT` is a `ℤ`-basis), `B = gram U CT = (colMat CT)ᵀ U colMat CT`,
`N = 1 − B`.
* `N ≥ 0` strictly upper: `B` unitriangular and obtuse.
* `Sᵀ B S = U`: immediate.
* `d = ψ ⬝ colMat CT` = the heights of `CT`, all `> 0`.
* `S *ᵥ Γ s k ≥ 0`: by `visited_lift` (`Wide/RunLift.lean:266`), `Γ s k = colMat CT *ᵥ (E k).dimv` for modules `E k`,
  so `S *ᵥ Γ s k = (E k).dimv ≥ 0`. ∎

Lean: short (~150 lines). Then the analogue of `allRules_sage_noFire`: at the best class the search rule never fires,
so the augmented program answers `true` (mirror `TermCorrect.lean`).

## 2. Completeness (halting)

**Theorem C.** On every input in the program's domain (`IsUnitri U`, `EigenOK`, `EigenCheck`, `s > 0`), the descent
with the search rule (alone, or together with any other rules) halts.

Write `c = −U⁻¹Uᵀ`, `c_B = −B⁻¹Bᵀ`, `H = max_k ψ(Γ 0 k)` (heights never increase, so every visited height is `≤ H`).

### C1. Invariants transfer along a candidate congruence
From `SᵀBS = U`: `c = S⁻¹ c_B S`. Hence
* `charpoly c_B = charpoly c`;
* `b := n − tr(U⁻¹Uᵀ) = n − tr(B⁻¹Bᵀ)`;
* `J := ψU⁻¹ψᵀ = d B⁻¹ dᵀ` (as `ψ = d S`);
* left eigencovectors: `λ±S⁻¹` are left eigencovectors of `c_B`, so `d ∈ span(ℓ₊, ℓ₋)` (eigencovectors of `c_B` for
  `ρ^{±1}`); right: `S v = a v_B` for `v` a right `ρ`-eigenvector of `c` (similarly at `ρ⁻¹`), with `a ≠ 0`.

### C2. `N` is bounded
`B⁻¹ = Σ_{k<n} N^k ≥ 1 + N` entrywise (`companionInv`, `Trace.lean`). So `b = tr(B⁻¹Nᵀ) = Σ_{i<j} N_ij (B⁻¹)_ij ≥
Σ N_ij²`, hence `0 ≤ N_ij ≤ √b`. Finitely many `N`. Also `P(N) := max (B⁻¹)_ij` is bounded.

### C3. Candidates are connected and wild
* **Wild:** `charpoly c_B = charpoly c` has the root `ρ` with `|ρ| > 1` (`IsWild` of the skew matrix `B_sk` with
  `companion B_sk = B`; `companion_mul_coxeter`: `coxeter B_sk = c_B`).
* **Connected** (prover's argument): if the vertex set splits as `P ⊔ Q` with no `N`-entries between them, `c_B` is
  block diagonal, both blocks have reciprocal characteristic polynomials, and the simple roots `ρ, ρ⁻¹` belong to the
  same block, say `P`. Then left eigencovectors of `c_B` for `ρ^{±1}` vanish on `Q`, so `d` vanishes on `Q`,
  contradicting `d > 0` (`Q ≠ ∅`).
* Hence `SpectralData` of `B_sk` exists (`spectralData_nonempty`, Ringel): `ρ_B > 1` simple, maximal modulus, with
  **positive right eigenvectors** `y⁺, y⁻` of `c_B` for `ρ_B^{±1}`. By strict dominance of the input's `ρ`
  (`EigenOK`) and equal characteristic polynomials, `ρ_B = ρ` (in particular inputs with `ρ < 0` have no candidates).

### C4. Finitely many candidates survive time 0
Let `(N, S) ∈ Cand 0`, `T = S·colMat(Γ 0)` (integral, `≥ 0`), `h = ψ·colMat(Γ 0)` (start heights), so `h = d T`.
* `J = dB⁻¹dᵀ ≤ n² P(N) d_max²`, and `J ≥ Σ d_i² > 0`; so `d_max ≥ √(J/(n²P))`.
* Let `j` be an index with `d_j = d_max`, `q = row j of T`. Then `h_k = Σ_i d_i T_ik ≥ d_j q_k`, so
  `q_k ≤ H/d_max ≤ H n √(P/J)`. Finitely many `(N, j, q)`.
* **Recovery:** `(N, j, q)` determines `d`. With `v_E = colMat(Γ 0)⁻¹ v` (right eigenvector of the start Coxeter matrix)
  and C1, `T v_E = a y⁺` (up to scaling `y⁺`), so `q·v_E = a y⁺_j` and `a = q v_E / y⁺_j` (`y⁺_j > 0`). Then
  `h v_E = d T v_E = a (d y⁺)` fixes `d y⁺`; likewise `d y⁻`. Since `d ∈ span(ℓ₊, ℓ₋)` and the pairing matrix
  `(ℓ_± y^±)` is diagonal with nonzero entries (distinct eigenvalues pair to zero; a simple eigenvalue pairs
  nondegenerately), `d` is determined.
* Given `d > 0`, every row satisfies `T_ik ≤ h_k / d_i`. Finitely many `T`, hence finitely many `S = T·colMat(Γ 0)⁻¹`.
So `Cand 0` is finite.

### C5. Each candidate dies on an infinite run
Suppose the run is infinite and `(N, S) ∈ Cand t` for all `t`. Then `S·Γ t` is integral, `≥ 0`, and
`d·(S·Γ t) = ψ·Γ t ≤ H` entrywise, so `(S·Γ t)_ik ≤ H/d_i`: finitely many values, hence (S invertible) finitely many
`Γ t` — contradicting strict decrease of total height (`run_totalHeight_lt`). ∎

### C6. Conclusion
`Cand 0` finite (C4) and each member dies at a finite time on an infinite run (C5); `Cand` is decreasing in `t`. So
some `Cand t = ∅`, and the rule fires: no infinite run. With soundness (§1) and YES soundness (`adjRunsWith_yes`):
**the descent + search rule halts on every input and every answer is correct; at the best class it answers YES.**

Note: Theorem C needs neither the other rules nor Route A; Theorem S needs Route A (`visited_lift`).

## 3. Lean plan (estimate ~1,800 lines; new files `UserImpl/Search*.lean`)

| WP | content | est. |
|---|---|---|
| S1 | definitions: `IsCand`, `Cand` (as a `Set` in the loop state or from iterates), `SearchFires`, the augmented loop and `SearchRunsTo` (mirror `loopBodyG`/`AdjGRunsTo`) | 200 |
| S2 | soundness (Theorem S) from `visited_lift`; best-class `true` (mirror `TermCorrect`) | 300 |
| S3 | C1 invariants (`b`, `J`, eigencovectors/eigenvectors under congruence) | 250 |
| S4 | C2 bound on `N` (`companionInv ≥ 1 + N`, trace identity) | 150 |
| S5 | C3 connected (block argument) + wild + `SpectralData` + `ρ_B = ρ` | 350 |
| S6 | C4 finiteness (row bound, recovery, `Set.Finite` plumbing) | 350 |
| S7 | C5 + C6 halting theorem (mirror `TermFinal`) | 200 |

Rules for the formalization: standard axioms only; final theorems carry only the domain hypotheses of
`adjFull_halts` (and the best-class hypotheses of `TermCorrect` for the YES statement).

## 4. Optional extensions
* The incremental DFS (polynomial cost per iteration) with the same soundness and halting.
* The explicit bound `f(n)·M^{g(n)}` (prover's budget arithmetic): needs effective Liouville via norms; large.
