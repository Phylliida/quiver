# Patch proposal for `user-impl/is_mutation_acyclic_adj.sage`

**Applied on 2026-11-28** to `user-impl/is_mutation_acyclic_adj.sage`, at the user's request. The unpatched
original is kept in `user-impl/old/is_mutation_acyclic_adj_unpatched_2026-11-28.sage`. The cap is checked
by bit length; see below. It adds three cheap stopping rules (Pair, TS,
ICC) and the entry cap. It is **sound**: every answer the unpatched program gives is unchanged. It **always halts**,
thanks to the cap. In practice the rules stop every known loop within a few steps.

## The diff

```python
# --- new helpers (anywhere above is_mutation_acyclic) ---
def possig3(M):
    # number of positive eigenvalues of a symmetric 3x3 integer matrix
    # (Descartes' rule on the charpoly; exact, because the roots are real)
    co = [c for c in M.charpoly().list()[::-1] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)

def shadow_fires(C, beacon, A):
    # NO-certificates that cannot occur in a run ending obtuse (TERMINATION-PROOF Lemma 6.1)
    n = C.nrows(); G = C*A*C.T; h = [C[i]*beacon for i in range(n)]
    if any(h[i]^2 + h[j]^2 - G[i,j]*h[i]*h[j] <= 0 for i in range(n) for j in range(i+1, n)):
        return True                                              # pair rule
    if any(possig3(G.matrix_from_rows_and_columns(T, T)) <= 1
           for T in Combinations(range(n), 3)):                  # triple-signature rule
        return True
    Z = []                                                       # imaginary-cone consistency (ICC)
    for i in range(n):
        for j in range(i+1, n):
            if G[i,j] <= -2: Z.append(C[i] + C[j])
            elif G[i,j] == 2:
                d = C[i] - C[j]; Z.append(d if d*beacon > 0 else -d)
    ZA = [z*A for z in Z]
    return any(ZA[a]*Z[b] > 0 for a in range(len(Z)) for b in range(a+1, len(Z)))
```

```diff
     for i in range(n):
         C_vectors[i] = normalize(C_vectors[i], beacon)
+    E = (n*(1+max(abs(x) for x in U.list())))^ceil(n^6/2+3*n^5/2+15*n^4/2+15*n^3/4)   # CAP.md
     while True:
+        if shadow_fires(C_vectors, beacon, A) or max(abs(x) for x in C_vectors.list()) > E:
+            return (False, None, C_vectors) if return_Cs else False
         result = descend_adjacent(C_vectors, beacon, U)
```

Cost per step: `O(n²)` exact comparisons for the pair rule and `O(n³)` small characteristic
polynomials for the triple rule, alongside the `O(n³)` scan the program already does. `E` is computed
once. It has about `10⁴` digits for `n = 5`, and comparing integers against it is cheap.

## Why the answers do not change (soundness)

All three tests return `False` only on runs that could never end obtuse. Ending obtuse is the only way
the program says `True`.

* **Pair rule.** `D(x,y) = ψ(x)² + ψ(y)² − A(x,y)ψ(x)ψ(y) ≤ 0` for two state vectors.
  * Suppose the run ends obtuse at `Γ`. By Lemma 6.1(c), `{x,y}` is a complete exceptional sequence in
    a wide subcategory `≅ mod kQ_S` whose simples `σ₁, σ₂` have `ψ(σ_i) > 0` and `A(σ₁,σ₂) = −m ≤ 0`.
  * `D` is half of `ψ·adj(A_S)·ψᵀ`, so it is invariant under `GL₂(Z)`. Computed on the simples it is
    `ψ(σ₁)² + ψ(σ₂)² + mψ(σ₁)ψ(σ₂) > 0`.
  * See PAIR-RULE.md, which also proves the version for all pairs of real roots, via Dyer.
* **Triple-signature rule.** Three state vectors whose `A`-Gram has exactly one positive eigenvalue.
  * By Lemma 6.1(c), their span carries the Tits form `2I − N` of an acyclic quiver with 3 vertices.
  * `tr N = 0` together with Perron–Frobenius (`ν₁ ≥ |ν₃|`) gives `ν₂ ≤ 0`. So the form has two
    eigenvalues `≥ 2`, and its signature is a congruence invariant.
  * See COMPLETENESS.md §9, which also proves the version for all triples of real roots, via Dyer and
    reverse Cauchy–Schwarz.
* **Entry cap.** CAP.md: at the best class, every visited entry is `≤ E`. So the cap never cuts off a
  run that would answer `True` there.
* Lemma 6.1 uses Igusa–Schiffler and Crawley-Boevey/Ringel (exceptional sequences in hereditary
  categories). CAP.md is a paper proof; its Lean formalization is planned in
  CAP-LEAN-BLUEPRINT.md, not yet started.

**About the third rule (ICC).** It is now part of the diff above. Fire if `A(x+y, x'+y') > 0`, or `A(x+y, δ⁺) > 0`, or
`A(δ⁺, δ⁺') > 0`, for state pairs with `A(x,y), A(x',y') ≤ −2` and oriented null vectors `δ⁺` of state
pairs with `A = 2`. It is sound by Lemma 6.1(a), Dyer's canonical simple systems, Dyer arXiv:1210.5206
Thm 6.3, and `A ≤ 0` on the imaginary cone (COMPLETENESS.md §17). It fires on all six known loops by
step 13 and never on YES runs. Together with Pair, it closes the whole `Z = ∅` regime (COMPLETENESS.md Theorem 20.1, when `ρ` is
Salem or quadratic). Cost: `O(n⁵)` per step.

## Why it always halts

There are finitely many integer states with entries `≤ E`, and total height strictly decreases. So
the loop runs at most `n((2E+1)ⁿ − 1)` times (Lean: `adj_capped_halts`, for any cap).

## What it does in practice

| input | first `False` from |
|---|---|
| D, D′, D″, E (Markov `K = 0` loops) | triple rule, step 0 |
| U8, U10 (tubular loops) | triple rule, steps 9 and 15 (pair rule at 10 and 15) |
| U9 | pair rule, step 0 |
| 129 stored suspects | all caught; ICC alone at step ≤ 13 on every long run |
| 317 YES instances (200 short + 117 long) | no rule fires; answers unchanged |

The cap has never been needed. Whether it can be dropped, i.e. whether the three rules are complete
on their own, is tracked in COMPLETENESS.md:
* **proved:** complete on pair regimes, on semidefinite regimes, on all `p ≤ 1` blocks, and on the
  **entire `Z = ∅` regime** when `ρ` is Salem or quadratic (Theorem 20.1);
* **open:** `|Z| ≥ 3` with an indefinite `Z`-lattice of `p ≥ 2` and an unbounded `Z`-Gram, plus the
  exact degenerate coincidences of Lemma 14.1;
* **known gap for special `ψ`:** a periodic tangent cascade on a `(2,1)` block evades all three rules
  (COMPLETENESS.md §22). For the actual beacon it would need an `s`-independent coincidence with
  `V ≠ 0`. **This is why the cap stays in the patch.** An optional fourth rule, TAN′ (COMPLETENESS.md §23),
  catches that evader. It is sound, `O(n³)` per step, and silent on all 317 YES runs.

## Update 2026-11-28: applied, and the cap is provably unnecessary for `n = 4`

* **Applied** to `adj.sage` as in the diff above, with one change. The cap test is
  `max|entry|.nbits() > Ebits`, where `Ebits = ceil(exponent) · (n(1+max|U|)).nbits()`. Since
  `2^{Ebits} > E`, this fires only when some entry exceeds `E`, so it is still sound. It also avoids
  building the integer `E`, which has about `10⁶` digits at `n = 10`.
* **Checks** (Python port, same rule definitions in `allrules_check.py`):
  * the loops D, E and U8 are stopped at steps 0, 0 and 7;
  * results on the YES datasets are in `v0/patch_test_yes*.txt`.
* Sage is not installed in this environment, so the `.sage` code was checked by review only. Run one
  YES and one NO example in Sage to confirm.
* **RANK4.md** proves that for `n = 4` with `V = 0`, Pair + TS + ICC alone stop every infinite run, so
  the cap is never needed there.

## Update 2026-11-28 (later): Euler-inverse rule and `ρ < 0`, applied

Two more sound, cheap checks are now in `adj.sage`.

**1. `ρ < 0` ⇒ NO.** This is checked once, right after the beacon is computed.
* A run can end obtuse only if `U` is braid equivalent to an acyclic Euler form. Then `c ∼ Φ_Q`, whose
  dominant eigenvalue is positive (TERMINATION Prop. 1.2: Case A forces `ρ > 1`).
* This answers NO at once on about 35% of `(2,2)` inputs.

**2. Euler-inverse rule `J`** (PROVER-INSIGHTS R4.1). Inside `shadow_fires`, fire if
`J(S) = h_S E_S⁻¹ h_Sᵀ ≤ 0`, where `E_S` is the χ-Gram of `S` in state order.
* It is tested on height-sorted prefixes of size `3, …, n−1` and on all triples. Pairs are already the
  Pair rule.
* *Soundness.* `J` is basis-invariant, and in the simple basis of the wide subcategory it equals
  `d(I − N)⁻¹dᵀ ≥ Σd_i² > 0`.
* *Coverage.* It catches every run with vanishing heights whose vanishing block has a bounded
  internal Gram along a subsequence, for any `V`.
* *Python-port checks* (`v0/j_rule_check.py`):
  * the loops D, E and U8 are caught at steps 0, 0 and 10;
  * all 200 YES runs end obtuse with `J` silent.

`shadow_fires` now takes `U` as a fourth argument. As before, the `.sage` code was reviewed but not run,
since Sage is not installed here.
