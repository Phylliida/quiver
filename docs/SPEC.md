# Reviewer specification of the `QuiverMutation` Lean library

The library (`lean/QuiverMutation/`, ~400k lines) is checked by Lean. To know *what* it proves, a reviewer reads one
short file:

* **`lean/QuiverMutation/Spec/Spec.lean`** (~620 lines, imports only Mathlib). It defines from scratch the objects
  (exchange matrices, mutation, mutation equivalence, acyclicity, c-vectors, seeds and cluster variables with
  principal coefficients, Coxeter polynomials, Dynkin orientations, quiver representations and Kac–Moody roots,
  triangulated surfaces as gluings of triangles, the eleven exceptional quivers, X3C, the GI-oracle model, the Collatz map, the
  step-counting model) and states each headline as `def specX : Prop`. It proves nothing except a few sanity
  examples (§9, by `decide`).
* `lean/QuiverMutation/Spec/Check.lean` proves `theorem checkX : Spec.specX` for every headline from the library and
  prints `#print axioms checkX`. Bridge lemmas (spec definitions = library definitions) live here. A reviewer does
  not need to read it: if it compiles, each `specX` holds.

What else a reviewer must trust: the Lean kernel, Mathlib's definitions used in `Spec.lean` (`Matrix`,
`Matrix.charpoly`, `Polynomial`, `AddMonoidAlgebra`, `FractionRing`, `SimpleGraph` isomorphism, `ComputablePred`,
`Computable`, `Primcodable.finArrow`, `Finset`), and, **for the three complexity headlines only**, the step counting
of the named library algorithms (below).

## Running the gate

```
scripts/spec_gate.sh          # all checks; exit 0 iff PASS
scripts/spec_gate.sh --pin    # after a reviewed change of Spec.lean: re-pin its SHA-256, then all checks
```

The gate checks: (1) `Spec.lean` imports only Mathlib and its SHA-256 equals `lean/QuiverMutation/Spec/SPEC_DIGEST`;
(2) every `def specX` has `theorem checkX : Spec.specX` and `#print axioms Spec.Check.checkX` in `Check.lean`;
(3) `lake build QuiverMutation.Spec.Check`; (4) re-elaborates `Check.lean` with `lake env lean` and requires every
axiom report to be within `{propext, Classical.choice, Quot.sound}`; (5) scans every `.lean` file under
`lean/QuiverMutation/` for `sorry`, `admit`, `native_decide`, `implemented_by`, `extern` and `axiom` declarations,
after blanking comments, docstrings and string literals. Status 2026-12-11: **PASS** (20 headlines). The scan has 0
hits; a raw `grep -w` finds 4 matches, all in comments/docstrings (`Tang/MainS.lean:155` and `COQ2/FourVertex.lean:15`
say "no `native_decide`", two Ren docstrings use the English word "admit"). The scan does not cover
`lean/QuiverMutationHeavy/` (opt-in library) or `lean/old/`.

## Headlines

| spec (`Spec.lean`) | library theorem (`Check.lean` bridge) | paper |
|---|---|---|
| `specCalderoKeller` | `CK.calderoKeller` (`CK/Full.lean`) | Caldero–Keller, Ann. Sci. ENS 39 (2006), Thm 4 |
| `specBuanMarshReiten` | `BMR.buanMarshReiten` (`BMR/Main.lean`) | Buan–Marsh–Reiten, Comment. Math. Helv. 83 (2008), Cor 5.3 |
| `specBBH` | `BBH.bbh_mutationCyclic_iff` (`BBH/Classify.lean`) | Beineke–Brüstle–Hille (2011), Thms 1.1/1.2 |
| `specCongruenceNotComplete` | `FNPair.congruence_not_complete` | answers a question of Fomin–Neville (negative) |
| `specMcMullen` | `McMullen.rho_ge_lehmer`, `lehmer_unique`, `lehmerPoly_lehmer` | McMullen, Publ. IHÉS 95 (2002), Thm 1.1 (for quivers) |
| `specSignCoherence` | `SignCoh.rootSC_of_isSkew` (`SignCoh/Facet.lean`) | DWZ II Thm 1.7; GHKK Cor 5.5 |
| `specLaurent` | `Laurent.laurent_phenomenon_sum` | FZ I Thm 3.1; FZ IV Prop 3.6 |
| `specPositivityInitial` | `Positivity.positivity_initial` + `Laurent.iS_eq_sum` | Lee–Schiffler (2015); GHKK Cor 0.4 |
| `specPositivity` | `Positivity.positivity_principal` | Lee–Schiffler (2015); GHKK Cor 0.4 |
| `specFiniteType` | `FiniteType.finiteType_classification` | FZ II Thms 1.4, 1.8 |
| `specKac` | `KacThm.kac_theorem` (`Kac/Transfer.lean`) | Kac, Invent. Math. 56 (1980), Thm 1 (a), (b) |
| `specFeST` | `FeST.fest_main_theorem` (`FeST/MainThm.lean`) | Felikson–Shapiro–Tumarkin, J. EMS 14 (2012), Main Theorem |
| `specEventualSignCoherenceFails` | `SignCoherence.esc_counterexample` | counterexample to Gekhtman–Nakanishi / Burcroff–Neville |
| `specMutEquivUndecidable` | `Tang.mutEquiv_undecidable`, `Tang.tangB0_skew` | Tang, hexagon:2611.00163 |
| `specUndecidable62` | `NormRoute.exists_undecidable_quiver_62` | new (explicit 62-vertex quiver) |
| `specUndecidable38` | `NormRoute.ren_undecidable_quiver38` | new (via Ren's universal group) |
| `specCollatzQuiver38` | `NormRoute.collatz_quiver38` (`Ren/Collatz38.lean`) | new |
| `specMutationAcyclicInP decidePolySpec` | `mutationAcyclic_in_P_N6X`, `_sharp` (`E2E/A_XN6.lean`) | new |
| `specStrongNPHard tangReduceSpec tangReduceCSpec` | `TangNP.tang_strong_np` | Tang §9 |
| `specMutEquivGI meqViaGISpec giToMeqSpec` | `GIUp.meq_polyEquiv_GI` (`GIUp/Final2.lean`) | new (`docs/mutation-equivalence/PAPER-DRAFT.md`) |

All 20 `checkX` depend on exactly `[propext, Classical.choice, Quot.sound]`.

## How to read the cost model (§10 of `Spec.lean`)

`Spec.Costed α` is a value with a natural number, the step count; `Spec.OCosted` adds the list of oracle queries.
In the library (`DecideCost.lean`, "Cost model") an algorithm is an ordinary Lean function in the writer monad
`Costed`: `bind` adds step counts, and each computation is paired with a `tick k` charging `k` steps, where the
docstring next to it justifies `k` as the number of operations of the naive computation. **One tick = one operation
of a unit-cost integer RAM**: an addition, subtraction, multiplication, negation, comparison, `max` or `|·|` of two
integers of any size; reading an input entry is free; finite scans (`anyF`) do not stop early and pay for every
element; loops are monadic iterations, so their steps add up. Bit sizes are not charged per operation; instead the
E2E files bound the sizes of all derived parameters (`E2E/A_N6Bits.lean`), and the bounds are stated in
`Z = n + s + 3`, `s = Nat.size (max |b_ij|)`.

Because step counts are attached by hand, a statement "there is a function with small cost deciding P" would be
vacuous (cost 0, value by classical choice). Therefore each complexity headline is a **predicate on the algorithm**,
and `Check.lean` instantiates it with a named library function. These are ordinary compiled definitions (not
`noncomputable`). What the reviewer must audit to accept the *cost* claims (the correctness claims need no audit):

| spec | algorithm | where the ticks are |
|---|---|---|
| `specMutationAcyclicInP` | `decidePolyN6 = E2E.A.decideCompN6` | `E2E/A_N6Run.lean`, `A_N6Cost.lean`, and the `*C` functions they call (`DecideCost.lean`, `E2E/`, `Accel*`) |
| `specStrongNPHard` | `TangNP.tangReduceC` | `TangNP/Cost.lean` |
| `specMutEquivGI` (1) | `GIUp.meqViaGI` | `GIUp/GadgetRed.lean`, `GIUp/Oracle.lean`, and the costed reference construction in `GIUp/` |
| `specMutEquivGI` (2) | `GIUp.giToMeqC` | `GIUp/EndToEnd.lean`: the cost is the closed formula `cLow p`, justified in its docstring (not derived from ticks) |

The correctness halves (`val = true ↔ …`, the reductions' `↔`, the sizes and entry bounds) are ordinary theorems
about these functions and need no audit beyond the spec.

## Caveats (read before relying on a headline)

* **Acyclic** is "some relabelling has all arrows going forward" (`∀ i < j, 0 ≤ B (σ i) (σ j)`), the library's
  definition; for skew `B` this is "no oriented cycle".
* **Reflection equivalence** uses mutation at sinks/sources (which only reverses the arrows at that vertex).
* **Mutation equivalence** is up to relabelling (a permutation of `Fin n`).
* **Laurent/positivity/finite type** are for the cluster algebra with *principal coefficients*, in the field
  `FractionRing (AddMonoidAlgebra ℚ (ℤⁿ × ℤⁿ))` (Laurent polynomials in `x, y` and their fractions).
  `specPositivity` (expansion in an arbitrary cluster) has coefficients `≥ 0` times Laurent monomials `y^h`,
  `h ∈ ℤⁿ` (the standard `ℤ≥0[y^{±1}]` form); `specLaurent`/`specPositivityInitial` (initial cluster) have
  `h ∈ ℕⁿ`. The library also has the coefficient-free versions (`Positivity.positivity_coeff_free`,
  `Laurent.cf_laurent_phenomenon`), not in the spec.
* `specFiniteType` omits the library's third conjunct (finitely many seeds) and the coefficient-free variant.
* `specKac`: representations of the quiver with `(B0 i j)⁺` arrows `i → j` (any loop-free `B0`, so multiple arrows
  and oriented cycles are allowed), over every algebraically closed field `K : Type`; part (c) of Kac's theorem
  (the number of parameters `1 − q(α)`) is not proved. "Indecomposable" is the elementary definition (nonzero, not
  isomorphic to a direct sum of two nonzero representations); roots are those of the symmetric generalized Cartan
  matrix (real roots = Weyl orbit of the simple roots, positive imaginary = Weyl orbit of Kac's fundamental set).
* `specFeST`: "mutation-finite" is the library's "finitely many matrices reachable by mutation" (equivalent to
  finitely many quivers up to isomorphism, since `Fin n` has finitely many relabellings). Surfaces are the gluings
  of oriented triangles of FST Remark 2.8 with the signed adjacency matrix of FST Def 4.1 (self-folded triangles
  via `π_T`); a reviewer should check these ~60 lines of `Spec.lean` against FST §2–4. The eleven exceptional
  quivers are given by arrow lists (with all trees oriented away from the branch vertex).
* `specEventualSignCoherenceFails` quantifies the 18-vertex quiver existentially (the library's `escB` is explicit,
  `SignCoherence/Walk.lean`) and omits two trivial conjuncts about the sequence `t mod 16` (no immediate
  repetition, `escSeq (16N + i) = i`), which are evident from the spec's definition of the sequence.
* `specMcMullen` states the bound for every real root `λ > 1` of Lehmer's polynomial and separately that such a root
  exists (it is unique, `McMullen.lehmer_unique`); the equality case (`E₁₀`) is not in the spec.
* `specMutEquivUndecidable` is existential in the vertex count; the library's witness `Tang.tangB0` is explicit.
* `specUndecidable38` and `specCollatzQuiver38` have existential witnesses (Higman embedding); `Computable tgt` is
  what makes the Collatz statement non-trivial. The explicit 54-vertex Collatz pair (`collatz_quiverN3_iff`) and
  the 9868-vertex Collatz-cycle pair (`CollatzCycle/`, work in progress) are not in the spec.

## Not in the spec (and why)

* **Computability of mutation-acyclicity** as a Mathlib `ComputablePred` (cost-free companion of
  `specMutationAcyclicInP`): not proved in the library. It needs either a `Primrec`/`Computable` proof of a decider
  or a computable bound on the length of a mutation sequence to an acyclic quiver (with which
  `KDesc/BusyBeaver.lean`'s bounded search would give it). Same for mutation equivalence with a mutation-acyclic side.
* `least_cert_exp` (technical, many hypotheses), Speyer–Thomas, the braid-orbit theorem, FPST results,
  restoring groups, the polygon-area invariant, PA-independence (`PAIndep.hardy_independence`): proved, not specified.
