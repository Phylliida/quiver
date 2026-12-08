# Decidability: results and the frontier

Status tags as in [INVARIANTS.md](INVARIANTS.md). Algorithms are in [DESCENT.md](DESCENT.md). The full record of the
mutation-acyclicity project is in `docs/RESULTS.md`.

## Decidable

| result | status | where |
|---|---|---|
| **Mutation-acyclicity is in P**: cost ≤ (n+s+3)^272 on n vertices with entries of bit size s | [Lean] `mutationAcyclic_in_P` | `DecideFinal.lean`; `writeup/acyclicity.tex` |
| mutation equivalence, when one side is mutation-acyclic | [Lean] `decideME` | RESULTS |
| finite / affine type in 64(n+2)⁹(s+1) | [Lean] `decideUnitC` | RESULTS |
| **corank-1 strict sources**: unique strict source, greedy descent decides | [Lean] `KDesc.kdDecide_iff`, frozen-row version `kdMemFr_iff` | `KDesc/` |
| corank-1 **weak** sources, arbitrary target | [Lean] `weakSource_decide_iff`, `wkDecide_iff` (`KDescWeak/`) | `docs/kernel-descent/FLAT-DECIDABILITY.md` Thm 3 |
| any corank, when the target is "universally nondecreasing" | [Lean] `flatDecide_iff` (`KDescWeak/`) | Thm 4 |
| flat-only reachability, every vertex initially flat | [paper] | flat cycles; lattice membership for drifts |
| corank 2, strict, fixed principal matrix, same-principal targets | [paper] | restoring group virtually cyclic |
| rank-2 strict restoring groups: subgroup membership | [paper] | free group, Stallings folding |
| bounded-length / bounded-weight reachability | [Lean] `computablePred_within`, `within_of_bounded` | `KDesc/BusyBeaver.lean` |
| bounded-weight reachability is in PSPACE (claimed PSPACE-complete at fixed order) | membership [classical]; hardness [paper] | `docs/collatz/IDEAS.md` |

## Undecidable

See [UNDECIDABILITY.md](UNDECIDABILITY.md). In particular:
- general mutation equivalence, at 244 vertices (explicit);
- **strict sources with a positive kernel vector**, at 264 vertices;
- **tropical coefficient orbits** of the cluster modular group: follows from the verified `Reach5` chain; Lean
  restatement queued.

## The frontier

| setting | status |
|---|---|
| corank 1, positive kernel vector (strict or weak budgets) | decidable ([Lean] strict `kdDecide_iff`; [Lean] weak `wkDecide_iff`) |
| corank 2, positive kernel vector | **open** (`PROVER-PROMPT-DECIDE.md` Target A) |
| large corank, strictly positive vector, strict budgets | undecidable [Lean] |
| mutation-acyclic classes | decidable in polynomial time [Lean] |
| polynomial time for corank-1 weak-source classes (mod graph isomorphism) | **open** (Target B) |

**Coverage of the corank-1 weak-source class** (all-even): exactly the BBH mutation-cyclic triangles at n = 3
(2,196/2,196); 1.4–5.1% at n = 5; 0.7–1.7% at n = 7; 0.4% at n = 9. Never mutation-acyclic. [num] `flat_coverage.py`

**C-matrix dichotomy** (queued for Lean). For the 244-vertex B₀, either membership in the principal-coefficient
exchange graph is undecidable, or the C-matrices needed aren't computably bounded.
