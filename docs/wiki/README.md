# Quiver-mutation wiki

Results from formalizing Tang's undecidability of quiver mutation equivalence and its follow-ups, together with the
mutation-acyclicity decision project, organized by topic.

Status tags used throughout:
- **[Lean]**: machine-checked with only Lean's standard axioms; theorem names are given.
- **[num]**: exact integer check; the script is named.
- **[paper]**: proof sketch, mostly from an external AI prover; not refereed.
- **[classical]**: standard, or from the literature.

## Results by topic

| page | contents |
|---|---|
| [UNDECIDABILITY.md](UNDECIDABILITY.md) | Tang's theorem in Lean, the shrinking sizes (10⁴⁰ → 244), per-program quivers (ZFC, Antihydra), strict sources, Busy-Beaver |
| [DECIDABILITY.md](DECIDABILITY.md) | mutation-acyclicity in P, kernel descent, weak sources, the corank frontier |
| [COLLATZ.md](COLLATZ.md) | the verified 196-vertex Collatz quiver, finite-quotient blindness, the distance project, prover claims |
| [RESTORING-GROUPS.md](RESTORING-GROUPS.md) | what groups mutation loops can form: rank, corank and vertex laws; the verified registers |
| [SIGN-COHERENCE.md](SIGN-COHERENCE.md) | a counterexample to the Gekhtman–Nakanishi asymptotic sign coherence conjecture (4-cycle of weight 4, pair moves), and links to our frozen-row work |

## Novel results

| page | contents |
|---|---|
| [novel/README.md](novel/README.md) | every result we believe is new, with novelty tags (checked / likely / new proof / first formalization), plus errata found in the literature |

## Zoos

| page | contents |
|---|---|
| [INVARIANTS.md](INVARIANTS.md) | invariants and non-invariants (matrix-level, graded, local, group-level, structural) |
| [DESCENT.md](DESCENT.md) | descent algorithms (kernel, flat, height, Coxeter-axis, accelerated, adjacent) and their lower bounds |
| [CONSTRUCTIONS.md](CONSTRUCTIONS.md) | gadgets, freezing and locking devices, registers, undecidable quivers, certificates |
| [OBSTRUCTIONS.md](OBSTRUCTIONS.md) | impossibility theorems: gadget size, encodings, size barriers, resource laws, complexity |
| [OPEN-PROBLEMS.md](OPEN-PROBLEMS.md) | open questions by topic, with pointers to prover prompts |

## Source notes

The pages link to these:
- `docs/tang-undecidability/README.md`
- `docs/size-reduction/` (NOTE, SELF-CANCEL, OBSTRUCTIONS, KLR, GADGET-MIN)
- `docs/kernel-descent/` (NOTE, FLAT-DECIDABILITY, prover prompt, check scripts)
- `docs/collatz/` (README, IDEAS, DISTANCE-BLUEPRINT)
- `docs/small-cancellation/`
- `docs/sign-coherence/` (NOTE and check scripts)
- `docs/RESULTS.md` (the mutation-acyclicity project)

**Current verified records (2026-12-01):** Collatz quiver on **54** vertices (`NormRoute.collatz_quiverN3_iff`) and undecidable mutation equivalence on **62** vertices with an explicit quiver (`NormRoute.exists_undecidable_quiver_62`). On **38** vertices it is existential, via Ren's ported 3-relator universal group (`NormRoute.ren_undecidable_quiver38`). All are Lean with standard axioms. Earlier: 56/64 (four data rows) and 100/124 (Theorem J).
