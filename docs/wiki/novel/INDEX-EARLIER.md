# Index: novel results of the earlier project (before the 2026-12-07 survey)

Compiled 2026-12-08 by agent NOVEL. Coverage of the repo: [COVERAGE.md](COVERAGE.md). Tags: [README.md](README.md).
Only proved results are listed ([Lean] with checked theorem names, [paper] checked by hand or audited, or exact
[num] certificates); each page ends with what was left out and why.

| page | contents |
|---|---|
| [DECIDABILITY.md](DECIDABILITY.md) | mutation-acyclicity in P ((n+s+3)^65, Lean), Theorem X′, explicit bounds (Theorem D), certificates (Theorem A), small seeds, polynomial real-root test, accelerated descent n⁵(X+1), uniform growth + pattern lemma, depth bound, lower bound, Lorentzian termination, finite/affine branch, decideME, three alternative decidability proofs, corank-1 strict sources, the user's adjacent and first programs (halting, correctness, stopping rules) |
| [STRUCTURE.md](STRUCTURE.md) | Theorem M and the arrow inequality, slice chambers, Theorem P, selection and chain theorems, τ-shift / Lemma D without cluster categories, spectral gap 1 + 1/231, classification-free finite/affine structure, partial results on Conjecture MH, **negative answer to Fomin–Neville's congruence problem** (and the 9-vertex trees), minimum gadget size, Lipschitz obstruction, first formalizations (Speyer–Thomas, Ringel, Kac sign, Dyer, FN wiggle, Seven) |
| [UNDECIDABILITY.md](UNDECIDABILITY.md) | undecidable mutation classes on 62 (explicit) and 38 vertices, formula 4(r+6)+2, norm theorem, two-row stage 3, per-program quivers (Antihydra 4,108; K211 122,764; K215 125,068), Busy Beaver corollaries, strict-source undecidability, Collatz group and quivers (54 explicit, 38), finite-quotient blindness, Collatz distance bounds, explicit universal program; Tang's theorem and Novikov–Boone formalized; 134-vertex Collatz-cycle pair (survey-era addendum) |
| [SIGN-COHERENCE.md](SIGN-COHERENCE.md) | Lean counterexample to Gekhtman–Nakanishi / Burcroff–Neville (eventual) asymptotic sign coherence, mutable-part reading (16 + 2 vertices) |

**Counts (table rows):** [new: checked] 3 (P-time decider; FN congruence problem; sign-coherence counterexample);
[new: likely] ≈ 50; [new proof] 6 (decidability ×2 rows, finite/affine branch, Lemma D route, spectral gap,
finite/affine structure); first formalizations ≈ 12 (listed at the ends of STRUCTURE and UNDECIDABILITY).

**Doubtful or qualified novelty.**
- Decidability of mutation-acyclicity itself and of mutation equivalence with an acyclic side: Tang
  (hexagon:2611.00163) has priority; ours are new proofs plus bounds.
- Novikov–Boone in Lean: concurrent formalizations exist (Ren's `Small-Groups`, `aaslyan/Adian-Rabin`); not
  claimed as first.
- Spectral gap 1 + 1/231: weaker than McMullen's Lehmer bound; only the classification-free proof is new.
- Pattern lemma: rank ≤ 10 for minimal non-finite non-affine diagrams is classical; the explicit-weight,
  classification-free form is ours.
- Busy-Beaver distance corollary: a standard consequence of undecidability (Soukup remarks it); explicit sources
  and the weight version are ours.
- K211/K215 "⟺ ZFC inconsistent" rests on an external proof about the machines.
- Theorem K / G3 (Conjecture MH partial results): [paper], G3 not independently audited.
