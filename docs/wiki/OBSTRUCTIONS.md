# Obstructions zoo

Theorems saying something can't be done, or can't be done cheaply. Status tags as in [INVARIANTS.md](INVARIANTS.md).
The longer notes are in `docs/size-reduction/OBSTRUCTIONS.md`, `SELF-CANCEL.md`, `GADGET-MIN.md` and
`docs/kernel-descent/FLAT-DECIDABILITY.md`.

## 1. Gadget size and local architectures

| obstruction | statement | status |
|---|---|---|
| **minimum gadget size** | no active block with ≤ 3 vertices and even entries can shift G_fg, whatever the frozen data | [Lean] `no_small_gadget`, `min_gadget_size` |
| radical reflections need 4 vertices | with P𝟏 = 0, strict budgets and zero-charge rows (radical or not), a ≤ 3-vertex word can't change any outside coordinate | [paper] |
| locked pairs | two equal-coordinate vertices joined by an even edge can't start a strictly decreasing reverse word; kills the 48-vertex ZᵀEZ family | [paper] |
| R\|_{K_T} = −I | a radical reflection must negate both local kernel directions (LP test) | [paper] |
| minimum control block | self-cancellation plus a no-zero-subset control vector needs ≥ 5 coordinates | [paper] |
| neutral dimensions | effective kernel dimensions need opposite-column pairs | [paper] |

## 2. Encodings and simulations

| obstruction | statement | status |
|---|---|---|
| no nonlinear re-encoding of pair moves | averages evolve linearly onto rowspan(D), a free product of C₂'s with no ℤ², but Tang's group contains ℤ² | [paper] |
| signed doubling can't be removed | all Gram entries ≤ −2 ⇒ free product of involutions; and a parity-rank theorem mod 2 | [paper] |
| polynomial encodings can't halve | no polynomial B(n) implements B(2n) → B(n) with bounded-length words | [paper] |
| passive controller | a never-mutated controller only accumulates *additive* records | [paper] |
| anisotropic visible form | no unipotent isometries, so the intended computation is impossible (repaired by redesign) | [paper] |
| frozen block holds no memory | it is determined by the rest (Schur complement; for Markov registers even with charge) | [Lean] gadget form; [paper] general |
| 7-vertex Collatz simulator | admits the shortcut "pop everything, push 1" | [paper] (motivates the HNN layer) |

## 3. Size barriers for undecidability

| obstruction | statement | status |
|---|---|---|
| reflection count ⇒ relator count | a k-generated undecidable M ≤ F×F gives an undecidable group with ≤ k − 2 relators, so N < 50 in the 4m+2 architecture would beat the 9-relator record | [paper] |
| **fiber product can't be the whole restoring group** | at any rank; undecidability needs an invisible kernel | [paper] |
| invisible-kernel dimension | a positive lift of the irreducible fiber-product action needs a faithful hidden part, giving 7 dimensions abstractly | [paper] |
| rank 2 and rank 4 | rank-2 transports have ≤ 1 expanding eigenvalue (polygon invariant); two orthogonal rank-2 supports can't realize the quotient | rank-2 part [Lean] `loop_card_expanding_le_one_of_rank` (`PolyArea/`); rank-4 part [paper] |
| stage-3 rigidity | the stage-3 agent rejected the two-row flag argument for m > 4. The coordinator's re-reading suggests the flag argument *is* valid when the τ-eigenspaces are orthogonal and V is nondegenerate, so the remaining gap is whether the hypothesis gives hL ⊆ V. **Re-audit queued** | `SELF-CANCEL.md`, FLAT-DECIDABILITY (18-vertex section) |
| rank-4 batch obstruction | at rank 4 with integral det-1 normals, at most 4 reflection normals (mod-2 types) | [paper] |
| selector restrictions | single hidden direction; saturated selection impossible; zero-mean markers carry no history | [paper] |
| linear average channel | in opposite-column architectures, averages evolve linearly and independently of differences, so nonlinear gates can't be chained by linear copying | [paper] (Collatz batch 13) |
| re-pairing duplicates doesn't help | within-class differences evolve linearly however opposite columns are re-paired | [paper] |
| cyclic initializers | three commuting copies by cyclic conjugation need ≥ t − 1 commutation helpers (a RAAG argument) | [paper] |
| no octahedral symmetry in the baseline | finite subgroups of (ℤ * C₂) ⋊ C₂ have order ≤ 4, so S₄ doesn't embed | [paper] (elementary) |
| period-two rigidity | selector orbits under a fixed word have period ≤ 2 | [paper] |
| one-sided selector words | a word acting as (g, 1) visibly can be accepted by some selector only if it uses all four batch labels, each an even number of times (mod-3 argument); none exist through length 18 (145M words), so any such word has length ≥ 20 | [paper] + [num] (the prover's) |
| bounded averages | with bounded average coordinates, no injective constant-cost binary push exists (O(k^d) states vs 2^k stacks) | [paper] (Collatz batch 13) |
| Lipschitz obstruction | a fixed mutation word acts on frozen rows as a Lipschitz PL map, so it can't make an unbounded update conditional on a bounded state coordinate | [Lean] `frozenMap_lipschitzWith`, `frozenMap_smul` (`Inv/Lipschitz.lean`). Scope: frozen rows (frozen × mutable entries) only — frozen–frozen entries CAN multiply (`frozenFrozen_mul`) |
| reflection-coordinate enabling | with all-even weights, two instructions can't each disable the other by zeroing a reflection coordinate (gcd parity) | [paper] |
| derived-subgroup helpers (period 2t, t odd) | an 8-point permutation model satisfies every norm relation of every helper in [H_∞, H_∞] but not the cross-copy centralization | [paper] + **[num]** (`perm_certificates_check.py`) |
| norm relations never force exact commutation | compatible norm relators lift trivially to central extensions of the packing product | [paper] |
| quadratic norms (five-norm problem) | with periodicity kept, one compatible norm with nonzero degree-2 component can't force raw derived centralization (class-3 Lie dimension count); a cubic norm succeeds in class 3 but fails in the actual group | [paper] + **[num]** (`five_norm_certificates_check.py`) |
| exact-leaf programming (G, G⁻¹) | the leaf-invisible kernel K ≅ F_∞ meets L × R trivially; any free H with [H, ηH] = 1 avoids K | [paper] |
| odd-only helpers | central extension by ω = uv′ − vu′ survives compatible odd helpers but not [a, cd] | [paper] + their checks |
| single-helper infrastructure merge | twisted conjugates of da^±d⁻¹ fail by the cubic Magnus invariant −2k(v+1)[X,[X,Y]] | [paper] |
| affine halving | B₀ + nC: bounded-length halving holds for only finitely many m | [checked by hand] |
| variable multiplication | no fixed finite set of mutation words multiplies two unbounded registers under an affine encoding (Lipschitz) | [Lean] `no_frozen_multiplication_finite`, `frozenMap_no_mul` (`Inv/Lipschitz.lean`), frozen-row encodings |

## 4. Restoring-group resource laws

All [paper]; see [RESTORING-GROUPS.md](RESTORING-GROUPS.md).
- corank ≥ 3t for F₂^t;
- rank ≥ 2t for ℤ^t;
- 5t vertices (5t + 1 connected);
- corank 2 is trivial or ℤ;
- rank 2 is free;
- torsion-free.

## 5. Decidability and complexity

| obstruction | statement | status |
|---|---|---|
| undecidability | general, strict positive-kernel, explicit 244 / 264 vertices | [Lean] |
| **no computable bound** on mutation distance or peak weight | Busy-Beaver | [Lean] |
| finite-quotient blindness | finite and linear invariants can't detect Collatz counterexamples in G_C | [Lean] |
| descent lower bounds | Kronecker M/2, U_k k/2+1, kernel descent Θ(max entry) | [paper] / [num] |
| corank-2 non-uniqueness | a class can contain two inequivalent strict sources | [num] (`PROVER-PROMPT-DECIDE.md` D2) |
| one endpoint, infinitely many transported vectors | weight-4 4-cycle (corank 2) | [num] |
