# Counter machines as quiver mutation, with mutation distance equal to running time

## What is wanted

**Only a complete proof is wanted.** Prove the theorem in §2 in full: an explicit construction, uniform in the
machine, together with complete proofs of every clause, including the lower bound for **arbitrary** mutation paths.
The following are **not** wanted, and will not be accepted as an answer:
- a construction for one particular machine, or for a restricted class of machines;
- an upper bound (a compiled path) without the matching lower bound for arbitrary paths;
- numerical demonstrations in place of proofs (numerics are welcome *in addition*, see §2(vi));
- a report of where an argument stops, or a reduction to an unproved "extraction lemma".

If some step resists, keep working on it until it is proved; if the construction has to change to make the
lower bound provable, change it. The previous attempt summarized in §5 is **not** established; you may reuse any
of its ideas, but every piece you use must be proved in your answer.

## 1. Definitions

- A **quiver** on `N` vertices is a skew-symmetric integer matrix `B ∈ ℤ^{N×N}`. All vertices are mutable; there
  are no frozen vertices.
- **Mutation** at `k`: `μ_k(B)_{ij} = −b_{ij}` if `i = k` or `j = k`, and otherwise
  `μ_k(B)_{ij} = b_{ij} + [b_{ik}]₊[b_{kj}]₊ − [−b_{ik}]₊[−b_{kj}]₊`, where `[x]₊ = max(x, 0)`.
  `μ_k` is an involution, and `μ_i μ_j = μ_j μ_i` whenever `b_{ij} = 0`.
- **Mutation equivalence:** `B ~ B'` if `μ_{k_L} ⋯ μ_{k_1}(B) = π·B'` for some word `k_1 … k_L` and some
  permutation `π` (relabelling, `(π·B')_{ij} = b'_{π(i)π(j)}`).
- **Mutation distance** `d(B, B')`: the least `L` over all such pairs (word, `π`); `∞` if `B ≁ B'`.
- **Peak memory** of a path `B = B_0, B_1, …, B_L` is `max_t log₂(1 + max_{ij} |(B_t)_{ij}|)`;
  `σ(B, B')` is the least peak memory over all connecting paths.
- **Counter machine** `M`: counters `r_1, …, r_m ∈ ℕ`, program states `0, …, s`, state `s` = HALT. Each non-halting
  state `q` carries one instruction:
  - `INC(i, q')`: `r_i ← r_i + 1`, go to `q'`;
  - `JZDEC(i, q', q'')`: if `r_i = 0` go to `q''`, else `r_i ← r_i − 1` and go to `q'`.

  A configuration is `C = (q, r_1, …, r_m)`. `M` is deterministic. Assume (this is a normalization of `M`, not a
  restriction) that every halting run ends in the **terminal configuration** `C_* = (HALT, 0, …, 0)`. For a
  configuration `C` whose run halts, `T(C)` is the number of instructions executed until `C_*`, and
  `S(C) = 1 + max over the run of max_i log₂(1 + r_i)`.
- The **configuration graph** of `M` has an edge `C → C'` when one instruction takes `C` to `C'`. Out-degrees are
  `≤ 1`, so the undirected component of `C_*` is a tree rooted at `C_*`. Every undirected path from `C` to `C_*`
  in it therefore traverses the forward run of `C`.

## 2. The theorem to prove

There is an algorithm which, given a counter machine `M` (with `m` counters and `s` non-halting states), outputs
`N = N(M)` and a primitive recursive map `C ↦ B(C) ∈ ℤ^{N×N}` from configurations to quivers, with
`B_* := B(C_*)`, such that, for every configuration `C`:

- **(i) Equivalence.** `B_* ~ B(C)` if and only if the run of `M` from `C` halts.
- **(ii) Distance equals running time.** There are explicit constants `a, b, c₀ > 0` depending only on `M`
  (give them as formulas in `m` and `s`) such that whenever the run from `C` halts,
  `a·T(C) ≤ d(B_*, B(C)) ≤ b·T(C) + c₀`.
- **(iii) Trace extraction.** There is an explicit decoding map `D` from mutation words (with a final relabelling)
  to sequences of configurations such that, for every connecting path of length `L` from `B(C)` to a relabelling of
  `B_*`, `D` returns an undirected path from `C` to `C_*` in the configuration graph with at most `L / a`
  edges. In particular `D` of every shortest path contains the complete forward run of `C`, in order.
- **(iv) Memory equals counter storage.** There are explicit constants `a', b', c₀'` with
  `a'·S(C) ≤ σ(B_*, B(C)) ≤ b'·S(C) + c₀'`, and **one** compiled path attains both upper bounds of (ii) and (iv)
  simultaneously.
- **(v) Size.** An explicit formula for `N(M)`, polynomial in `m + s`; the entries of `B(C)` have bit length
  `O(S(C))` with explicit constants.
- **(vi) A checkable instance.** For the machine with counters `r_1, r_2` and the program
  `0: JZDEC(1, 1, 2)`, `1: INC(2, 0)`, `2: JZDEC(2, 2, 3)`, `3 = HALT`, write out `N`, the matrices `B_*` and
  `B(C)` for `C = (0, 2, 0)` explicitly (all entries), and the compiled mutation word with its final permutation,
  so that `μ_word(B(C)) = π·B_*` can be checked by a direct computation.

Improvements beyond this statement are welcome as long as the theorem above is fully proved: smaller `N(M)`,
a smaller ratio `b/a`, or an exact formula `d(B_*, B(C)) = κ·T(C) + κ₀`.

## 3. Proved tools you may use (as stated)

(T1)–(T3) and (T5) are machine-checked; (T4) is an exact identity checked by computer. You may cite them exactly
as stated.

**(T1) Row-gcd invariant.** For every vertex `i`, the gcd of the entries of row `i` is unchanged by every
mutation (mutation at `k ≠ i` adds to row `i` multiples of `b_{ik}`, which itself stays in row `i` up to sign;
mutation at `i` negates the row). So vertices with distinct row gcds can be identified after an unknown
relabelling.

**(T2) Kernel transport.** Let `v ∈ ℤ^N` and put `S_k(B, v) = Σ_j [b_{kj}]₊ v_j`. Transport across `μ_k`
replaces `v_k` by `S_k(B, v) − v_k` and keeps the other coordinates. If `(Bv)_k = 0` then
`Σ_j [b_{kj}]₊ v_j = Σ_j [−b_{kj}]₊ v_j`, and if `Bv = 0` on a set `A` of indices containing `k`, then
`μ_k(B)·v' = 0` on `A`. For `f ∉ A`, the entry `(Bv)_f` is unchanged by transport along any word in letters of
`A` (charge conservation).

**(T3) Normalization (Tang, Lemma 4.1).** Let `A` be a set of indices, `B` skew-symmetric with `b_{ij}` even for
`i, j ∈ A`, `v ≥ 0`, `v_i = 0` for `i ∉ A`, and `(Bv)_i = 0` for `i ∈ A`. Call a step at `k ∈ A`
*nondecreasing* if `2v_k ≤ S_k(B, v)` at the current state. Suppose that at the start every `k ∈ A` is
nondecreasing. Then for every word `w` in letters of `A` there is a word `w'` with `|w'| ≤ |w|`, all of whose steps
are nondecreasing, ending at the same pair (matrix, transported vector) as `w`. (Proof: a first decreasing step
cancels against an earlier letter, shortening the word by two; this is also why `|w'| ≤ |w|`.) If moreover `v_i > 0` for `i ∈ A` and every
`k ∈ A` is strictly increasing at the start (`2v_k < S_k`), then `w'` can be chosen strictly increasing at every
step. Along a nondecreasing path every coordinate of the transported vector is nondecreasing.

**(T4) Opposite-column pairs.** Let `E` be skew-symmetric and build a principal block with two vertices
`i_0, i_1` per index `i` and entries `P_{i_α, j_β} = (−1)^{α+β} E_{ij}`. Write the row of an outside vertex on
the pair as `q_{i,0} = x_i + y_i`, `q_{i,1} = x_i − y_i`. Mutating at both vertices of pair `i` and exchanging
their labels gives `x_i' = −x_i`, `y_i' = y_i`, `x_j' = x_j + |E_{ij}| x_i`, and
`y_j' = y_j + E_{ij} Φ(x_i, y_i)` with `Φ(x, y) = (|x+y| − |x−y|)/2 = sgn(x) sgn(y) min(|x|, |y|)`. So the
average channel `x` evolves linearly and the difference channel `y` carries a saturating nonlinearity.
(Re-derive this from the mutation formula before relying on it.)

**(T5) Group-word route (for comparison).** For a finite group presentation there are explicit quivers `B_*`,
`B(w)` (Tang's construction) with `B_* ~ B(w) ⟺ w = 1` and in which every connecting path of length `L` yields a
product of at most `L/4` reflections representing `w`. Applied to a Collatz group this gives
`d(B_*, B(n)) ≥ 8·T(n) − 4` (stopping time) but only `d ≤ C·S(n)²`, so the group route does not give
distance `Θ(time)`. A direct machine simulation is needed for (ii).

## 4. Known barriers (each has a written proof)

- **Lipschitz obstruction.** A fixed mutation word acts on the rows of the remaining vertices as a piecewise linear
  Lipschitz map. It cannot apply an unbounded update conditioned on a coordinate that is bounded, so a zero test
  must read the counter itself (e.g. through the saturation of `Φ`), not a bounded flag.
- **Linear average channel.** In opposite-column architectures the averages evolve linearly and independently of
  the differences, however columns are re-paired. Nonlinear gates therefore cannot be chained by copying through
  the average channel.
- **Bounded averages.** With bounded average coordinates every gate moves difference coordinates by `O(1)`.
- **Parity.** With all-even weights, two instructions cannot each disable the other by zeroing a reflection
  coordinate (gcd parity), so "instruction enabled iff a coordinate is nonzero" fails as a control mechanism.
- **Arbitrary paths.** A competing path may interleave partial blocks of different instructions, mutate
  controller and data vertices in unintended orders, wander through matrices outside the intended family, and
  relabel at the end. The only free rewrites are cancellation (`μ_k μ_k = id`) and commutation
  (`μ_i μ_j = μ_j μ_i` when `b_{ij} = 0`). The lower bounds (ii)–(iv) must hold against all such paths. In
  general mutation equivalence is undecidable and the distance is not bounded by any computable function of the
  target, so the lower bound must use the structure of the construction.

## 5. A previous attempt (NOT established)

An earlier sketch proposed, without a complete proof:
- a network on `16m + 1` vertices realizing `r_j ← r_j + ε C_{ij} sgn(r_i)` (`C_{ij} ∈ {−1, 0, 1}`, global clock
  bit `ε ← −ε`) in 16 mutations, using (T4);
- a zero test in 32 mutations on 49 vertices, using `Φ(2, y) = 2 sgn(y)` for `y ∈ 16ℤ`;
- guarded instructions built from at most 18 such "sign-shears", with a per-instruction cycle of phase bits whose
  legality conditions are stored as polynomial markers, and a control row that forbids incomplete blocks;
- all vertices made mutable with distinct prime row gcds (T1), a mirrored copy, and freezing triangles;
- an "extraction" argument: by (T3), pair extraction and the control row, every successful path decomposes into
  complete guarded instructions without becoming longer, hence into a configuration-graph path.

The extraction argument was never written out in full and the controller was enormous (hundreds to tens of
thousands of vertices for small machines). Treat all of this as unproved.

## 6. Answer format

1. The precise construction: `N(M)`, every block of `B(C)` by explicit formulas in `M` and `C`.
2. Proofs of (i)–(v), with every lemma stated and proved. The lower-bound/extraction argument in full.
3. The explicit instance (vi).
4. A list of all constants with their values.
