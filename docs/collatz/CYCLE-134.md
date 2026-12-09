# A 134-vertex quiver pair for nontrivial Collatz cycles

Lean proves `CollatzCycle.collatzCycle_iff_mutEquiv134`. The two explicit matrices
`cycleSource134` and `cycleTarget134` are mutation equivalent, up to relabelling, iff
there is a positive Collatz cycle other than `{1, 2, 4}`. Each matrix has 134 vertices,
down from 9,868 for the pair compiled from the 16-state machine. See
[Compact.lean](../../lean/QuiverMutation/CollatzCycle/Compact.lean).

## The six affine rules

A configuration is an integer triple `(m, x, h)` for a candidate, a current value,
and a clock. Take the undirected graph given by the following rules, with all parameters
ranging over the integers.

| Rule | Source | Destination | Rank |
|---|---|---|---:|
| Enumerate an even offset | `(a+3, a+3, 1)` | `(2a+3, 2a+3, 1)` | 1 |
| Enumerate an odd offset | `(a+3, a+3, 1)` | `(2a+4, 2a+4, 1)` | 1 |
| Even shortcut step | `(m, 2x, 2h)` | `(m, x, h)` | 3 |
| Odd shortcut step | `(m, 2x+1, h)` | `(m, 3x+2, 2h)` | 3 |
| Shift an even clock on the diagonal | `(m, m, 2h)` | `(m, m, 2h+2)` | 2 |
| Shift the candidate at clock zero | `(m, m, 0)` | `(m+1, m+1, 0)` | 1 |

The enumeration rules reach `(m, m, 1)` for every `m ≥ 3` from `(3, 3, 1)`.
Given a nontrivial cycle, choose its minimum `m`, which is odd since an even value
would halve. The simulated orbit satisfies `x ≤ m h`, with strict inequality after
the first step. An odd step gives `T(x) < 2x` for odd `x ≥ 3`.
An even step halves both sides and its clock is divisible by two. Indeed `h` is a
power of two, and `h = 1` together with `m ≤ x ≤ m h` would force `x = m`, which
is odd. Returning to `m` gives `h > 1`, hence even. The last two rules take the
configuration to `(0, 0, 0)`.

For the converse, use the exponent of `h` while traversing simulation edges.
A forward odd step adds one and a forward even step subtracts one. Any two
configurations connected by simulation edges have a common forward iterate under
this update on the value and exponent. If simulation edges connect a seed `(m, m, 1)`
to `(m, m, 2^e)` with `e > 0`, two iterates of the shortcut orbit from `m` coincide in value with
different accumulated exponents. This requires a periodic segment with nonzero
weight. The ordinary `1 ↔ 2` cycle has total weight zero. Enumeration preserves
`m ≥ 3` in both directions, and the simulation preserves `m`. Consequently in the
absence of a nontrivial positive cycle the component of the start cannot enter
the even-clock diagonal on which the last two rules operate. See
[ClockGraph.lean](../../lean/QuiverMutation/CollatzCycle/ClockGraph.lean).

## From the graph to 134 vertices

Use three commuting translations and a free label at each point of `ℤ³`. A
rank-`r` rule gives an HNN stable letter. Its conjugations on `r` basis translations
and the label at the affine offset give `r + 1` relators. A final letter commutes
with each rule letter and with the goal label. The query is its commutator with
the start label. The HNN tower goodness theorem ensures the query word is trivial
exactly when the start reaches the goal. The resulting presentation has
`3 + (3 + 3 + 5 + 5 + 4 + 3) + 1 = 27` relators on eleven generators. See
[AffineReach.lean](../../lean/QuiverMutation/WordProblem/AffineReach.lean).

The two-row norm construction takes six fixed normals plus one per relator and
four vertices per normal plus two. The compact pair therefore has
`4 * (27 + 6) + 2 = 134` vertices. Lean checks the window certificate for the norm
construction in [CompactCert.lean](../../lean/QuiverMutation/CollatzCycle/CompactCert.lean).

## Build and export

Run from the repository's `lean/` directory.

```sh
lake build QuiverMutation.CollatzCycle.CheckAxioms
lake env lean --run QuiverMutation/Exec/ExportCycle134.lean --source > cycle-source.json
lake env lean --run QuiverMutation/Exec/ExportCycle134.lean --target > cycle-target.json
```

Each export is a JSON array of rows with exact integer entries, with row and column
indices `0 … 133`. The exporter proves equality with the two matrices used in the
mutation-equivalence theorem using cached word products. See
[ExportCycle134.lean](../../lean/QuiverMutation/Exec/ExportCycle134.lean).

## Smaller weights on 134 vertices

The exported matrices have the following maximum decimal digit counts, ignoring signs.

| Matrix | Original | Smaller weights | Smaller JSON size |
|---|---:|---:|---:|
| Source | 23,734 | 3,771 | 14.1 MB |
| Target | 40,581 | 3,777 | 15.0 MB |

In the centered presentation the coordinates are `(m - 3, x - m, h - 1)`.
The start is the origin and the goal is one clock unit away, corresponding to
`(3, 3, 0)` in the original graph. Shifting each rule's parameter origin also
shortens the relators. The query goes from 32 letters to 4, and the longest
of the 27 relators goes from 36 letters to 10. See
[Centered.lean](../../lean/QuiverMutation/CollatzCycle/Centered.lean).

The certificate length drops from 222 to 186 syllables. The matrix representation
uses the opposite elementary shears `T = [[1, 0], [4, 1]]` and
`U = [[1, -4], [0, 1]]`, with `T` and `T⁻²U` as the free generators. The
ping-pong proof establishes faithfulness in `Γ(4)`. The basis change is
invertible, and the two-row construction works with this representation. See
[Sanov.lean](../../lean/QuiverMutation/Tang/Sanov.lean) and the
[cycle equivalence](../../lean/QuiverMutation/CollatzCycle/SmallWeights.lean).

```sh
lake env lean --run QuiverMutation/Exec/ExportCycle134.lean --source --small-weights > cycle-source-small-weights.json
lake env lean --run QuiverMutation/Exec/ExportCycle134.lean --target --small-weights > cycle-target-small-weights.json
```

The [maximal-minor bound](WEIGHT-BOUNDS.md) gives a lower bound on the weights of every
representative of these two mutation classes.
