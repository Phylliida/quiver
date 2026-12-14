# `winding_order` finds an order of Λ(B) whenever Λ(B) ≠ ∅ (DYAD3)

Target (Lean `WindingOK`, `DyadicDecide/Complete.lean`): for skew connected `B` on `n = m+1` vertices and
`o ∈ Λ(B)`, `Wind.windingOrder B = some o0` with `o0 ∈ Λ(B)`. Code: `DyadicDecide/Winding.lean` (transcription of
`winding_order`, `chordless_cycle_basis` in `src-zip/mutation_acyclic.py`). Every claim below is checked against
the exact code path (fuel, `none` branches, rounding). Notation: `E = edgesL` (pairs `a<b`, `B a b ≠ 0`,
lexicographic, nodup), `C = colL` (non-tree arrows), `k = |C|`; a *list cycle* is a nodup list `c` of length
`≥ 3` whose cyclic steps `(c_i, c_{i+1 mod L})` are all joined.

## 0. BFS (`bfs`, `depthF`)
Invariants of `bfsLoop` (state: `seen`, `par`, `queue`, `order`):
`order` nodup, head `0`, `set(order) = seen`; `queue` is a suffix `order.drop t`; `par 0 = none`, `par v = none`
for `v ∉ seen`; for `v ∈ seen, v ≠ 0`: `par v = some p`, `B p v ≠ 0`, `p` before `v` in `order`; every neighbour
of a vertex in `order.take t` (popped) is seen. Each round pops one vertex, `|order| ≤ n`, fuel `n` ⇒ the queue is
empty at the end ⇒ seen is closed under adjacency ⇒ (connected) every vertex is seen.
`depthF` folds `d[v] := d[par v] + 1` over `order.tail` (nodup, parents earlier) ⇒
**(T)** `par v = none ↔ v = 0`, `depthF 0 = 0`, and `par v = some p ⇒ B p v ≠ 0 ∧ depthF v = depthF p + 1`.

## 1. Fundamental cycles (`treePath`, `fam0`)
`treePathLoop` keeps reversed ancestor chains `ra = [x, …, a]`, `rb = [y, …, b]` (each element's `par` is its
predecessor). Invariants: (J_A) every `z ∈ ra.tail` has `depth z ≥ depth y`; (J_B) every `z ∈ rb.tail` has
`depth z > depth x`; (K) `z ∈ ra ∧ z ∈ rb ⇒ z = x ∧ z = y`. Climbing `x` (when `depth y ≤ depth x`, `x ≠ y`):
`x ≠ 0` (else `depth y = 0 ⇒ y = 0 = x`), new head `par x` is not in `rb.tail` (by J_B, depth) and J_A, J_B, K
persist; symmetric for `y`. By K, `|ra| + |rb| ≤ n + 1`, so the loop stops (heads equal) within `n − 1 < 2n`
steps. Result `P = ra.reverse ++ rb.tail` = `[a, …, lca, …, b]` is nodup with tree steps. For a non-tree edge
`(a, b)` (`a < b`): `P` is a list cycle (closing step `b — a` joined; `|P| ≥ 3` since `|P| = 2` would make
`{a,b}` a tree edge), all of whose steps are tree edges except the closing one.

## 2. GF(2) vectors and `independent`
`bits r j = [testBit r j] ∈ ZMod 2`; `bits (r ^^^ s) = bits r + bits s`; `bits (vecC c) = Σ_steps e_{edgeIdx}`.
`indepLoop` invariant: pivots `(p, q)` with `log2 q = p`, strictly decreasing `p`, `span(bits q) =
span(bits of processed)`, processed independent. `reduceBy` adds an element of the span and clears all pivot bits;
an element of the pivot span with no pivot bits is `0` (leading-bit triangularity). Hence
**`independent l = true ↔ LinearIndependent (ZMod 2) (bits ∘ l)`**.

## 3. Splitting (`splitLoop`, `chordlessBasis`)
`findChordP c = some (i, j)` ⇒ `i + 2 ≤ j < L`, `(i, j) ≠ (0, L−1)`, `B c_i c_j ≠ 0`; `= none` ⇒ the list cycle is
chordless (`IsChordlessCycle` for `i ↦ c_i`). `h1 = c[i..j]`, `h2 = c[j..] ++ c[..i]` are list cycles of lengths
`j−i+1, L−j+i+1 ∈ [3, L−1]`, and `bits(vec c) = bits(vec h1) + bits(vec h2)` (the chord cancels: for every
antisymmetric `f` with values in a group, `cycSum f c = cycSum f h1 + cycSum f h2`; GF(2) is antisymmetric).
Invariant of the outer fold (after indices `< t`): same length as `fam0`; all members list cycles; members `< t`
have `findChordP = none`; `vecs = fam.map vecC`; `independent vecs = true`. Step: if `independent v1` (v1 = vecs
with `vec h1` at `idx`) keep it; else `v1` dependent, and if the `h2` family were dependent too then `bits(vec h1),
bits(vec h2) ∈ span(others)` ⇒ `bits(vec c) ∈ span(others)`, contradicting independence. Fuel `m+1`: lengths
`≤ m+1`, decrease by `≥ 1` per split, `findChordP = none` at length 3 ⇒ at most `m−2` splits.
Initial independence: the non-tree part of `bits(vec fam0_i)` is the unit vector of the `i`-th non-tree edge.

## 4. The matrix is invertible over ℚ (odd determinant)
`|fam| = #non-tree edges of E = k` (`(a,b) ↦` its arrow is a bijection onto `C`). Row of a family cycle:
`A_{i,c} = Σ_steps ([step = C_c] − [step = rev C_c]) ∈ ℤ`; `A_{i,c} mod 2 = bits(vec fam_i)(edgeIdx C_c)`.
**Tree lemma**: if `X = Σ a_i bits(vec fam_i)` vanishes on all non-tree edges then `X = 0`: each `bits(vec c)` has
even degree at every vertex (each occurrence of `v` in the closed walk meets two steps), so does `X`; if `X ≠ 0`
its support consists of tree edges `{v, par v}`; the one with deepest `v` makes `deg_X(v) = 1` (other tree edges at
`v` go to children, deeper), contradiction. Hence the restricted rows (= rows of `A mod 2`) are GF(2)-independent,
`det(A mod 2) ≠ 0`, `det A` is odd, `A` is injective over ℚ.

## 5. The solution is the tree-normalized wrap cochain
Let `η = η_o` (`eta B o`), `h v = h (par v) + η(par v, v)` (recursion on `depthF`, by (T)), `κ u v = η u v + h u −
h v`: antisymmetric, `κ = 0` on tree pairs, `period κ = period η = wind o = target` on chordless cycles (`o ∈ Λ`).
For each family cycle (chordless): `Σ_c A_{i,c} κ(C_c) = Σ_steps κ = target` (tree steps contribute `κ = 0`;
a step against an arrow `(b,a) ∈ C` contributes `−κ(b,a) = κ(a,b)`). So `x* = κ|_C` solves `A x = t`.

## 6. Gauss–Jordan (`gaussJordan`)
State `M i j = rows[i][j]` (`k` rows of length `k+1`). Invariants after columns `< c`: the solution set
`{x | ∀ i<k, Σ_{j<k} M_ij x_j = M_ik}` equals that of `(A | t)` (swap, scaling by the nonzero pivot, elimination
preserve it); `M_ij = δ_ij` for `j < c`. If no pivot `i ≥ c` with `M_ic ≠ 0`: `y = e_c − Σ_{j<c} M_jc e_j` has
`My = 0`, so `x* + y` is a second solution of `A x = t`, `A y = 0`, `y ≠ 0`: contradicts §4. At the end `M = (I | x̂)`
and `x̂ = x*` (uniqueness). So `kc = κ|_C`, all integers: `den = 1`, `num = κ`.

## 7. Bellman–Ford (`bfLoop`, `n+1` rounds, `None` iff round `n` changes)
Feasible `Z` exists (`windingorder_complete`, `N = n+1`: `1 ≤ Z_v − Z_u + Nκ_uv ≤ N−1`). Walks = chains of
constraints; `weight(walk a⇝v) ≥ Z_v − Z_a`, so closed walks weigh `≥ 0` and every walk ending at `v` can be
shortened to `≤ n−1` steps without increasing weight (pigeonhole on `n+1` visited vertices). Every value of `Y` is
the weight of a walk (init `0` = empty walk); after `r` passes `Y_r(v) ≤` weight of every walk to `v` with `≤ r`
steps (in-place passes are at least as fast as Jacobi). Hence `Y_n = Y_{n−1}`: pass `n` (`it = n−1`) changes
nothing (values only decrease within a pass), `bfLoop` returns `some Y` before `it = n`, and a pass without change
means `Y` satisfies every constraint.

## 8. Conclusion
`Y` satisfies `1 ≤ Y_v − Y_u + Nκ_uv ≤ N−1` on all arrows, `Sel.sortBy (Y · % N)` puts smaller residues first
(`Sel.opos_sortBy_lt`), so `Sel.windingorder_sound_of` (with `κ`) gives `InLambda B o0`.

**Gaps found against the code:** none so far (fuel bounds: BFS `n`, `treePath` `2n`, split `m+1`, BF `n+1` rounds
all suffice; `None` branches unreachable; `KeyError` impossible since all steps are edges).

## Lean map (all in `lean/QuiverMutation/DyadicDecide/`, axioms: propext, Classical.choice, Quot.sound)
| § | file | main results |
|---|------|--------------|
| 0 | `WindingBFS.lean` | `bfs_spec`, `depth_spec` |
| 1 | `WindingTree.lean`, `WindingFam.lean` | `treePath_spec`; `fund_spec`, `fam0_finv` |
| 2 | `WindingGF2.lean` | `bitsOf_xor`, `independent_iff`, `LI_update` |
| 3 | `WindingCyc.lean`, `WindingBasis.lean` | `LCyc`, `csum_split`, `split_lcyc`, `chordless_of_findChordP`; `split_spec`, `splitLoop_spec`, `basis_spec` |
| 4 | `WindingEdges.lean`, `WindingRestrict.lean`, `WindingFam.lean`, `WindingMatrix.lean` | `card_nontree`; `degL_csum`, `tree_lemma`; `restricted_LI`; `coef_mod2`, `Amat_det_ne_zero`, `rows_inj` |
| 5 | `WindingOK.lean`, `WindingMatrix.lean` | `kapT` (`kapT_anti`, `kapT_tree'`, `kapT_period`); `row_eqs` |
| 6 | `WindingGJ.lean` | `gaussJordan_spec` |
| 7 | `WindingBF.lean` | `bfLoop_some` (walk shortening `Wk.shorten`, `iterP_stable`) |
| 8 | `WindingOK.lean` | `consL_feasible`, **`windingOK : WindingOK`**; `Main.lean`: **`decideDyadic_iff`** |

Exact sanity check (evidence only): `python3 -I docs/dyadic-descent/winding_check.py` (brute-force Λ(B) for random
connected quivers with n ≤ 6: 278 instances with Λ ≠ ∅ all return an order in Λ).
