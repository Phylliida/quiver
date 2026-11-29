# Plan: the pattern lemma in Lean (last hypothesis of `ug_strategy`)

Target file: `lean/QuiverMutation/UGPattern.lean` (imports `QuiverMutation.UGStrategy`).
Only the standard axioms are allowed (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `axiom`,
no `native_decide`.

## Target statements

```lean
namespace QuiverMutation.UGPattern
open UGStrategy UGCharge UGFinite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pattern_lemma {A : Matrix ι ι ℤ} (hA : GCM A) (P : Finset ι) (hP : ¬ PSDon A P) :
    ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, Witness A K v 231

/-- `ug_strategy` without the pattern hypothesis (d = 10, M = 231). -/
theorem ug_strategy_uncond ... -- same conclusion as `UGStrategy.ug_strategy` with d := 10, M := 231
```
Existing definitions:
* `UGFinite.Q A x y = ∑ i, ∑ j, x i * A i j * y j`.
* `UGFinite.GCM A`: `diag : A i i = 2`, `off : i ≠ j → A i j ≤ 0`, `symm`.
* `UGStrategy.PSDon A P := ∀ x, (∀ i ∉ P, x i = 0) → 0 ≤ Q A x x`.
* `UGCharge.Witness A K v M`: `pos : 1 ≤ v i` and `le : v i ≤ M` on `K`, and `col : ∑ i ∈ K, v i * A i j ≤ -1`
  for `j ∈ K`.

## Mathematical proof (classification-free)

Write `i ~ j` for `i ≠ j ∧ A i j ≠ 0` (adjacent) and call `−A i j` the weight.

**Reduction to minimal sets.** Given non-PSD `P`, choose `K ⊆ P` non-PSD of minimal cardinality, so every
`S ⊂ K` is PSD. It suffices to find a *pattern image* `S ⊆ K` (defined below): a witness on `S` makes `S`
non-PSD (take `x = v`: `Q = ∑_j v_j ∑_i v_i A_ij ≤ −∑ v_j < 0`), so by minimality `S = K`, and `S` has at most
10 nodes and a witness with entries ≤ 231.

**Patterns.** A pattern is `B : Matrix (Fin k) (Fin k) ℤ` (diagonal 2, off-diagonal ≤ 0) with
`v : Fin k → ℤ`, `1 ≤ v ≤ 231`, `∑_a v a * B a b ≤ −1` for all `b` (checked by `decide`). An *image* is an
injective `f : Fin k → ι` into `K` with `A (f a) (f b) ≤ B a b` for `a ≠ b`. **Transfer:** the witness
transfers to `S = image f` with `v' (f a) = v a`, since `∑_a v a * A (f a) (f b) ≤ ∑_a v a * B a b` (diagonal
equal, off-diagonal `≤` with `v ≥ 0`). So extra edges and heavier weights in `K` are harmless: patterns are
subgraphs, never required to be induced. The 17 patterns, with verified vectors (data in `witvecs.json`, keys
in brackets; vertex order as in the json):
* `[pair3]` an edge of weight ≥ 3; `[A1t+pend]` an edge of weight 2 plus a vertex adjacent to one end;
* `[C3+pend]`…`[C8+pend]` a `g`-cycle (`g = 3..8`) plus a vertex adjacent to one cycle vertex;
* `[K15]` a star with 5 leaves; `[K14+leafpend]` a star with 4 leaves plus a vertex adjacent to one leaf;
* `[T(1, 2, 6)]`, `[T(1, 3, 4)]`, `[T(2, 2, 3)]` tripods (a centre with three paths of these lengths);
* `[Dt1+leaf]`…`[Dt4+leaf]` the tree `D̃`: a path `q_0 … q_d` (`d = 1..4`), two extra leaves at `q_0`, two at
  `q_d`, plus a vertex adjacent to one of the leaves.

**PSD tools.**
* (*u-lemma*) If `u : ι → ℤ` is positive on `K` and `∑_{j∈K} A i j * u j ≥ 0` for `i ∈ K`, then `PSDon A K`.
  Proof by the identity (over `ℝ`, sums over `K`, `x` supported on `K`):
  `xᵀAx = ∑_i (Au)_i x_i²/u_i − ½ ∑_{i,j} A_ij u_i u_j (x_i/u_i − x_j/u_j)²`. Diagonal terms of the second
  sum vanish, off-diagonal ones have `−A_ij ≥ 0`.
* (*split*) If `K = S ∪ T`, disjoint, both nonempty, no edges between them, then `K` is PSD (each of `S, T`
  is a proper subset, hence PSD, and `Q_K(x) = Q_S(x|S) + Q_T(x|T)`). **Closure form:** if `∅ ≠ S ⊆ K` and no
  vertex of `K \ S` is adjacent to a vertex of `S`, then `S = K`.

**Case analysis** (`K` minimal non-PSD, assume no pattern image in `K`, derive a contradiction):
1. All weights ≤ 2 (else `pair3`).
2. No weight-2 edge `{a,b}`: if `{a,b} ≠ K`, closure gives `c ∈ K` adjacent to `a` or `b` → `A1t+pend`. If
   `K = {a,b}`: `Q = 2(x−y)² ≥ 0`, contradiction. Now all weights are 0 or 1 on `K`.
3. Degree `deg v = #{w ∈ K : w ~ v}`. `deg ≥ 5` → `K15`.
4. `deg c = 4` with neighbours `l1..l4`: two adjacent leaves give a triangle plus pendant → `C3+pend`; a vertex
   `x ∉ star` adjacent to a leaf → `K14+leafpend` (`x ≁ c` as `deg c = 4`). Otherwise closure: `K = star`, and
   `u = (2; 1,1,1,1)` has `Au = 0`, PSD, contradiction. Now all `deg ≤ 3`.
5. **Cycles.** A cycle is a list `c` with `Nodup`, `IsChain (~)`, length `g ≥ 3`, `getLast ~ head`.
   *Lemma (cycle + pendant):* a cycle in `K` and a vertex `x ∈ K` not on it, adjacent to a cycle vertex, give
   a pattern image: `C_g+pend` if `g ≤ 8`, else `T(1,2,6)` with centre the attachment `c_0` and arms `(x)`,
   `(c_1, c_2)`, `(c_{−1}, …, c_{−6})`, distinct because `g ≥ 9`. Rotate the list so the attachment is at
   index 0. Chords are allowed in both patterns.
   *Consequence:* if `K` contains a cycle, then either closure gives a pendant (pattern), or `K = V(c)`. In
   the latter case, if some vertex has degree ≥ 3 it has a chord `c_0 ~ c_j`, `2 ≤ j ≤ g−2` (after rotation).
   Then `c_0 … c_j` is a shorter cycle and `c_{j+1}` is a pendant to it, a pattern. Otherwise all degrees are
   ≤ 2 and `u = 1` gives `(Au)_v = 2 − deg v ≥ 0`, PSD, contradiction. Hence **`K` has no cycle**.
6. If all degrees are ≤ 2, `u = 1` gives PSD, contradiction. So there is a branch vertex `b` (`deg b = 3`).
7. **Rays.** For a neighbour `n` of `b`, a ray is a path (list, `Nodup`, `IsChain (~)`)
   `b = w_0, n = w_1, …, w_a` in which every interior `w_k` (`1 ≤ k < a`) has degree exactly 2. Take one of
   maximal length `a`; the length is bounded by `|K|`, so use `Nat.findGreatest`. The tip `w_a` cannot have
   degree 2: its other neighbour is either off the ray (then extend, contradicting maximality) or on it (a
   cycle, contradicting 5). So the tip is a leaf (`deg 1`, its only neighbour is `w_{a−1}`) or a branch vertex.
8. **Two branch vertices.** Suppose the ray `b = q_0, …, q_d` through `n_1` ends at a branch vertex `q_d`.
   Interior vertices have exactly the neighbours `q_{k±1}`. Let `x1, x2` be the other neighbours of `b`, and
   `y1, y2` those of `q_d` (other than `q_{d−1}`). These are distinct and off the path: any coincidence gives a
   cycle, or contradicts degree 2 of an interior vertex. Let `S` be the path together with `x1, x2, y1, y2`
   (the `D̃` set). If some `x_i` or `y_j` has a neighbour other than its attachment, then either that neighbour
   is in `S` (a cycle, contradiction) or it is not (a pendant `z`). With a pendant at, say, `x1` (the `y` side
   follows by reversing the path): `d ≤ 4` gives `Dt_d+leaf`; `d ≥ 5` gives `T(1,2,6)` with centre `q_0` and
   arms `(x2)`, `(x1, z)`, `(q_1, …, q_6)`, using `y1` in place of `q_6` when `d = 5`. Otherwise every
   neighbour set is known, closure gives `K = S`, and `u = 1` on `x1, x2, y1, y2` and `u = 2` on the path gives
   `Au = 0`, PSD, contradiction.
9. **One branch vertex.** All three rays from `b` (through `n_1, n_2, n_3`) end at leaves.
   * Disjointness: every vertex of a ray other than `b` has all its neighbours on that ray. If rays `i, j`
     meet, take the first vertex `w^j_l` (`l ≥ 1`) of ray `j` lying on ray `i` minus `b`. If `l = 1`, its
     neighbour `b` forces it to be `w^i_1`, so `n_i = n_j`. If `l ≥ 2`, its predecessor `w^j_{l−1}` is adjacent
     to it but off ray `i`.
   * Closure: `K = {b} ∪ rays`.
   * With lengths sorted `a1 ≤ a2 ≤ a3`: if `a1 ≥ 2, a3 ≥ 3` take `T(2,2,3)`; if `a2 ≥ 3, a3 ≥ 4` take
     `T(1,3,4)`; if `a2 = 2, a3 ≥ 6` take `T(1,2,6)`. Otherwise the shape is PSD by the u-lemma, with `u`
     listed from `b` outwards along each arm:
     * `(1,1,c)`: `b = 2`, short arms `1`, long arm all `2`;
     * `(1,2,c≤5)`: `b = 6`, arms `(3)`, `(4,2)`, long arm `6−k` at position `k`;
     * `(1,3,3)`: `b = 4`, arms `(2)`, `(3,2,1)`, `(3,2,1)`;
     * `(2,2,2)`: `b = 3`, arms `(2,1)` three times.

     All interior and tip checks of `(Au)_v ≥ 0` are local, using the known neighbour sets.

## Lean design hints
* Represent paths and cycles as `List ι` (`List.Nodup`, `List.IsChain`), and patterns via explicit
  `f : Fin k → ι` built from list entries, e.g. `![x, c[0], c[1], …]`.
* Pattern witnesses: one `def` per pattern for `B` and `v`, plus a `decide` lemma for the column inequalities.
  For `Dt_d`, do the cases `d = 1..4` separately.
* Keep the minimal-`K` hypotheses as a structure: `K` non-PSD, `∀ S ⊂ K, PSDon A S`, and
  `NoPat : ¬ ∃ pattern image in K`. Prove each step as a lemma ending in `False`.
* Symmetric cases (`x` versus `y` side; which leaf of a star) should go through one lemma applied twice, not
  through copied proofs.
