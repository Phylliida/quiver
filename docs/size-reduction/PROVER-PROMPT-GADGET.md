# Prover prompt: is there a mutation "gadget" with fewer than 4 vertices?

This prompt is self-contained: every definition, the known example and the known negative results are below.

## 0. Why this matters

Tang's construction encodes the word problem of a group as mutation equivalence of two quivers, and so proves
that quiver mutation equivalence is undecidable. In that construction most of the quiver's vertices belong to
small *gadgets*. Each gadget lets one entry between two non-mutated ("frozen") vertices be shifted by a fixed
amount while everything else returns exactly to where it was.

Each gadget currently has **4** vertices. The quivers we build have about `32·m` gadget vertices out of about
`38·m` vertices in total, where `m` is a parameter of the input. So a 3-vertex gadget would shrink every quiver
by about 20%, and a 2-vertex gadget by about 40%.

## 1. Matrix mutation

A quiver without loops or 2-cycles is a skew-symmetric integer matrix `B` (`B_ji = −B_ij`). Write
`[x]₊ = max(x, 0)`. **Mutation at an index `k`** gives the matrix `μ_k(B)` with entries

* `μ_k(B)_ij = −B_ij` if `i = k` or `j = k`;
* `μ_k(B)_ij = B_ij + [B_ik]₊·[B_kj]₊ − [−B_ik]₊·[−B_kj]₊` otherwise.

`μ_k` is an involution: `μ_k(μ_k(B)) = B`. For a word `w = k₁k₂…k_L`, `μ_w(B) = μ_{k_L}(⋯μ_{k₂}(μ_{k₁}(B))⋯)`:
the letters are applied left to right. Mutation preserves skew-symmetry. It also preserves the property
"all entries even", because every correction term is a product of two even numbers.

## 2. Gadgets

A **gadget with `n` active vertices** consists of the following data.
* A set `A` of `n` *active* vertices and two *frozen* vertices `f, g`.
* A skew-symmetric integer matrix `G` indexed by `A ∪ {f, g}`, with `G_fg = 0`. Write
  `P = G|_{A×A}` for the active block and `q_f = G_{f,A}`, `q_g = G_{g,A}` for the frozen rows on `A`.
* A word `w` over the letters `A`, so frozen vertices are never mutated.

These must satisfy all of the following.

* **(G1) All entries of `G` are even.**
* **(G2) The word restores everything except one entry, which it shifts.** `μ_w(G)` agrees with `G` in every
  entry except `(f, g)` and `(g, f)`, and `μ_w(G)_fg = δ` for some `δ` with `|δ| ∈ {4, 8, 16}`.
  * `δ` is automatically a multiple of 4 under (G1).
  * It must divide 16, because the discrepancies the gadgets have to repair are multiples of 16.
* **(G3) The gadget is attached to both frozen vertices.** `q_f ≠ 0` and `q_g ≠ 0`, and the gcd of the entries
  of `q_f`, and of `q_g`, is 2 or 4.
* **(G4) Every active row is nonzero, with gcd at most 4.** For each `a ∈ A`, the row `G_{a, A∪{f,g}}` is
  nonzero and the gcd of its entries is at most 4.
* **(G5)** `n ≤ 5`.

**Facts that make (G2) well posed.**
* *Embedding.* In the big quiver, a gadget's active vertices are adjacent only to each other and to `f`
  and `g`. So mutating them changes only entries inside `A ∪ {f, g}`. For that reason the gadget can be studied
  as the small matrix `G` above.
* *Independence of `G_fg`.* Mutating at `k ∈ A` changes the entry `(f, g)` by
  `corr(G_fk, G_kg) := [G_fk]₊[G_kg]₊ − [−G_fk]₊[−G_kg]₊`. This does not involve `G_fg`. So if (G2) holds for
  `G_fg = 0`, it holds for every value of `G_fg`, with the same `δ`.
* *Both directions.* The reversed word shifts by `−δ`, since each `μ_k` is an involution. So one gadget can move
  `G_fg` up or down by `|δ|`.

## 3. The known 4-vertex gadget (Tang)

Take `A = {a0, a1, a2, a3}`. The active block `P` is an oriented 4-cycle with all weights 2, and the frozen rows are
`q_f = (2, −2, 2, −2)` and `q_g = (0, 2, −2, 0)`. The word is `w = a0 a2 a1 a3`, and it gives `δ = 8`. Here is
the full trace, with rows and columns ordered `a0 a1 a2 a3 f g`:

```
start                         after μ_a0                    after μ_a2
a0   0  2  0 -2 -2  0         a0   0 -2  0  2  2  0         a0   0 -2  0  2  2  0
a1  -2  0  2  0  2 -2         a1   2  0  2 -4 -2 -2         a1   2  0 -2  0 -2  2
a2   0 -2  0  2 -2  2         a2   0 -2  0  2 -2  2         a2   0  2  0 -2  2 -2
a3   2  0 -2  0  2  0         a3  -2  4 -2  0  2  0         a3  -2  0  2  0 -2  0
f    2 -2  2 -2  0  0         f   -2  2  2 -2  0  0         f   -2  2 -2  2  0  4
g    0  2 -2  0  0  0         g    0  2 -2  0  0  0         g    0 -2  2  0 -4  0

after μ_a1                    after μ_a3  (= start, except G_fg = 8)
a0   0  2 -4  2 -2  0         a0   0  2  0 -2 -2  0
a1  -2  0  2  0  2 -2         a1  -2  0  2  0  2 -2
a2   4 -2  0 -2  2  2         a2   0 -2  0  2 -2  2
a3  -2  0  2  0 -2  0         a3   2  0 -2  0  2  0
f    2 -2 -2  2  0  8         f    2 -2  2 -2  0  8
g    0  2 -2  0 -8  0         g    0  2 -2  0 -8  0
```

It satisfies (G1)–(G5).

## 4. What is already known

* **Exhaustive computer search found nothing smaller**, within these bounds:
  * `n = 2`: all active and frozen entries in `{0, ±2, ±4}`, all words of length ≤ 8;
  * `n = 3`: active entries in `{0, ±2, ±4}`, frozen entries in `{0, ±2}`, all words of length ≤ 6.

  The search only required (G1), the restoration part of (G2), and `q_f, q_g ≠ 0`. Words with immediate
  repetitions `…kk…` were skipped, since `μ_k μ_k = id`. This is evidence only, not a proof. Larger entries,
  longer words, or frozen entries `±4` for `n = 3` were not searched.
* **Backtracking words do nothing.** If `w` reduces to the empty word by repeatedly deleting adjacent equal
  letters `kk`, then `μ_w` is the identity on everything, so `δ = 0`. A gadget therefore needs a word that is
  reduced in this sense and still returns the active block `P` exactly: no relabelling of vertices is allowed.
  That is a non-backtracking closed walk in the labelled exchange graph of `P`.
* **Commuting moves.** If `P_ij = 0`, then `μ_i μ_j = μ_j μ_i`, but this commutation alone never produces a shift.
  Tang's word `a0 a2 a1 a3` uses such a commuting pair (`a0`, `a2`) as part of a longer genuine loop.
* **Frozen rows behave like tropical coefficients.** Restricted to `A`, the frozen rows change under `μ_k` by
  `q ↦ q'`, where `q'_k = −q_k` and `q'_j = q_j + [q_k]₊[P_kj]₊ − [−q_k]₊[−P_kj]₊` for `j ≠ k`. This is a
  piecewise-linear map. (G2) asks for a loop of the active block whose piecewise-linear action fixes both
  `q_f` and `q_g`, while the accumulated pairing

  `δ = Σ_t corr(q_f^{(t)}(k_t), −q_g^{(t)}(k_t))`

  is nonzero. Here `q^{(t)}` is the row before step `t` and `k_t` is the `t`-th letter.

## 5. The question

**Determine the minimum number `n` of active vertices of a gadget satisfying (G1)–(G5).** Since Tang's gadget
exists, the answer is 2, 3 or 4.

**Deliverables:**
* For every `n` you claim to be achievable: the explicit matrix `G`, the word `w`, the value `δ`, and the full
  trace of intermediate matrices as in §3, so the claim can be checked by hand. Check (G1)–(G5) explicitly.
* For every `n` you claim to be impossible: a complete proof covering all entries and all words, not only
  bounded ones. Precise lemmas are welcome, for example that rank-2 active blocks with `|P_12| ≥ 2` admit no
  restoring non-backtracking loop that fixes a nonzero frozen row.

**Things that do not count:**
* relaxing (G1);
* letting the gadget touch vertices outside `A ∪ {f, g}`;
* restoring the active block only up to a permutation of `A`;
* mutating `f` or `g`.
