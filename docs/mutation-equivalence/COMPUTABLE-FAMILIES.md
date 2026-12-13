# On which families is mutation equivalence decidable?

Write `B ~ C` for ordinary Fomin–Zelevinsky mutation equivalence of finite integral
skew matrices, up to relabelling, and `[B]` for the full class. **Paths can leave the
input family.** Put `H(B) = max |b_ij|` (zero on an empty matrix).

There are three different questions:

* **Two-sided:** decide `~` on `S × S`, given two members of `S`.
* **One-sided:** decide `~` on `S × All`, given a member of `S` and an arbitrary target.
* **Pointwise:** for a fixed `B`, is `[B]` recursive? There is no uniformity requirement in `B`.

We use decidable input families unless otherwise specified. For such a family an algorithm
only required to halt on the promise can be made total by checking membership first.

## 1. Largest vs maximal; an exact criterion

For the two-sided question **there is not even an inclusion-maximal decidable family**.
If `S` works and `b` is outside it, either `[b]` misses `S`, or fix one `s ∈ [b] ∩ S`.
In the former case all cross comparisons are false, in the latter substitute `s` for `b`.
This is an existence proof, not an algorithm to decide which extension to use. The
extension `S ∪ {b}` is still decidable. The argument works up to isomorphism too, by
adjoining the finite relabelling orbit. The whole set does not work, by Tang
(`docs/papers/tang-2611.00158v2/` and `Tang/Main.lean`). Even at
exactly 38 vertices it does not work. Without a decidable-domain requirement the same
argument applies to a two-sided promise (detect the new point by equality).

For **decidable mutation-saturated** domains the two-sided and one-sided questions agree:
reject a target outside the domain. In this convention the singleton argument does *not*
apply. The only possible largest domain is

`D = {B : [B] is recursive}`.

Every decidable one-sided domain lies inside `D`. Every `B ∈ D` belongs to a decidable
saturated one-sided domain, namely `[B]`. If a proposed domain misses such a `B`, add its
whole class. Thus there is a maximal domain iff `D` is decidable **and** membership in
these classes is uniform there; in this case `D` is largest. A nonrecursive class alone
does not settle either of those two conditions. With no requirement of deciding the
one-sided domain, only the uniformity condition (in the chosen promise model) remains.

**Distance/height criterion.** For a decidable domain of pairs `P` (e.g. `S × S`,
`S × All`, `{B} × All`), the following are equivalent:

1. `~` restricted to `P` is decidable.
2. For some total computable `f`, every YES pair in `P` of combined encoding length at
   most `s` admits a path of length at most `f(s)`.
3. The same with the *peak* `H` along some path in place of length.
4. Non-equivalence in `P` is computably enumerable (c.e.).

Indeed, enumerate words and permutations for YES. With a decider, examine all the
finitely many inputs up to size `s` and find one path for each YES; take maxima (default
zero). Conversely bounded search works in (2), and in (3) use the finite graph of
matrices inside the box, with at most `(2f(s)+1)^(n(n-1)/2)` labelled states of order `n`.
Dovetail the two enumerations for (4). See also `KDesc/BusyBeaver.lean`. This is an iff,
not an effective procedure for deciding which families satisfy the criterion.
In fact the *exact* maximum shortest YES distance at each size (with default zero)
has the same Turing degree as the restricted relation: the first implication works
relative to a decision oracle, and any upper bound can serve as oracle in (2). The
same holds for the exact maximum of the minimum possible peaks, by searching boxes
of increasing height for the YES inputs identified by the oracle.

In particular `D` is **at most Σ⁰₃**: there exists an index enumerating the complement of
`[B]` (disjointness is Π⁰₁ and coverage Π⁰₂). The same upper bound holds for indices of
decidable restrictions. Section 3 gives a matching lower bound for the **two-sided family
index problem**, not for `D`.

## 2. From one fixed source to word equality on 38 vertices

New Lean theorems (relative to `lean/QuiverMutation/`):

* `NormRoute/PairN3.lean`: `NormRoute.PairN3.frameWord_iff`, `NormRoute.tgtN3_pair_iff`.
* `Ren/Pair38.lean`: `NormRoute.universal_pairs38`.

The last theorem gives a **single** universal two-generator three-relator group `G` and a
primitive recursive map `F` on words in its two generators to skew matrices of order 38,
with

`F(u) ~ F(v)  iff  u = v in G`.

For **each** `u`, `[F(u)]` is c.e.-complete under many-one reductions. Ren's presentation
is existential, not a list of three short explicit words. The result needs no uniform
algorithm for finding embeddings into `G`: each fixed finite tuple of generator images
can be hard-coded. Use `lean/` and `lake build QuiverMutation.Ren.Pair38` to check the
files. The consequences below are mathematical arguments, not all formalized.

### Why comparing two targets needs a proof

A reduction of `u = 1` to `B₀ ~ F(u)` says nothing by itself about comparing two NO
outputs. Here is how the two-row norm construction gives the stronger statement.

* In the notation of `NormRoute/QuiverN3.lean`, let `Q(a)` denote the frame quiver for
  any word `a` in `T,G` (the two free letters, not the universal group's generators).
  `F(u) = Q(z(u))`, where `z(u) = [x, φ(u)]` for a fixed `x` and a homomorphism `φ` into
  this free group. Write `N = NsubJ (TLN rels ξ)` for the normal subgroup of the norm
  construction. The existing `normThm` says `z(u) ∈ N` iff `u = 1` in the presentation.
* The new `frameWord_iff` says `Q(a) ~ Q(b)` iff `b a⁻¹ ∈ N`, provided the two words have
  equal `T`-exponent. This includes pairs of commutators. The original unit-entry proof
  of data-vertex identification need not apply: the first frame is no longer the standard
  one. For a primitive column `(c,d)` of the new basis, two normal evaluations are `c`
  and `−7c+16d` (`vN0`, `vN2`). Thus any odd common divisor of both scaled evaluations
  divides the scale. This still pins the data vertices by their row gcds. Self-freezing
  and the SC2 row extraction apply. Since the row action is linear and left multiplication
  by `ρ(a)` preserves the first-column plane, change basis by its inverse. The two-row
  lemma then applies to `ρ(b a⁻¹)` (the global minus sign is excluded mod 4). Conversely
  a reflection product for `b a⁻¹` acts by complete block moves on the initial frame.
* In any group `[x,B][x,A]⁻¹` is conjugate to `[x,A⁻¹B]` by `xAx⁻¹`. Hence the relative
  word test for `a = z(u), b = z(v)` reduces to `normThm` for `u⁻¹v`. For the universal
  group use the existing `ξRen` certificate. Here `m = 3+6 = 9` and `4m+2 = 38`.
* The word problem of `G` is c.e.-complete: embed a fixed finitely presented group with
  c.e.-complete word problem (`WordProblem.novikovBoone`) and substitute fixed words.
  For any fixed `u`, `w ↦ F(uw)` now proves hardness for `[F(u)]`.

### Geometry shared by the representatives (paper argument)

The output matrices `Q(a)` above are connected and all-even with the same support,
**the same labelled kernel**, rank 22 and corank 16. Indeed, there are 36 controls
(two controls at each of 18 sites) and two data vertices. The control matrix `P` is the
signed duplication of the invertible `18 × 18` matrix `EN` (`EN_inj`), so has rank 18.
Between distinct four-control blocks all entries are nonzero. The data rows `R` on the
controls have identical entries on the two controls of each site, so `RP = 0`. Before
fixed row scaling they are evaluations of a basis of the first-column plane by the
injective map `fRow`; changing `a` changes only this basis. Thus `R` has rank two and
constant row space. All its entries are nonzero: before scaling the evaluations are
`±1 mod 4`, since the group matrices and the normals are congruent to the identity
mod 4, and both initial first columns start with 1. The full matrix has blocks
`[P,−Rᵀ; R,0]`. Its kernel is `(ker P ∩ ker R) × {0}`: multiply the top equation by `R`
and use invertibility of `RRᵀ`. This proves the assertions. These are properties of the
*representatives*, not a claim that mutation preserves the labelled kernel or support.

## 3. Exactly how arbitrary can a computable restriction be? (paper consequences)

**Theorem.** Every c.e. equivalence relation `E` on the naturals is computably isomorphic
to the restriction of mutation equivalence to a decidable set of connected, all-even
38-vertex quivers. The representatives can be taken as above, all with c.e.-complete
*ambient* classes. One can even require a primitive recursive range test.

**Proof.** In the free group on `a,b`, put `b_i = a^i b a^(-i)` for `i ≥ 0`. These
freely generate their subgroup: after grouping adjacent equal indices into powers,
nonzero powers of `a` separate the nonzero powers of `b`. Form the finitely generated
recursively presented group

`L = ⟨a,b,t | b_i t b_i⁻¹ = b_j t b_j⁻¹ whenever i E j⟩`.

These conjugates are equal **only** for `E`-related indices. Indeed let `H` be the
subgroup of `F(a,b)` generated by `b_j⁻¹ b_i` for `i E j`. The map from the free
subgroup on the `b_i` to the free abelian group on `E`-classes taking `b_i` to the
basis element of its class kills `H` and separates any unrelated pair. Consequently
`b_i H = b_j H` iff `i E j`. In the semidirect product of the free abelian group on the
left cosets with `F(a,b)` acting by translation, send `a,b` to the two generators
of the acting group and `t` to the basis element at `H`. This satisfies the relations and
distinguishes the desired conjugates. No computability of the coset space is needed.

Higman's embedding theorem embeds `L` in a finitely presented group, which embeds in
`G`. Fix words for the images of `a,b,t`; let `u_i` be the resulting word for the `i`th
conjugate. Now `F(u_i) ~ F(u_j)` iff `i E j`. For uniform applications to a sequence of
c.e. equivalence relations use **one** such argument for their tagged disjoint sum.

For injectivity and a decidable range, one can pad *inside the frame family*. The word
`r = T⁻⁴ G⁻¹ T⁴ G` belongs to `N` by the `T⁴G` norm relator, has zero `T`-exponent and
has infinite order in the free group. Replace `Q(z(u_i))` by `Q(r^k z(u_i))`, equivalent
by `frameWord_iff`. Varying `k ≥ 0` gives distinct labelled matrices by faithfulness of
`repF2`, injectivity of `fRow` and the two independent columns. Given the previous
height `M` (initially zero), try `k = 0,…,(2M+1)^703`. More candidates than labelled
skew matrices in the box guarantee a new height strictly larger than `M`. This is
primitive recursion: finite substitutions, integer matrix products, bounded searches
and recursion in `i` with the preceding height. Decode by scanning at most `H(B)+1`
outputs; accept relabellings too by comparing finitely many permutations if desired.
Strictly increasing height keeps different indices nonisomorphic. This proves the theorem.

### Consequences

1. **All c.e. Turing degrees.** For a c.e. set `W`, use two labels `(n,0),(n,1)` per
   natural, with the only identifications between distinct labels being those pairs
   for which `n ∈ W`. The degree of the restricted equivalence problem is exactly that
   of `W`: compare the pair for the lower bound, and decode and use at most one query
   for the upper bound. Each half is a decidable family on which equivalence is just
   equality of indices. Their union can be c.e.-complete. Even the restricted classes
   have size at most two (one labelled representative per index).
2. **Sharp family index bound.** For primitive recursive predicates specifying families
   of 38-vertex quivers, the index set for which the two-sided restriction is recursive
   is **Σ⁰₃-complete** under many-one reductions. The upper bound is as in §1. For the
   lower bound use the single c.e. equivalence relation on `(e,n,b)`, `b ∈ {0,1}`, given
   by the preceding construction with `W = W_e`, and no identifications across `e`.
   The theorem gives a single primitive recursive, decodable list. Checking that the
   decoded first coordinate equals `e` is a uniform primitive recursive family test.
   Its two-sided problem is recursive iff `W_e` is recursive. The same result holds for
   indices of total computable characteristic functions (totality and Boolean outputs
   cost at most Π⁰₂). Thus an algorithmic test on arbitrary effectively described
   families is impossible, not merely a particular proposed test.
3. **Fixed family, varying relative class.** There is a single decidable family `S` for
   which `{B ∈ S : [B] ∩ S is recursive}` is Σ⁰₃-complete. Use labels `p_e` and `q_{e,n}`
   and generate the equivalence relation joining `p_e` to `q_{e,n}` for `n ∈ W_e`.
   The class of `p_e` inside the family codes exactly `W_e`. This is **not** a lower
   bound on `D`: the unrestricted class of every representative in this example is hard.
4. **Saturated promises.** For c.e. domains with halting only required on the promise,
   saturating a two-sided family does not change solvability. On the saturation, search
   for equivalent members of the original family, then compare them. Consequently the
   family lower bound persists for c.e. saturated promises. This does not make the
   saturation decidable or the search total off the promise.

For clarity, the computability-theory input to (2)–(3) is the standard Σ⁰₃-completeness
of `REC = {e : W_e is recursive}`. Here is a short justification. Cofiniteness of c.e.
sets is Σ⁰₃-complete: for `∃a ∀b ∃c R(e,a,b,c)` with recursive `R`, monitor for each
`a` the longest verified initial segment of `b` with witnesses found by stage `s`,
capped at `s`. Maintain distinct markers `i ≤ s`; move marker `i` to a fresh number
above `s` whenever some `a ≤ i` makes progress, and enumerate all unmarked numbers
up to `s`. If some `a` succeeds, only finitely many markers stabilize; otherwise each
stabilizes. Use globally fresh numbers so the complement consists of the stabilized
markers. To reduce cofiniteness to `REC`, make column `j` an initial segment of length
the `j`th currently missing natural, growing with the stages, and fill it completely
if `j` enters the halting set. Cofinite input leaves only finitely many possibly nonfull
columns, each a finite initial segment. Coinfinite input makes the halting set decidable
from the output: race entry of `j` against finding a missing element in column `j` with
the output oracle. The upper bound for `REC` is the complement-enumerator test.

## 4. A broad positive domain for arbitrary targets

* **Mutation-acyclic** components: the library gives polynomial-time recognition and
  equivalence up to a graph isomorphism oracle, also a lower reduction from GI
  (`Spec/Spec.lean`, `CompMA/CheckComp.lean`, `GIUp`). This includes infinite, wild
  classes. One must not infer that unlabelled equivalence is known to be in P.
* **Finite mutation classes**: exhaust the class. **At most three vertices**: also
  unrestricted, by the classical triangle reduction (or the first and third bullets).
  For a mutation-cyclic triangle the weights stay ≥ 2. A tie for largest gives a
  non-fork, and among such triples `(a,b,b)`, `a ≤ b`, a fixed Markov constant
  `a²+(2−a)b²` bounds `b` for `a ≥ 3` (the expression is ≤ `(3−a)a²`). For `a=2`,
  the two moves opposite a weight `b` preserve the triple and the third produces
  a fork if `b>2`; `(2,2,2)` stays put. Thus only finitely many non-forks in a class.
* **Finite forkless part**, as a promise, is enough: from any fork mutate at its
  point of return. Either exit to a non-fork, find the central edge (the other end
  is a fork pointing back), or strictly decrease arrow count. Indeed any other
  mutation gives a fork pointing back and strictly increases the count, by
  Warkentin's lemma (`FNPair/Fork.lean`). The point of return is unique: every
  oriented triangle contains it and the opposite edge is its strict maximum. A
  central edge has only outward trees on both sides; reducing any member gives
  that same unordered edge. Otherwise two non-forks in a class can be connected
  through non-forks: a reduced word entering a fork from a non-fork cannot exit
  again. So compare central edges or exhaust the non-fork graph from the promised
  side, up to relabelling. Finiteness of the non-fork graph is not a prerequisite
  we claim to be able to recognize on arbitrary inputs.
* **Corank one with a positive weak source**, for all-even matrices: `KDescWeak/Decide.lean`,
  `wkDecide_iff`. This is a decidable saturated domain, with equivalence against any
  target. The next subsection gives a slight extension without evenness. At arbitrary
  corank a weak source versus a target with weak budgets for **every** positive
  kernel vector is another decidable **pair** condition (`flatDecide_iff_of_posNonDec`).
  There is no corresponding theorem for all strict sources and arbitrary targets:
  `KLR/StrictPos.lean` gives an undecidable class on 264 vertices.

These techniques can be combined. Each gives a sound comparison when its hypotheses are
certified. Exhausting the finite forkless part need not terminate, but if the exploration
terminates it certifies its own answer. For disjoint unions compare components via
bipartite matching. Mutation never mixes components and cannot disconnect one, by
involutivity. It suffices that **one whole side** decomposes into components covered by
these one-sided procedures (or that every component pair has some sound terminating
procedure). Use parallel searches if the promised side is unspecified. For the two-sided
promise of Lissajous/alternating wiring divides with parameters supplied, see also
`FPSTDec/Classify.lean`, `qhDec_correct` — a different promise.

There is an exact nonuniform decomposition too. For a fixed finite disjoint union
`B = B₁ ⊔ … ⊔ B_k`, its class has Turing degree the join of the degrees of the `[B_i]`.
The forward algorithm is matching. Conversely a test `C ∈ [B_i]` reduces to replacing
`B_i` by `C` and asking membership in `[B]`, by multiset cancellation. In particular
the 38-vertex negative result implies undecidability at every fixed order ≥ 38 by
adding isolated vertices. Thus if one restricts **only by order**, the largest set
of orders is an initial segment ending somewhere from 3 to 37 inclusive. This
argument does not identify its endpoint.

### Corank-one extension: no single arrows, not necessarily even (paper proof)

Suppose no matrix in the mutation class has an entry of absolute value 1. A **decidable
mutation-invariant sufficient condition** is that at most one vertex has row gcd 1:
row gcds are invariant under each labelled mutation (divisibility and involutivity), and
a unit entry would give two such vertices. This includes all-even matrices as well as
examples of global gcd 1. Require also corank one and some representative `S` with
primitive `v > 0`, `S v = 0`, and

`S_k(S,v) := Σ_j [S_kj]₊ v_j ≥ 2 v_k` for each `k`.

Here the first `S_k` denotes a budget, not a matrix row. Under the row-gcd condition,
recognition of the whole saturated domain and equivalence against any target are
decidable. Under the weaker class-wide no-unit promise the proof still gives a
one-sided comparison with arbitrary targets given a promised source.

1. Transport changes only `v_k`, to `S_k−v_k`. It identifies the two integral kernel
   lattices and preserves primitivity. For nonnegative vectors two adjacent vertices
   cannot be respectively decreasing and nonincreasing: the budget at each is at least
   twice the other coordinate (use both signs of the kernel equation). Hence on any
   shortest path from a weak source there are no decreases. At the first decrease,
   the preceding step has a nonincreasing inverse; either cancel, or commute the
   decrease left across a nonadjacent step, eventually cancelling or contradicting
   the starting budgets. This is Tang's normalization with the no-unit bound in
   place of evenness. Every endpoint therefore has a positive primitive generator.
2. Recognize the domain by descending the primitive positive generator at any vertex
   of budget `< 2v_k`. Reject missing positivity, including during descent. Descent
   stops because the sum decreases while positive. On a member, at each new matrix
   there exists a positive primitive generator by step 1, and the transported
   generator must be that one, since its unchanged coordinates are positive and
   corank is one. Conversely success exhibits the required weak source.
3. Between two weak representatives in the same class a shortest path is flat:
   apply step 1 in both directions; at the far end the primitive positive generators
   agree. It remains to show finite flat orbits **without** the mod-4 argument.
4. Fix the positive vector `v`. In a flat row `k`, `|b_kj| v_j ≤ 2v_k`, so entries
   are bounded by `C = floor(2 max v / min v)`. Any neighbour has weight ≤ `v_k`;
   one of equal weight uses up a whole side of the budget with an edge of weight 2.
   Consecutive flat moves at different weights commute: in the intermediate matrix
   both are flat, hence nonadjacent. Thus sort a flat word by weight.
5. To bound an entry `b_ij`, consider the suffix of this sorted word after the last
   mutation at `i` or `j` (the entire word if neither occurs). The starting magnitude
   is at most `max(|b_ij(initial)|,C)`. In a constant-weight block of the suffix let
   `L` be the letters actually used. **Isolation in the induced graph on `L` is
   invariant during the block.** An isolated letter stays isolated, since other
   letters do not touch its row; the converse follows by reversing the mutation.
   At a nonisolated letter, whenever fired, a neighbour in `L` exhausts one side
   of the budget. Since `i,j` are outside `L`, the firing cannot contribute to
   `b_ij`. At an isolated letter the two incident entries relevant to `b_ij` just
   negate at each firing and are unchanged by other letters of the block. Its
   contributions alternate and total at most `C²` in magnitude. Different blocks
   have disjoint letter sets. The bound `max(|b_ij(initial)|,C)+nC²` follows.
   Therefore BFS of flat steps terminates. Reject an arbitrary target if it fails
   descent; otherwise compare by enumerating this orbit from the known source and
   testing relabellings. A path found is always a genuine equivalence.

For example, take two directed triangles sharing one vertex, of constant multiplicities
3 and 5 respectively. The common vertex has gcd 1; the other four have gcd 3 or 5.
Each pair of private rows forces the two private coordinates to equal the common
coordinate. The all-ones kernel generator has strict budgets. This is neither all-even
nor mutation-acyclic (positivity survives, incompatible with a source of a connected
acyclic quiver). Its forkless part is infinite: alternate mutations at the two private
vertices of the weight-3 triangle. One of the two weights incident to the common vertex changes by the recurrence
`x_{t+1} = 3x_t − x_{t−1}` starting at `3,3`, and the two sets of private vertices
stay unconnected. Thus this example genuinely needs more than the other bullets.
