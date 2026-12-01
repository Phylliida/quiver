# Deciding quiver mutation equivalence by kernel transport: corank two, or polynomial time

## 0. The task, and what counts as an answer

Section 5 states two targets, **Target A** (decidability in corank two) and **Target B** (polynomial time). A
**complete** resolution of either one is what is wanted. Only a complete, rigorous proof counts.

Not wanted:
- results for further special classes (only corank 2, only n ≤ 5, only strict sources when the target asks for
  weak ones, only generic matrices);
- heuristics, numerics or conjectures;
- partial potentials or invariants;
- examples that only show a lower bound;
- reports of where an argument stops.

If a case is open, keep working on it. Section 4 lists results that are already settled; do not resubmit them.

Everything you need is defined below; nothing else is assumed.

## 1. Definitions

- **Matrices.** A quiver without loops or 2-cycles is a skew-symmetric integer matrix `B = (b_ij)`, `n × n`;
  `b_ij > 0` means `b_ij` arrows `i → j`. Write `[x]₊ = max(x, 0)`.
- **Mutation** at k: `μ_k(B)_ij = −b_ij` if `i = k` or `j = k`, otherwise
  `b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊`. `μ_k` is an involution. Words act letter by letter, left to right.
- **Mutation equivalence:** `B ~ B′` if `B′ = Π μ_w(B) Πᵀ` for some word w and permutation matrix Π
  (simultaneous relabelling allowed). **Labelled** equivalence means Π = I.
- **All-even:** every entry is even. Mutation preserves this, because each correction is a product of two even
  numbers. It also preserves rank, and hence corank.
- **Budget** of a vector v at k: `S_k(B, v) = Σ_j [b_kj]₊ v_j`. If `Bv = 0`, then
  `Σ_j [b_kj]₊ v_j = Σ_j [−b_kj]₊ v_j` for every k.
- **Kernel transport.** Let `Bv = 0`. Mutation at k sends the state (B, v) to (μ_k B, v′) with
  `v′_k = S_k(B, v) − v_k` and `v′_j = v_j` for j ≠ k.
- **Step types.** At state (B, v) with v ≥ 0, mutation at k is a **strict increase** if `S_k > 2v_k`, **flat** if
  `S_k = 2v_k`, and a **decrease** if `S_k < 2v_k`.
- **Sources.** (B, v), with B all-even, `Bv = 0` and v > 0 coordinatewise, is a **strict source** if `S_k(B,v) > 2v_k`
  for all k, and a **weak source** if `S_k(B,v) ≥ 2v_k` for all k. B is a strict or weak source if some such v exists.
- **Input size:** n plus the total bit length of the entries.

## 2. Proved facts (use freely)

**F1 (transport).**
- `μ_k(B) v′ = 0`.
- Transport is linear in v, integral and involutive, so it maps `ker B` isomorphically onto `ker μ_k B` and preserves
  primitivity of integer vectors.
- Along a word w, the endpoint vector depends on the path, not only on the endpoint matrix. When corank = 1, the
  primitive kernel generator of the endpoint is determined up to sign.
- Transport is the degree map of graded cluster algebras (Grabowski).

**F2 (no adjacent decrease and non-increase; uses evenness).** At an all-even state (B, v) with v ≥ 0, suppose k is a
decrease, j ≠ k, and `S_j ≤ 2v_j`. Then `b_kj = 0`.

*Proof.* If `b_kj > 0`, then `|b_kj| ≥ 2` gives `S_k ≥ 2v_j`. Also `b_jk < 0`, so by the kernel identity
`S_j = Σ_i [−b_ji]₊ v_i ≥ 2v_k`. Hence `2v_j ≤ S_k < 2v_k ≤ S_j ≤ 2v_j`, a contradiction. The case `b_kj < 0` is
symmetric. Moreover, if `b_kj = 0`, mutations at k and j commute (matrix and transported vector), and each keeps the
other's step type.

**F3 (normalization; machine-checked).** Let B be all-even, `Bv = 0`, v ≥ 0, with `S_k(B,v) ≥ 2v_k` for all k.
- For every word w there is a word w′ with the same endpoint matrix and the same endpoint transported vector, along
  which no step is a decrease.
- If moreover v > 0 and all budgets are strict, w′ can be taken with every step a strict increase.

The proof bubbles each first decrease leftward, using F2 commutations, until it cancels against its inverse.

**F4 (strict-source descent; machine-checked).** Let (B, v) be a strict source and (T, w) any state reachable from it.
- Greedy descent (repeatedly mutate at any k with `S_k(T,w) < 2w_k`, in any order) returns exactly to (B, v), and
  every greedy run has the same length.
- If corank B = 1, w is determined by T: it is gcd(v) times the positive primitive kernel generator.
- Hence, on classes containing a corank-1 strict source, equivalence is decided by descending both matrices and
  comparing up to relabelling, and the strict source is unique up to relabelling.

**F5 (flat structure).** Let B be all-even with a positive kernel vector v; flat steps keep v fixed.
- **Parity graph.** The graph Γ with an edge {i, j} iff `b_ij ≡ 2 (mod 4)` is mutation invariant.
- **Flat steps cannot point up.** If k is flat and `b_kj ≠ 0`, then `v_j ≤ v_k`. If `v_j = v_k`, then `|b_kj| = 2`,
  and that edge uses up one whole side (positive or negative) of the budget.
- **Different weights commute.** Consecutive flat steps at vertices of different v-weight are non-adjacent, so they
  commute. Any flat word can therefore be rearranged into blocks by weight level.
- **Shape within a level.** At one level, the flat-eligible vertices have Γ-degree ≤ 2 within the level, so they form
  paths and cycles.
- **Finite flat orbits.** Every matrix reachable from B by flat steps satisfies
  `|b′_ij| ≤ max(|b_ij|, C) + nC²` with `C = ⌈2·max v / min v⌉`. For `v = 𝟏` this sharpens to
  `max(|b_ij|, 2) + 4c_ij`, where `c_ij` is the number of vertices whose Γ-neighbourhood is exactly {i, j}.

**F6 (weak sources, corank 1).** Let B be all-even of corank 1, with primitive positive kernel generator v and
`S_k(B,v) ≥ 2v_k` for all k. Then `B ~ B*` is decidable for arbitrary B*.
- Reject B* if its rank, its parity or the sign pattern of its kernel generator is wrong.
- Let u be the positive primitive kernel generator of B*. By F3, a connecting word can be taken nondecreasing, and
  the strict steps number at most `Σu − Σv`.
- Between strict steps the flat orbit is finite (F5). Search all of this, for each relabelling.

**F7 (higher corank, endpoint condition).** Suppose B has some positive kernel vector with weak budgets, and B* is
*universally nondecreasing*: `B*x = 0`, `x ≥ 0` imply `S_k(B*, x) ≥ 2x_k` for all k (checkable by linear
programming). Then a shortest connecting word is nondecreasing forwards (F3 from B) and backwards (F3 from B*), so it
is flat, and the search is finite by F5. So `B ~ B*` is decidable for such pairs.

**F8 (coverage).** A positive kernel vector with weak budgets survives every word, by F3. An acyclic quiver with an
arrow has a source vertex, whose row is ≥ 0 and nonzero, so it has no positive kernel vector. Hence these classes are
**never mutation-acyclic**.
- For n = 3 (all-even), the corank-1 weak-source classes are exactly the mutation-cyclic triangles of
  Beineke–Brüstle–Hille: cyclic, weights ≥ 2, `a² + b² + c² − abc ≤ 4`.
- Measured fraction of all-even quivers in such classes:
  - n = 5: 1.4% (entries in {0, ±2, ±4}), 5.1% (entries in {±2, …, ±8});
  - n = 7: 0.7%, 1.7%;
  - n = 9: 0.4%.
- For even n, corank 1 is impossible.

**F9 (kernel determination, strict case; paper proof).** Let P be all-even with v > 0, `Pv = 0` and strict budgets.
If two words w₁, w₂ both restore P (labelled) and transport v to the same vector, they act identically on every
extension of P by frozen rows, including the frozen–frozen block.
- *Proof:* w₁w₂⁻¹ restores P and fixes v. Strict normalization (F3) leaves no surviving step, so the word reduces to
  the empty word by cancellations and commutations.
- So the group of restoring transformations embeds in GL_r(ℤ), where r = corank P.

**F10 (corank 2; paper proof).** Under the hypotheses of F9 with corank 2, the restoring group is virtually cyclic.
- The orbit of v spans a pointed invariant cone in the 2-dimensional kernel. The subgroup fixing both boundary rays
  has index ≤ 2 and acts diagonally with eigenvalues λ, λ⁻¹, which gives a discrete subgroup of ℝ.
- For a fixed such P, reachability with the same target principal matrix is decidable whenever some frozen row has
  nonzero restriction to the kernel.
- More generally, if the orbit cone is polyhedral of dimension d, the restoring group is virtually ℤ^k with k ≤ d − 1.
- Under the hypotheses of F9 the labelled restoring group acts freely on a CAT(0) cube complex, with vertices the lifted
  states (B, u) and cubes the sets of pairwise commuting mutations. So it is torsion-free, and in corank 2 it is
  trivial or infinite cyclic.
- **Example.** The weight-4 directed 4-cycle with v = 𝟏 is a strict source of corank 2. The word 1324 restores it
  and acts on kernel coordinates (a, b, a, b) by `[[−1,4],[−4,15]]`: (1,1) ↦ (3,11) ↦ (41,153) ↦ (571,2131).
  So one endpoint matrix carries infinitely many transported primitive kernel vectors.

**F11 (flat directed cycles; paper proofs, formulas checked numerically).** Take a directed cycle of weight-2 edges
with v = 𝟏, and allow arbitrary frozen rows.
- **Length n ≥ 5.** Every flat word reduces to mutating an independent set once. The labelled flat orbit has size
  F_{n−1} + F_{n+1} (Lucas numbers 11, 18, 29, …), and restoring flat words act trivially on the full matrix.
- **Length 4.** The flat orbit has 6 principal matrices, and restoring flat words are powers of T = 1324.
  - With q = (a, b, c, d), the pair sums (a+c, b+d) evolve by `[[3,2],[−2,−1]]` under T.
  - For zero charge, with M = |a+c|, s = sign(a+c), u = a−c and v′ = −s(b−d), the quantity
    `max(|u − v′|, |u + v′| − 2M)` is invariant, so zero-charge rows are periodic.
  - The frozen–frozen block can still drift linearly; for Tang's rows (2,−2,2,−2) and (0,2,−2,0), `F_fg(n) = 8n`.
- **Length 3 (Markov register).** Simultaneous reachability of any number of frozen rows is decidable. The stabilizer
  of a nonzero row is trivial or cyclic.
- **Consequence.** If every vertex of a positive-kernel all-even P is flat, the components are weight-2 directed
  cycles. Flat-only reachability is then decidable, via integer lattice membership for the drifts.

**F12 (resource laws for restoring groups; paper proofs).** Under the hypotheses of F9:
- if ℤ^t embeds in the restoring group, then some quiver in the class has an induced matching of size t, so
  rank P ≥ 2t (via Woodhouse's axis theorem on the cube complex);
- if F₂^t embeds faithfully, then corank P ≥ 3t, since an integral representation of F₂^t preserving a proper cone has
  dimension ≥ 3t;
- if the rank is 2, the restoring group is free (the fundamental group of a graph of states and commuting panels);
- disjoint copies of the 5-vertex register in D6 attain n = 5t for F₂^t.
- rank 4: hyperplane stabilizers and centralizers of non-virtually-abelian finitely generated subgroups are free, and
  two commuting copies of F₂ can be moved to symplectically orthogonal disjoint supports. A connected example with
  F₂ × F₂ needs 11 vertices, attained by joining two 5-vertex registers through one vertex with row (0,0,6,6,−6) to
  each.

## 3. Barriers and known dead ends

**D1 (undecidability; Tang 2026, machine-checked).** There is a fixed all-even, fully mutable B₀ (no frozen vertices)
such that `{B : B ~ B₀}` is undecidable; versions with 244 vertices are verified.
- B₀ has a **nonnegative** kernel vector v. It equals 1 on a main block of 4m vertices, where budgets are strict, and
  0 on 4 data vertices, where budgets are only weak (`S_f ≥ 0 = 2v_f`).
- Inside the main block the columns come in 2m pairs that are negatives of each other, so the main block alone has
  kernel dimension at least 2m. The full matrix also has large corank: 92 for a 196-vertex instance, computed modulo
  a large prime.
- The transported vector at a target is therefore not determined by the target matrix, and it is exactly what
  carries the encoded group element.
- Zeros in v are not essential, though; see D7.

**D2 (non-uniqueness in corank 2).** Let `S = [[0,6,−6,0],[−6,0,4,2],[6,−4,0,−2],[0,−2,2,0]]` with `v = (5,6,6,3)`, a
strict source of corank 2. Then `T = μ_4(S) = [[0,6,−6,0],[−6,0,8,−2],[6,−8,0,2],[0,2,−2,0]]` is also a strict source,
for the different kernel vector (7,6,6,3), while transporting v gives (5,6,6,9). S and T are not equal up to
relabelling. So in corank ≥ 2 a class can contain several inequivalent strict sources, and "descend and compare" fails
at the matrix level.

**D3 (descent is exponential in bit size).** Let
`S₁ = [[0,−2,4,−4,−4],[2,0,−4,−2,4],[−4,4,0,4,4],[4,2,−4,0,−4],[4,−4,−4,4,0]]` with `v = (5,2,4,1,2)`, a corank-1
strict source.
- Repeat: mutate at the strict-increase index k that differs from the previous index and minimizes `S_k − 2v_k`,
  breaking ties by the smallest k.
- After 3000 steps every entry has absolute value < 2¹⁵ and Σv = 65996. Greedy descent from that state takes exactly
  3000 steps back to (S₁, v).
- Entries grow roughly linearly along this path. So the descent length can be Θ(max |entry|), exponential in the input
  size, and F4/F6 as stated are exponential-time.

**D4 (relabelling).** Deciding whether two matrices are equal up to simultaneous relabelling is weighted-digraph
isomorphism, which is GI-hard. So polynomial time is meant modulo that test (Target B).

**D5 (evenness).** F2, and with it F3–F7, uses `|b_kj| ≥ 2` for nonzero entries, which only evenness guarantees along
a whole mutation class. The targets keep the all-even hypothesis.

**D6 (corank 3 is where the linear obstruction ends).**
- `U = [[1,4],[0,1]]` and `V = [[1,0],[4,1]]` freely generate F₂. Acting on symmetric 2×2 matrices by X ↦ gXgᵀ, in
  coordinates (x, z, x+2y+z), they give an action on ℤ³ in which v = (1,1,2) satisfies R_g v ≥ v for every g, and the
  stabilizer of v is trivial.
- So nothing like F10 holds in corank 3 at the level of linear algebra.
- **It is realized by mutations (paper proof, formulas checked numerically).** Take
  `P = [[0,0,6,6,−6],[0,0,−6,−6,6],[−6,6,0,0,0],[−6,6,0,0,0],[6,−6,0,0,0]]`. It has rank 2, corank 3, kernel
  `(x, x, y, z, y+z)`, and `v₀ = (1,1,1,1,2)` with strict budgets (12,12,6,6,6).
  - Pair moves `A = 12·(1 2)`, `B = 35·(3 5)`, `C = 45·(4 5)` (mutations, then relabel) restore P.
  - The labelled words `12351235` and `12451245` restore P and act on (x, y, z) by
    `[[−35,204,210],[−204,1189,1224],[0,0,1]]` and `[[−35,210,204],[0,1,0],[−204,1224,1189]]`. These generate F₂:
    the conjugated reflections A, BAB, CAC have Gram matrix with off-diagonal −34 under the invariant form
    `[[2,−6,−6],[−6,2,1],[−6,1,2]]`.
  - The labelled restoring group of P is exactly F₂.
  - Two disjoint copies (10 vertices, corank 6, still strict and positive) have restoring group F₂ × F₂, the ambient
    group of Tang-style undecidability. Restricting it to a subgroup with undecidable membership is open.
- Restoring groups embed in GL_r(ℤ) (F9). F₂ × F₂ first appears at r = 4, and Tang-style undecidability goes through
  membership in F₂ × F₂.

**D7 (strictly positive vectors do not save decidability in large corank; paper proof, mechanics checked
numerically).** There is a fixed all-even B with a strictly positive integer kernel vector and **strict** budgets at
every vertex such that `{B* : B* ~ B}` is undecidable. The construction:
- **Controls and coefficients.** Take Tang's construction on "control" vertices (two controls per site with opposite
  rows) and "coefficient" vertices: four frame rows, two marker rows per block, and a negative copy of every
  coefficient row. All row sums are then zero.
- **Positivity.** Scale each coefficient f by a distinct prime p_f, via `C ↦ ΛCΛ`. Attach to f two oriented triangles
  `f → a → b → f` of weight `2 p_f q_{fh}`, with private vertices and distinct primes q_{fh}.
- **The vector.** It is `x = Λ⁻¹𝟏`, extended by `x_f` on the triangle vertices. All budgets are strict.
- **Rigidity.** Row gcds (mutation invariants) pin every coefficient and triangle. During a normalized reverse word the
  kernel equations at the private vertices force `y_f = y_a = y_b`, so triangle and coefficient vertices have budget
  ≥ H·y > 2y and never mutate. This reduces to Tang's restricted problem.
- **Corank.** It is large: at least 2m for m blocks.
- **The frontier.** Corank 1 is decidable (F4, F6). Large corank is undecidable even with strict positive vectors.
  Corank 2 is the first open case; F10 gives the restoring-group structure there.

## 4. Already settled (do not resubmit)
- Corank 1 with a weak source, arbitrary target: decidable (F6).
- Corank 1 with a strict source: decidable, with a unique strict source (F4).
- Any corank, under the target condition of F7: decidable.
- n = 3: decidability is classical (Beineke–Brüstle–Hille).
- Corank 2, strict, fixed principal matrix, target with the same principal matrix: decidable (F10).
- Flat-only reachability when every vertex is initially flat: decidable (F11).
- Any corank with a strictly positive kernel vector, even with strict budgets: undecidable in general (D7).

## 5. The targets

**Target A (corank two).** Consider the problem:

> **Input:** an all-even skew-symmetric integer matrix B of **corank exactly 2**, together with a strictly positive
> integer vector v such that `Bv = 0` and `S_k(B, v) ≥ 2v_k` for every k, and an arbitrary skew-symmetric integer
> matrix B* of the same size.
> **Question:** is `B ~ B*`?

Determine whether this problem is decidable. A complete answer is one of:
- an algorithm, with a proof that it always terminates and is correct; or
- a proof that for some fixed such pair (B, v) with corank B = 2, the set `{B* : B* ~ B}` is undecidable.

Not answers:
- results only for strict budgets;
- results only for targets with the same principal matrix (F10);
- results only for bounded n;
- results only for targets with extra hypotheses (as in F7).

**Target B (polynomial time for the corank-one weak-source class).** Let 𝒲 be the set of all-even skew-symmetric
integer matrices T of corank 1 whose mutation class contains a weak source. Give an algorithm that, for an all-even
skew-symmetric integer T of corank 1, in time polynomial in the input size:
1. decides whether T ∈ 𝒲; and
2. if so, outputs a matrix R(T) in the mutation class of T, of polynomial bit size, such that for all T, T′ ∈ 𝒲:
   `T ~ T′` iff R(T) and R(T′) are equal up to simultaneous relabelling.

Give a complete proof of the running-time bound and of correctness. D3 shows that plain greedy descent is
exponential, so some acceleration of the descent is unavoidable. R(T) must be canonical even when the class contains
several weak sources related by flat steps. An algorithm covering only classes with a strict source is not an answer.
