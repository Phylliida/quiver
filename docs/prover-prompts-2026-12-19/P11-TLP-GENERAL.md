# Prover prompt: recognize totally linearly proper orders in polynomial time

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[NT]** marks a statement from the manuscript of S. Neville and H. Thomas, *A skew-symmetrizable extension of the
  theory of cyclically ordered quivers* (in preparation, version of December 2026; quoted with permission). You may use
  the theorems marked usable.
* **[proved]** marks a result with a complete, checked proof (hand-checked and confirmed by exact computation). You may
  use it as stated.
* **[example]** marks an explicit example whose stated properties have been proved or exactly computed.

## 0. The task

> **Theorem to prove.** There is an algorithm that, given a skew-symmetric integer n×n matrix B which is
> mutation-acyclic and a linear order ≺ of {1, …, n}, decides whether (B, ≺) is totally linearly proper (TLP, §1), in
> time polynomial in n and log(2 + max |b_ij|).

Give the algorithm, a complete proof of its correctness, and a proof of the running-time bound.

**Only a complete proof is wanted.**
* The proof must cover every mutation-acyclic skew-symmetric integer matrix, of every rank, including matrices whose
  mutation class is infinite.
* TLP is a statement about **all** finite mutation sequences. A check of sequences up to a fixed length is not a proof,
  and neither is numerical evidence.
* **Not wanted:** algorithms for special classes (the classes in §3.6 are already settled), algorithms that are
  polynomial only for fixed n, reformulations without an algorithm, lower-bound examples, or descriptions of where an
  argument stops. If an approach leaves a case open, keep working on that case, then write up the complete argument.

## 1. Definitions

B is a skew-symmetric integer n×n matrix; b_ik > 0 means b_ik arrows i → k. K(B) is the simple graph with an edge
i — k when b_ik ≠ 0. μ_k is matrix mutation: μ_k(B)_ij = −b_ij if k ∈ {i, j}, otherwise
b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊. B is **mutation-acyclic** if some sequence of mutations makes it acyclic.

* **Linear wiggles [NT, Def 1.9].** For a linear order ≺ of [n], a wiggle swaps a covering pair i ≺ j with b_ij = 0.
  Wiggle classes of linear orders are in bijection with acyclic orientations of K(B) (orient i — k as i → k iff i ≺ k).
* **Proper index [NT, Def 1.15, Prop 1.18].** In (B, ≺), condition (+)_i holds if every out-neighbour of i comes after
  i and before every in-neighbour of i that comes after i; condition (−)_i holds if every in-neighbour of i comes before
  i and after every out-neighbour of i that comes before i. (B, ≺) is **linearly proper (LP)** if every index satisfies
  (+)_i or (−)_i in some wiggle-equivalent order.
* **Proper mutation [NT, Def 1.19].** If (+)_i holds (after wiggles), μ_i^+(B, ≺) = (μ_i B, ≺′), where ≺′ moves i up to
  just after the last out-neighbour of i; if (−)_i holds, μ_i^−(B, ≺) moves i down to just before the first in-neighbour
  of i. Both are well defined up to wiggles.
* **Totally linearly proper [NT, Def 1.23].** (B, ≺) is TLP if (B, ≺) is LP and for every finite sequence of indices
  k_1, …, k_r there are signs and wiggles such that μ_{k_1}^±, …, μ_{k_r}^± can be performed in turn and the final
  linearly ordered matrix is LP. The signs may depend on the whole sequence. TLP depends only on the wiggle class of ≺.

**Degrees.** An arrow i → j is **cut** if j ≺ i. Its degree is d(i → j) = 1 if cut, 0 otherwise; parallel arrows share
their degree, and the degrees determine the wiggle class. For a closed walk in K(B), the **winding** w is the signed
degree sum (an edge traversed against its arrow contributes −d). A chordless cycle has the **prescribed winding**
1, −1 or 0 according as its arrows all point along the traversal, all point against it, or neither.

## 2. Cited facts

* **[cited] Fomin–Neville** (*Cyclically ordered quivers*, arXiv:2406.03604v3): Thm 14.3 (a totally proper cyclic
  ordering is unique up to cyclic wiggles), Cor 14.10 (in a totally proper cyclic ordering, chordless cycles have the
  prescribed windings), Thm 2.14 (wiggle classes of cyclic orderings are determined by windings).
* **[cited] Neville** (arXiv:2409.17832v2), Thm 1.1: mutation-acyclic quivers are totally proper.
* **[NT, Thm 5.1, Thm 5.2]** (usable): a mutation-acyclic B has a TLP linear order. For every seed of the cluster
  algebra with principal coefficients of an acyclic quiver Q (Euler form E, c-vector matrix C), the order of the
  c-vectors with positive ones first and Gram matrix CᵀEC upper unitriangular (the noncrossing order) is LP.
* **[cited] Derksen–Weyman–Zelevinsky** (*Quivers with potentials and their representations II*): c-vectors are
  sign-coherent (each is nonnegative or nonpositive).

## 3. Proved results you may use

### 3.1 The cyclic class and linear properness [proved]
* If (B, ≺) is TLP, its cyclic closure is the totally proper cyclic ordering, so every chordless cycle has its
  prescribed winding. This can be checked in polynomial time; a failure means "not TLP".
* Fix any reference order with the prescribed windings, with degrees g. The orders in its cyclic class are exactly
  the degree assignments d(i → j) = g(i → j) + p_j − p_i with integer heights p and all values in {0, 1}.
* For a class with the prescribed windings: (B, ≺) is LP iff no vertex has both a cut incoming arrow and a cut
  outgoing arrow; μ_k^+ is available iff every outgoing arrow of k has degree 0; μ_k^− iff every incoming arrow of k
  has degree 0.
* **One move.** Write s = 0 for μ_k^+ and s = 1 for μ_k^−. The reversed arrow j → k (from k → j) gets degree s − d(k → j);
  the reversed arrow k → i (from i → k) gets 1 − s − d(i → k). A new or reversed arrow i → j created by the two-path
  i → k → j gets d(i → k) + d(k → j). Surviving arrows keep their degree.
* TLP restricts to induced subquivers.

### 3.2 Acyclic B [proved]
For acyclic B, (B, ≺) is TLP iff on each connected component d(i → j) = h_j − h_i with h_i ∈ {0, 1}, i.e. iff ≺ is (up
to wiggles) a tearing of a topological order: a topological order with a prefix moved to the end.

### 3.3 Difference-polytope description [proved]
Fix B, a reference order of the cyclic class with degrees g, and heights p as in 3.1.
* For each finite word w, the initial height vectors p that can realize w with an LP endpoint are exactly the integral
  p with p_i − p_j ≤ D^w_ij (pairs in one component). D^w is computed by shortest paths in a difference-constraint
  system along w: propagate formal degrees with s = 0 at every step; introduce a fresh height p′_k at each mutation
  with 0 ≤ p′_k − p_k ≤ 1; impose 0 ≤ g(i → j) + p_j − p_i ≤ 1 on every arrow at every time, and
  g(i → k) + g(k → j) + p_j − p_i ≤ 1 on every directed two-path i → k → j at the end.
* The TLP classes are exactly {p : p_i − p_j ≤ D_ij} with D_ij = min over all words of D^w_ij, and |D_ij| ≤ n − 1. At
  most n(n − 1) words attain these minima. The TLP classes form a distributive lattice (closed under pointwise min and
  max of heights).

### 3.4 Exact forward update over all lifts [proved]
The set of all lifts of a prefix (all sign and wiggle choices realizing it) is described by a reference order
reachable after the prefix, with degrees g ∈ {0, 1}, and a table D of tight bounds p_i − p_j ≤ D_ij, normalized to
entries in [0, n − 1]. Start with g = the degrees of ≺ and D = 0. For the letter k, let J be the closed neighbourhood
of k and put l_k = 0, l_i = g(i → k) for i → k, l_i = −g(k → i) for k → i. Put

  A_i = min_{j∈J}(D_ij + l_j),  H_i = min_{j∈J}(1 − l_j + D_ji).

* The letter **stalls** (no lift exists) iff A_j + 1 − l_j < 0 for some j ∈ J; equivalently, some a → k → b has both
  arrows cut in every lift.
* Otherwise D′_ik = A_i, D′_ki = H_i, D′_kk = 0 and D′_ij = min(D_ij, A_i + H_j) for i, j ≠ k; new degrees by the
  one-move rules with s = 0; then normalize: with r the least label, q_i = D′_ir, add q_j − q_i to the degree on
  i → j and to D′_ij.
* Some lift of the prefix ends LP iff the system D plus p_j − p_i ≤ 1 − g(i → k) − g(k → j) for every directed
  two-path i → k → j has no negative cycle.

(For connected B; treat components separately.) So **(B, ≺) is TLP iff along every finite word the update never
stalls and the endpoint test passes.** The order data
(g, D) ranges over a finite set independent of the word, at O(n²) operations per letter. The labelled matrices along
words are unbounded.

### 3.5 Further proved facts
* **Pentagon.** If a → b has weight 1, the words (a, b) and (b, a, b) followed by exchanging the labels a and b give the
  same matrix. From a fixed starting order, if both words have lifts, their sets of endpoint classes intersect, and
  if both can be continued by a fixed suffix to an LP endpoint, some common endpoint class can.
* **Sink lemma.** For every sink b of a mutation-acyclic matrix there is a TLP order (a noncrossing seed order) with b
  last.
* **Two-index words.** In every rank, whether all words using at most two distinct indices have LP-ending lifts is
  decidable in polynomial time (the two indices generate an infinite dihedral line of matrices; long stretches where
  all exterior rows stay positive are compressed).

### 3.6 Settled special cases (do not resubmit)
Polynomial TLP recognition is proved for: acyclic B (3.2); every B of rank ≤ 4 (there, TLP ⇔ prescribed windings and
all two-index words pass); and in every rank for the mutation classes of type A (triangulated polygons), type D
(once-punctured polygons) and affine type A (annuli). In types A and D the test reads: label the vertices by arcs of
the surface, lift arcs to a cover with a deck transformation T, extend the heights by p(Tx) = p(x) + 1, and require p
to be weakly increasing for a coordinatewise partial order on lifted arcs. In affine type A, with arcs crossing the
annulus (bridges) and arcs at one boundary (peripheral), the test is: heights within 1 of each other, every peripheral
height at most every bridge height, and equal peripheral heights on each boundary with at least four marked points.
The general case contains wild, mutation-infinite classes not of this form.

## 4. Barriers (all [example], verified exactly)

1. **Exponentially many TLP classes.** The star with k incoming leaves and one outgoing leaf (any weights) has exactly
   2^k + 1 TLP classes. An algorithm must test the given order; it cannot list the classes.
2. **Exponentially long failing words.** B_m: a → b (weight 2), b → x (m + 1), x → a (m), b → y (m + 3), y → a
   (m + 2). The class of x ≺ a ≺ b ≺ y is not TLP, but every word of length ≤ m has an LP-ending lift; the first
   failure occurs at length exactly m + 1 (alternating a, b; one step maps B_m to B_{m−1} after renaming). So no
   algorithm can enumerate words of polynomially bounded length.
3. **Two-index words do not suffice from n = 5.** B = [[0,−13,0,−111,6],[13,0,6,−3,−2],[0,−6,0,−56,3],
   [111,3,56,0,−19],[−6,2,−3,19,0]] (rows and columns indexed 0–4; μ_4, μ_2, μ_0, μ_3 in turn make it acyclic), order
   0 ≺ 4 ≺ 3 ≺ 1 ≺ 2: it has the prescribed windings, every two-index word passes, and the word (4, 1, 3) fails.
4. **Pairwise frozen bounds do not suffice from n = 5.** For a pair i, j, the frozen-pair bound is the interval for
   p_i − p_j forced by the length-1 and length-2 path tests between i and j along all words in the other indices.
   (a) Bow tie: 1 → 0 (3), 0 → 3 (3), 3 → 1 (1), 2 → 3 (8), 3 → 4 (22), 4 → 2 (3), order 3 ≺ 1 ≺ 0 ≺ 4 ≺ 2. Freezing
   {1, 2} forces p₁ − p₂ ∈ [−1, 0] at the start and [0, 1] after μ_0, μ_4, so p₁ = p₂; the frozen-pair table violates
   the triangle inequality (C₂₄ > C₂₁ + C₁₄). (b) B = [[0,0,0,2,3],[0,0,1,1,−2],[0,−1,0,0,1],[−2,−1,0,0,2],
   [−3,2,−1,−2,0]], order 0 ≺ 2 ≺ 3 ≺ 4 ≺ 1: it passes the shortest-path closure of all frozen-pair bounds, yet the
   word (3, 1, 3, 0) is forced (signs +, −, −, +) and ends with consecutive cuts 1 → 4 → 2.
5. **Lookahead is needed.** Y: 0 → 1 (3), 1 → 3 (1), 2 → 3 (8), 3 → 4 (22), 4 → 2 (3), order 0 ≺ 1 ≺ 2 ≺ 3 ≺ 4. It is
   TLP, but no strategy choosing each sign before seeing the rest of the word works: at 1 one choice fails on the
   continuation (2), the other on (0, 4). So constructing an online strategy can prove TLP but cannot decide it.
6. **Seed orders do not give all TLP classes.** B: 0 → 1 (2), 1 → 2 (10), 2 → 0 (6). The class of 1 ≺ 2 ≺ 0 is TLP but
   is not the noncrossing order of any seed reached from any acyclic initial seed.
7. **Route choice matters with a free prefix.** B = [[0,5,−3,3,1],[−5,0,2,0,−2],[3,−2,0,−1,1],[−3,0,1,0,0],
   [−1,2,−1,0,0]], order 2 ≺ 0 ≺ 4 ≺ 1 ≺ 3. After the prefix (4) (both signs possible), the pentagon on a = 3, b = 2 and
   the suffix (4, 1): the route (3, 2) succeeds only after the minus prefix, the route (2, 3, 2) only after the plus
   prefix, and no endpoint class common to both routes succeeds. Identifying pentagon-equivalent words in the lift sets
   is therefore wrong once earlier choices are free.

## 5. What to report

The algorithm, a complete proof that it accepts exactly the TLP pairs (B, ≺) with B mutation-acyclic, and a proof of
the polynomial running-time bound.
