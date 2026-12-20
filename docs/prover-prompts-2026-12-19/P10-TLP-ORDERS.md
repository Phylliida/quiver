# Prover prompt: which linear orders are totally linearly proper? (correcting Neville–Thomas, Cor. 1.31)

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[NT]** marks a statement from the manuscript of Neville and Thomas, *A skew-symmetrizable extension of the theory of
  cyclically ordered quivers* (in preparation, version of December 2026; quoted with permission). Definitions from it
  are reproduced below; its theorems may be used only where marked as usable.
* **[data]** marks exact computations (evidence only, not usable in a proof).

## 0. The task

**Prove Theorems L1 and L2 (§3) and settle Question Q (§3), each with a complete proof, or give explicit
counterexamples with complete proofs.**

**Only a complete answer is wanted.**
* Proofs must cover every skew-symmetric integer matrix that is mutation-acyclic where the statement says so; TLP of
  an order must be proved for all mutation sequences (finite-depth checks are not proofs).
* **Not wanted:** special cases beyond those stated, numerical evidence, reformulations, or descriptions of where an
  argument stops. If an approach leaves a case open, keep working on that case, then write up the complete argument.

## 1. Definitions

B is a skew-symmetric integer n×n matrix; b_ik > 0 means b_ik arrows i → k. K(B) is the simple graph with an edge
i — k when b_ik ≠ 0. μ_k is matrix mutation.

* **Linear wiggles [NT, Def 1.9].** For a linear order ≺ of [n], a wiggle swaps a covering pair i ≺ j with b_ij = 0.
  (The maximal and minimal elements may not be swapped.) Wiggle classes of linear orders are in bijection with acyclic
  orientations of K(B): orient i — k as i → k in the order iff i ≺ k.
* **Proper index [NT, Def 1.15, Prop 1.18].** In (B, ≺), condition (+)_i holds if every out-neighbour of i comes after
  i and before every in-neighbour of i that comes after i; condition (−)_i holds if every in-neighbour of i comes before
  i and after every out-neighbour of i that comes before i. (B, ≺) is **linearly proper** if every index satisfies
  (+)_i or (−)_i in some wiggle-equivalent order.
* **Proper mutation [NT, Def 1.19].** If (+)_i holds, μ_i^+(B, ≺) = (μ_i B, ≺′), where ≺′ moves i up to just after
  the last out-neighbour of i; if (−)_i holds, μ_i^−(B, ≺) moves i down to just before the first in-neighbour of i.
  Both are well defined up to wiggles.
* **Totally linearly proper (TLP) [NT, Def 1.23 and the definition before Prop 1.20].** (B, ≺) is TLP if (B, ≺) is
  linearly proper and for every finite sequence of indices k_1, …, k_r there are signs and wiggles such that
  μ_{k_1}^±, …, μ_{k_r}^± can be performed in turn (each mutated index satisfies the corresponding condition, after
  wiggles, when it is mutated) and the final linearly ordered matrix is linearly proper. Being TLP depends only on the
  wiggle class of ≺.
* **Cyclic orderings, tearings.** A cyclic ordering σ of [n]; a *tearing* of σ is one of the n linear orders obtained
  by cutting σ at a point. σ is **vertex-proper** if every index i is proper in σ itself (no wiggles): going once around
  the circle starting just after i, all out-neighbours of i come before all in-neighbours of i ("right turns",
  [FN, Defs 5.1–5.2]).

## 2. Known facts

* **[cited] Fomin–Neville** (*Cyclically ordered quivers*, arXiv:2406.03604v3): Thm 14.3 (a totally proper cyclic
  ordering is unique up to cyclic wiggles), Cor 14.10 (winding numbers of chordless cycles in a totally proper COQ:
  1, −1, 0 for cycles oriented along, against, or neither), Thm 2.14 (wiggle classes of cyclic orderings are
  determined by winding numbers), Thm 2.16 (an LP produces a cyclic ordering with prescribed windings).
* **[cited] Neville** (arXiv:2409.17832v2), Thm 1.1: mutation-acyclic quivers are totally proper.
* **[NT, Thm 5.1 and Thm 5.2]** (usable): a mutation-acyclic B has a TLP linear order; for every seed of the cluster
  algebra of an acyclic quiver, the noncrossing order of its c-vectors is linearly proper.
* **[NT, Cor 1.31] — FALSE as stated.** "Up to wiggles there are at most n totally linearly proper orderings for B,
  represented by tearing the cyclic ordering found in Thm 1.29." See §4.

## 3. What to prove

> **Theorem L1 (counterexample to [NT, Cor 1.31]).** For the star S with arrows l1 → c, l2 → c, c → l3, each of
> multiplicity 2 (acyclic and wild), the following five wiggle classes are totally linearly proper (written as the
> vertices before c | after c): (l1 | l2 l3), (l1 l2 | l3), (l1 l2 l3 | ∅), (∅ | l1 l2 l3), (l2 | l1 l3). Consequently
> S has more than n = 4 TLP wiggle classes, and no single cyclic ordering has all of them among its tearings.

> **Theorem L2 (one inclusion).** Let B be mutation-acyclic. If ≺ is TLP, then some order in the wiggle class of ≺ is a
> tearing of a cyclic ordering σ that is vertex-proper and lies in the wiggle class of the totally proper cyclic
> ordering of B.

> **Question Q (the correct statement).** Give a characterization of the TLP wiggle classes of a mutation-acyclic B
> that can be tested in time polynomial in the size of B, and prove it. The converse of Theorem L2 is FALSE (§4), so
> the characterization must say which tearings of vertex-proper orderings are TLP. Determine, with proof, whether the
> number of TLP wiggle classes is bounded by a polynomial in n (the stars in §4 suggest 2^k + 1 classes for k incoming
> leaves).

## 4. Data [exact computations, depth-limited]

`checks/tlp_orders.py` decides "TLP up to depth d" (every mutation sequence of length ≤ d can be followed properly) by
exhausting all sequences; `checks/tlp_conj.py`, `checks/tlp_batch.py` compare with tearings of vertex-proper cyclic
orderings.
* Star S with arrows l1 → c, l2 → c, c → l3, all of weight 2 (acyclic, wild): exactly the 5 classes of Theorem L1 are
  TLP up to depth 4, 6 and 8. 5 > n = 4, and no single cyclic ordering has all five among its tearings. They are exactly the tearings of
  the two vertex-proper cyclic orderings (c, l3, l1, l2) and (c, l3, l2, l1).
* Star with three incoming leaves and one outgoing leaf (n = 5): 9 classes, again equal to the tearings of the
  vertex-proper cyclic orderings.
* μ_c(S) and μ_{l3}μ_c(S) (with cycles): 5 classes each, equal to the predicted set.
* Random mutation-acyclic quivers, n = 3 (40 inputs, depth 6) and n = 4 (40 inputs, depth 5): the TLP classes were
  always contained in the set of tearings of vertex-proper cyclic orderings with the totally proper windings; equality
  failed for 8 of the n = 4 inputs (`checks/tlpb_1.txt`, `checks/tlpb_1b.txt`).
* Converse of Theorem L2 fails: B with arrows 3 → 1 (weight 1), 1 → 2 (weight 2), 2 → 0 (weight 2) (a tree). The
  order 0 ≺ 1 ≺ 2 ≺ 3 is a tearing of the vertex-proper cyclic ordering (0, 1, 2, 3), and (B, ≺) is linearly proper,
  but after the only proper mutation at 1 (μ_1^+, giving the order 0 ≺ 2 ≺ 1 ≺ 3) vertex 2 satisfies neither (+)_2
  nor (−)_2 in any wiggle-equivalent order: its out-neighbour 0 is first and its in-neighbour 3 is last, and the
  forbidden max/min wiggle would be needed.
* The readings "online strategy" (choices made step by step) and "for each sequence some realization" (with
  lookahead) of TLP gave the same classes in every test (`checks/tlp_orders.py`, `checks/tlp2.py`).

## 5. Hints and barriers

* For L1: NT's proof of Thm 5.2 shows that the noncrossing order of the c-vectors of a seed is carried along by proper
  mutations; orders of seeds realizing S (c-vectors ordered with the positive ones first, the Gram matrix
  χ(γ_a, γ_b) upper unitriangular) may give four of the five classes; the class (∅ | l1 l2 l3) was not found among
  seeds by a breadth-first search of depth 7 and may need a direct argument.
* For L2: a TLP order whose closure is not vertex-proper has an index i whose neighbours are interleaved around the
  circle; find a mutation sequence after which no choice of signs and wiggles keeps linear properness.
* For Q: the failure in §4 happens when a proper mutation would have to move an index across the cut. A candidate
  condition is that the cut lies in a position that proper mutations never need to cross.
* The depth-limited computations only bound the TLP set from above; a proof of TLP must handle all sequences.

## 6. What to report

* Complete proofs of Theorems L1 and L2, and of the characterization asked for in Question Q with the answer on the
  number of classes; or explicit counterexamples with complete proofs.
