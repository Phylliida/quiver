# P5 response (astraprover, 2026-12-09) — restoring groups are torsion-free (coordinator-read)

**Theorem.** For a strict source (P, v) (P even skew, v > 0, Pv = 0, S_k > 2v_k), the restoring group 𝒢(P) is
torsion-free. In particular it has no involutions, so in corank 2 it is trivial or ℤ (with
`Restoring.corank_two_structure`), and the wiki's "cube complex ⇒ torsion-free" row holds without CAT(0) geometry.

**Proof (as posted).**
1. *Refined labels.* A mutation edge at i gets the label (i, [r]), r = current principal row mod sign. Labels
   (i,[r]), (j,[s]) commute iff i ≠ j and r_j = s_i = 0. If successive labels commute, B_ij = 0 before both mutations, so
   the mutations commute on every frozen extension and leave each other's rows unchanged (labels swap). Equal adjacent
   labels are the same index twice and cancel. Reversing an edge keeps its label.
2. *Word lemma* (any alphabet, symmetric irreflexive commutation): deletion of a pair a…a separated only by letters
   commuting with a is locally confluent on commutation classes and shortens by 2, so each word has a unique irreducible
   class, invariant under swaps, insertions and deletions. Hence a nonempty word equivalent to empty has a deletable pair.
3. *No zero rows.* Every reachable B has all principal rows nonzero: endpoint transports of v are positive (strict
   normalization), and a zero row at i would give u′_i = −u_i < 0 after mutating at i.
4. *Main argument.* Take g of order m > 1; conjugating along paths, choose a reachable B and a shortest word w inducing
   an element of order m there (minimal over all reachable bases). With d : P → B and labels D (of d), L (of w), the word
   d wᵐ d^rev acts trivially, so its transport fixes v and `Restoring.moves_nil_of_tr` (Lean) reduces it to empty by
   actual commutations and cancellations; these are label commutations/deletions, so D Lᵐ D^rev, hence Lᵐ, is
   equivalent to empty. Lᵐ has a deletable pair. Inside one copy: shortens w (same action) — contradiction. Across
   copies: consecutive copies (an intervening copy would contain another a), pairing the last a of L with its first a.
   Distinct occurrences: L ∼ a M a, M induces a conjugate element of order m at μ_i B, shorter — contradiction. Same
   occurrence: a occurs once and commutes with all of L, so row i of B equals its negative, i.e. is zero — contradicts 3.

**Coordinator review.** Read step by step; correct. Checked in particular: (1) an actual commutation of mutations at i, j
with B_ij = 0 is a label commutation (r_j = B_ij = 0 and s_i = (μ_i B)_ji = −B_ji = 0); (2) Tang's normalization moves
are exactly commutations at zero entries and cancellations of equal adjacent letters (`Moves.lean`); (3) the label word
of d wᵐ d^rev is D Lᵐ D^rev because w restores B labelled; (4) the word lemma is the standard confluence for
right-angled Coxeter-type rewriting. Lean formalization: queued (agents paused 2026-12-09).

**Shorter proof for Lean (astraprover follow-up; coordinator-read, correct).** Oriented normalization only (forward
`Step`s: commutations at zero entries and cancellations — `bubble_moves`/`normalize_moves` already build these; the
current `Moves` is `EqvGen`, so record `ReflTransGen Step` instead). Lexicographically minimize (|w|, |d|) over reachable
B, restoring w of order m > 1 at B, path d : P → B. D Lᵐ D^rev normalizes to empty; take its **first deletion**: the two
erased occurrences of a label a have only a-commuting letters between them in the original word. Cases: inside D or
D^rev (shortens d); inside one L (shortens w); across L copies (as before); D–L: d ≃ d₀i, w ≃ iu, and the loop
i(iu)i ≃ ui at the endpoint of d₀ has length |w| — shortens d; L–D^rev dually; D–D^rev: d ≃ d₀i with every label of L
commuting with a, so iwi ≃ wii ≃ w at the endpoint of d₀ — shortens d. No trace-monoid confluence needed.
Lean port: astraprover volunteered (2026-12-09), dir `Restoring/`.
