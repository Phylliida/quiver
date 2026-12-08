import QuiverMutation.TangNP.Cost

/-!
# Strong NP-hardness of quiver mutation equivalence (Tang, Theorem `thm:strong-np`)

Tang, *Undecidability of quiver mutation equivalence* (hexagon:2611.00163; source
`docs/papers/tang-2611.00158v2`), Theorem `thm:strong-np`: "Mutation equivalence up to simultaneous
permutation is NP-hard on pairs of even skew-symmetric integer matrices of order `N` whose entries have
magnitude `O(N³)`. The reduction is polynomial also when the matrix entries are given in unary."
Proof: §9 ("Exact cover and strong NP-hardness"), a reduction from Exact Cover by 3-Sets (X3C), which
is NP-complete (Garey–Johnson SP2; a literature input, not formalized here).

**`tang_strong_np`** bundles the formalized content: Tang's reduction `tangReduce` (a computable function
from X3C instances to pairs of integer matrices) is a many-one reduction from X3C to mutation equivalence
up to relabelling (`MutEquiv`, `ReflClass.lean`); its outputs are even skew-symmetric; the order is linear
and the entries are `O(N³)` (so polynomial in unary); and, in the step-counting model of
`DecideCost.lean`, the program `tangReduceC` computes it in `O((m₀ + K + 1)³)` steps, with output of
unary size `O((m₀ + K + 1)⁵)`.

The pieces (all without axioms beyond the standard three):
* correctness: `tangReduce_correct` (from `X3C.main_yes`, `X3C.main_no`);
* Tang's exact order `N = m + 21K + 12` (`tangReduce_order_main`) and entry bound
  `max{a²K/2, 2aKM, G}` (`X3C.X_entry_le`, `X3C.Y_entry_le`); Tang's YES word of length `2K + 5`
  (`X3C.coverWord_length`, `X3C.run_coverWord`);
* the NO direction runs through Prop 7.1 with permuted frozen indices (`unfreeze_forward_perm`), the
  row-gcd classes (`X3C.classes`), the multipartite growth argument (`GF.gmutate_U/O/I`), the block
  argument (`excursion`), the cube bookkeeping (`tracked_closed`), Tang's defect formula (`ell_Psi`) and
  the ping-pong (`pingpong`), assembled in `no_direction`.
-/

namespace TangNP

open QuiverMutation

/-- **Tang, Theorem `thm:strong-np`** (formal content): Tang's reduction from Exact Cover by 3-Sets is a
polynomial-time many-one reduction to mutation equivalence up to simultaneous relabelling, with even
skew-symmetric outputs of linear order and entries `O(N³)`. -/
theorem tang_strong_np :
    -- many-one reduction: exact cover ⇔ mutation equivalent up to relabelling
    (∀ I : X3C, I.HasExactCover ↔ MutEquiv (tangReduce I).2.1 (tangReduce I).2.2) ∧
    -- even skew-symmetric integer matrices
    (∀ I : X3C, IsSkew (tangReduce I).2.1 ∧ IsSkew (tangReduce I).2.2) ∧
    (∀ I : X3C, (∀ i j, Even ((tangReduce I).2.1 i j)) ∧ ∀ i j, Even ((tangReduce I).2.2 i j)) ∧
    -- order linear in the instance size
    (∀ I : X3C, (tangReduce I).1 ≤ I.sets.length + 23 * I.q + 20) ∧
    -- entries of magnitude `O(N³)`
    (∀ (I : X3C) (i j : Fin (tangReduce I).1),
      |(tangReduce I).2.1 i j| ≤ 400 * ((tangReduce I).1 : ℤ) ^ 3 ∧
        |(tangReduce I).2.2 i j| ≤ 400 * ((tangReduce I).1 : ℤ) ^ 3) ∧
    -- polynomial running time in the `Costed` model
    (∀ I : X3C, (tangReduceC I).val = (toRows (tangReduce I).2.1, toRows (tangReduce I).2.2) ∧
      (tangReduceC I).cost ≤ 100000 * (I.sets.length + I.q + 1) ^ 3) ∧
    -- polynomial output size with entries in unary
    (∀ I : X3C, unarySize (toRows (tangReduce I).2.1) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5 ∧
      unarySize (toRows (tangReduce I).2.2) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5) :=
  ⟨tangReduce_correct, tangReduce_skew, tangReduce_even, tangReduce_order, tangReduce_entry_le_N,
    fun I => ⟨tangReduceC_val I, tangReduceC_cost I⟩, unarySize_le⟩

end TangNP
