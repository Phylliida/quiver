import QuiverMutation.COQ.Neville
import QuiverMutation.COQ.Congruence
import QuiverMutation.COQ.BraidGcd
import QuiverMutation.COQ.AlexLattice

/-!
# Correctly numbered aliases for results formalized in `COQ/`

The theorem numbers of [FN] cited in some `COQ/` names were computed by counting theorem-like
environments that sit inside `\iffalse … \fi` or `\hide{…}` blocks of the source `COQ-9.tex`. The
numbering below was recomputed skipping these blocks (script
`docs/formalization-survey/coq2/scripts/number.py`) and checked against the labels printed in the
arXiv PDF of the version of May 15, 2026.

| `COQ/` name | correct number |
|---|---|
| `fn_cor_8_6` | [FN, Cor 8.5] |
| `fn_prop_8_7` | [FN, Prop 8.6] |
| `fn_cor_8_8` | [FN, Cor 8.7] |
| `fn_cor_8_9` | [FN, Cor 8.8] |
| `fn_prop_8_11` | [FN, Prop 8.10] |
| `fn_prop_8_12` | [FN, Prop 8.11] |
| `reduce_wind` (docstring "Lemma 14.10") | [FN, Lemma 14.8] |
| `fn_prop_14_11` | [FN, Prop 14.9] |
| `fn_cor_14_12` | [FN, Cor 14.10] |
| `IsTotallyProperQuiver` (docstring "Def 14.20") | [FN, Def 14.18] |
| `dGcd`, `dMulti` (docstring "Def 19.18") | [FN, Def 19.16] |
| `fn_prop_19_19` | [FN, Prop 19.17] |
| `neville_thm_4_5` | [Ne, Thm 4.4] |

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (May 15, 2026).
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.
-/

namespace QuiverMutation.COQ2

open QuiverMutation QuiverMutation.COQ

/-- **[FN, Cor 8.5]** The Alexander polynomial is invariant under cyclic shifts, wiggles and proper
mutations: it is constant on the proper mutation class. -/
alias fn_cor_8_5 := COQ.fn_cor_8_6

/-- **[FN, Prop 8.6]** If the cosquares of the unipotent companions of two linearly ordered quivers
are conjugate in `GL(n, ℤ)`, then their Alexander lattices coincide. -/
alias fn_prop_8_6 := COQ.fn_prop_8_7

/-- **[FN, Cor 8.7]** The Alexander lattices of a COQ do not depend on the choice of a compatible
linear order. -/
alias fn_cor_8_7 := COQ.fn_cor_8_8

/-- **[FN, Cor 8.8]** Alexander lattices of COQs are invariant under wiggles and proper mutations. -/
alias fn_cor_8_8 := COQ.fn_cor_8_9

/-- **[FN, Prop 8.10]** `Δ(t) = (-t)ⁿ Δ(t⁻¹)` (stated at every nonzero rational `t`). -/
alias fn_prop_8_10 := COQ.fn_prop_8_11

/-- **[FN, Prop 8.11]** `det(B_Q) = (-1)ⁿ Δ_Q(1)`. -/
alias fn_prop_8_11 := COQ.fn_prop_8_12

/-- **[FN, Lemma 14.8]** Removing an interior vertex of a chordless cycle by a proper mutation
(winding number bookkeeping). -/
alias fn_lemma_14_8 := COQ.reduce_wind

/-- **[FN, Prop 14.9]** (for every chordless cycle of a totally proper COQ): a chordless cycle in a
totally proper COQ has winding number `1` if it is forward oriented, `-1` if it is backward oriented,
and `0` otherwise. -/
alias fn_prop_14_9 := COQ.fn_prop_14_11

/-- **[FN, Cor 14.10]** A totally proper ordering lies in `Λ(B)`. -/
alias fn_cor_14_10 := COQ.fn_cor_14_12

/-- **[FN, Prop 19.17]** If two unipotent upper triangular matrices lie in the same `B_n^±`-orbit,
then `𝐝(U) = 𝐝(U')`. -/
alias fn_prop_19_17 := COQ.fn_prop_19_19

/-- **[Ne, Thm 4.4]** If `Q` is mutation-acyclic and `v` is a vertex, the subquiver supported on
`Out(v)` (resp. `In(v)`) contains no oriented cycle. -/
alias neville_thm_4_4 := COQ.neville_thm_4_5

/-- **[Ne, Thm 4.4]** for every quiver with `Λ(B) ≠ ∅`. -/
alias neville_thm_4_4_of_lambda := COQ.neville_thm_4_5_of_lambda

end QuiverMutation.COQ2
