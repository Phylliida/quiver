import QuiverMutation.COQ.Neville
import QuiverMutation.COQ.Congruence
import QuiverMutation.COQ.BraidGcd
import QuiverMutation.COQ.AlexLattice

/-!
# Numbering of results formalized in `COQ/`

The theorem numbers of [FN] cited in some original `COQ/` names were computed by counting
theorem-like environments that sit inside `\iffalse … \fi` or `\hide{…}` blocks of the source
`COQ-9.tex`. The numbering was recomputed skipping these blocks (script
`docs/formalization-survey/coq2/scripts/number.py`) and checked against the labels printed in the
arXiv PDF of the version of May 15, 2026.

Since 2026-12-08 (COQFIX, agent COQ3) the declarations in `COQ/` carry the correct numbers
(`QuiverMutation.COQ.fn_cor_8_5`, …), and the old names are `@[deprecated]` aliases, except
`fn_cor_8_8` and `fn_prop_8_11`, which now denote [FN, Cor 8.8] and [FN, Prop 8.11]. The aliases
formerly declared in this file (namespace `QuiverMutation.COQ2`) were removed because they would be
ambiguous with the corrected `COQ/` names whenever both namespaces are open.

| old `COQ/` name | correct number and current name |
|---|---|
| `fn_cor_8_6` | [FN, Cor 8.5], `fn_cor_8_5` |
| `fn_prop_8_7` | [FN, Prop 8.6], `fn_prop_8_6` |
| `fn_cor_8_8` | [FN, Cor 8.7], `fn_cor_8_7` |
| `fn_cor_8_9` | [FN, Cor 8.8], `fn_cor_8_8` |
| `fn_prop_8_11` | [FN, Prop 8.10], `fn_prop_8_10` |
| `fn_prop_8_12` | [FN, Prop 8.11], `fn_prop_8_11` |
| `reduce_wind` (docstring "Lemma 14.10") | [FN, Lemma 14.8], `fn_lemma_14_8` |
| `fn_prop_14_11` | [FN, Prop 14.9], `fn_prop_14_9` |
| `fn_cor_14_12` | [FN, Cor 14.10], `fn_cor_14_10` |
| `IsTotallyProperQuiver` (docstring "Def 14.20") | [FN, Def 14.18] |
| `dGcd`, `dMulti` (docstring "Def 19.18") | [FN, Def 19.16] |
| `fn_prop_19_19` | [FN, Prop 19.17], `fn_prop_19_17` |
| `neville_thm_4_5` | [Ne, Thm 4.4], `neville_thm_4_4` |
| `PMClass` (docstring "Def 6.7") | [FN, Def 6.6] |
| `alexPoly_eq_charpoly` (docstring "(8.2)") | [FN, (8.1)] |
| docstring "Lemma 19.20", "Obs 19.17" | [FN, Lemma 19.18], [FN, Obs 19.15] |

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (May 15, 2026).
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.
-/
