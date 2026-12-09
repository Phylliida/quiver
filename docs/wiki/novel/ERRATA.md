# Errata found

Errors in published or circulated work, found while formalizing. Full statements, counterexamples and Lean names:
`docs/formalization-survey/BBH-ERRATA.md`. All counterexamples below are **[Lean]** unless marked otherwise.

| paper | item | what is wrong | Lean |
|---|---|---|---|
| Beineke–Brüstle–Hille, *Cluster-cyclic quivers with three vertices and the Markov equation* | Introduction | m₊(x, m₋(x,y)) = y fails at (10, 3) | `BBH.bbh_erratum` |
| same | Thm 4.2 d), 3rd sentence | (3,0,0) ∈ V(9): smooth point with a finite (6-point) orbit in a non-compact component | `BBH.bbh_thm_4_2d_false` |
| same | Thm 4.2 e) | same point: finite orbit outside compact components and singular part | `BBH.bbh_thm_4_2e_false` |
| same | Thm 5.1 a) | uniqueness fails: t₀ = (2cosh 1, 2cosh(√2−1), 2cosh √2) has two points of F in its orbit closure (corrected version proved) | `BBH.bbh_thm_5_1a_false`, `bbh_thm_5_1a` |
| Fomin–Neville, *Cyclically ordered quivers* | Prop 5.6 (`prop:n-cycle proper vertices`) | the "resp." cases are swapped in both halves; refuted on the oriented 3-cycle; corrected version proved | `COQ2.fn_prop_5_6_as_printed_false`, `fn_prop_5_6` |
| same (Fomin–Neville) | Fig `9-vertex-trees-3`, third pair, right quiver | figure typo: as drawn (b5 → a5) the tree has Δ = t⁹ − t⁸ − t⁷ + 4t⁶ − …, not the displayed polynomial; b5 should be attached to a4 | `COQ4.fig3_drawn_erratum` (as-drawn tree); corrected pair in `fn_ex_10_7_fig3` |
| Fomin–Pylyavskyy–Shustin–Thurston, *Morsifications and mutations* | Rem 12.3 | Q(Φ(D)) ≠ Q(D) in general (FPST's own Fig 27/28); correct: Q(Φ₁(D)) = Q(D), Q(Φ(D)) = μ_S Q(D) | `FPSTConj.ScanDivide.quiver_qequiv_phi1` (correct form) |
| same | Fig `4-lines-quivers` | one leaf arrow drawn reversed (typo; mutation class unaffected) | **[num]** |
| Derksen–Weyman–Zelevinsky, *QPs and their representations I* | Prop 4.15 (`pr:reduced-2-acyclic`), "if" | false for mixed-orientation collections: D = 1 but the reduced part keeps a 2-cycle (presumably an imprecision; rank form proved) | `QP.dwz_prop_4_15_if_false`, `QP.reduced_twoAcyclic_iff` |
| our `writeup/acyclicity.tex` (~l.467) | FN small pair | the "proper cyclic order" of Q used there is not in Λ(Q) | `FNPair.smallQ_not_inLambda` |

Also corrected along the way: Fomin–Neville theorem numbering in our own Lean (COQ's §8/§14/§19 numbers were off by
counting `\iffalse` environments; fixed in `COQ/`), and a wrong citation (Derksen–Owen §2.3 → §1.3, queued).
