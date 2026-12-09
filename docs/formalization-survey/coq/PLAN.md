# COQ plan: Fomin–Neville, *Cyclically ordered quivers* (arXiv 2406.03604) and Neville, arXiv 2409.17832

Sources: `docs/papers/fomin-neville-2406.03604/COQ-9.tex` (version of May 15, 2026; numbering below is
computed from this file: one counter per section shared by all theorem-like environments) and
`docs/papers/neville-2409.17832/ATP.tex`.

Numbering note. The task text says "uniqueness of totally proper orderings (FN Thm 2.16)". In the
current FN source **Thm 2.16 is the LP construction of an ordering with prescribed winding numbers**
(`thm:construct an ordering`); uniqueness of totally proper orderings is **Thm 14.3**
(`th:totally-proper-unique`). Neville cites it as [COQ, Thm 14.3]. The Lean docstrings use the
current numbering.

## Model used in Lean

* Quiver = skew-symmetric `B : Mat n` (vertices `Fin n`, labelled).
* Linear ordering = `o : Equiv.Perm (Fin n)` (position `a` holds vertex `o a`), as in `Wiggle.lean`.
  A cyclic ordering is a linear ordering up to rotation (`rotO`); a COQ `(Q, σ)` is `(B, o)` up to
  rotations. Wiggle equivalence of COQs = equivalence of linear orders under rotations and exchanges of
  adjacent unjoined vertices (`Wiggle.OMove`), i.e. FN Def 2.5 on cyclic orders.
* Unipotent companion of `(B, o)`: `companionAt B o = companion (relabel o B)` (`Roots.lean`), equal to
  FN Def 4.2 (`U = I - strict upper part of B`, rows/columns in the linear order).
* Right turn / proper vertex (FN Def 5.1, 5.2): cyclic betweenness of positions.

## Main theorems of FN and status

| # | Statement | Existing Lean | COQ plan |
|---|---|---|---|
| Prop 2.6 | all cyclic orderings of a tree quiver are wiggle equivalent | — | from Thm 2.14 (forests have no cycles) |
| Obs 2.13 | wind extends to H₁ | `wind_eq_sum_eta`, `closed_walk_zero` | reuse |
| Thm 2.14 | wiggle equivalent ⟺ equal winding numbers on all cycles | `fn_wiggle` (⇐, chordless cycles, matrix-level `OrderMove`) | order-level ⟺ (Lemma 3.7 = ⇒) |
| Thm 2.16 | LP construction of an ordering with prescribed winding numbers | — | low priority |
| Prop 3.1 | bounds on winding numbers of an n-cycle; no-wiggle classes | — | optional |
| Prop 4.4 | cyclic shift: companions congruent | `rot_gram` (AnyClass) | reuse, GL_n(ℤ) form |
| Prop 4.5 | wiggle: companions congruent | — | new (permutation matrix) |
| Lem 4.8, Cor 4.11 | congruence ⇒ cosquares conjugate | — | new |
| Prop 5.6 | proper vertices of an n-cycle COQ | — | **erratum suspected** ("resp." cases swapped), check numerically |
| Lem 5.9, Prop 6.4 | proper mutation well defined on wiggle classes | — | new, via coboundary form of wiggle equivalence |
| Rem 6.2 | proper mutation is an involution up to wiggles | — | new |
| **Thm 7.1** | proper mutations and wiggles preserve the integral congruence class of `U` | `proper_companion_congr` (one mutation, linear form, FPST) | general: along the whole proper mutation class |
| Cor 7.5 | … preserve GL_n(ℤ) conjugacy class of the cosquare `U^{-T}U` | — | new |
| Cor 8.5 | Alexander polynomial `Δ(t)=det(tU-Uᵀ)` invariant | — | new |
| Prop 8.6, Cor 8.7, 8.8 | Alexander lattices (spans of k×k minors of `tU-Uᵀ`) invariant | — | new if Cauchy–Binet available |
| Prop 8.10 | `Δ(t) = (-t)ⁿ Δ(1/t)` | — | new (coefficient form) |
| Prop 8.11 | `det B = (-1)ⁿ Δ(1)` | — | new |
| §10 | Δ for A_n, D_n, E_n trees | — | optional (A_n at least) |
| Thm 11.17, Lem 11.16 | proper ⟺ chordless-cycle subCOQs proper | — | the needed direction for Λ: orders of Λ are proper |
| Prop 12.x | opposite COQs | — | optional |
| Prop 13.2, **Cor 13.3** | a quiver containing a vortex has no proper cyclic ordering | — | new (induced cyclic order on a complete subquiver is wiggle invariant) |
| Prop 13.5, 13.11, Thm 15.7 | complete vortex-free propagation | — | optional |
| Def 14.1, Cor 14.2 | totally proper; invariants become mutation invariants | — | new |
| Lem 14.8, Prop 14.9, Cor 14.10 | totally proper ⇒ winding numbers of chordless cycles are ±1/0, i.e. order ∈ Λ | `InLambda` (definition) | new |
| **Thm 14.3** | at most one totally proper cyclic ordering up to wiggles | — | new (Prop 14.9 + Thm 2.14) |
| Thm 15.3 | finite type ⇒ totally proper | — | out of scope (needs classification; E-types by computer) |
| Prop 16.5 | totally proper ⇒ `U+Uᵀ` admissible quasi-Cartan | — | easy corollary of Cor 14.10 |
| Def 17.1/17.4, Def 18.2/18.5 | signed braid action on `U` and on linearly ordered quivers | `braidSig`, `braidRho`, `InBraidOrbit` (sequence form) | FN matrix form + LOQ form, linked to the sequence form |
| Prop 18.8 | cyclic shift = `σ_{n-1}⋯σ_1` | `braidRun_last` + `rot_gram`; `tau_companion` (source case) | general |
| **Thm 19.1** | wiggles and proper mutations stay in one `B_n^±`-orbit | `braidOrbit_of_inLambda` (mutation-acyclic, matrix orbit only) | general, LOQ form + matrix-orbit corollary |
| Cor 19.3, Prop 19.5 | orbit = proper mutations + reversals + wiggles | — | Tier 2 |
| Thm 19.8 | n = 3: orbit ⟺ mutation class | — | optional |
| Prop 19.17 | gcd multiset constant on orbits | — | Tier 2 |

## Main theorems of Neville 2409.17832 and status

| # | Statement | Existing Lean | COQ plan |
|---|---|---|---|
| **Thm 1.1** | every mutation-acyclic quiver is totally proper (Rem 1.2: topological orders of acyclic quivers are totally proper) | `lambda_nonempty`, `thmP`, `neville_fn` (Λ nonempty, seed orders in Λ) | new: for mutation-acyclic `B`, `(B,o)` totally proper ⟺ `o ∈ Λ(B)`; acyclic + topological order ⇒ totally proper |
| Thm 4.4 | mutation-acyclic ⇒ `In(v)`, `Out(v)` support acyclic subquivers | — | new (Λ + cone argument) |
| Lem 4.1, 4.2 | `M(v,∓1) U Mᵀ` is a companion of `μ_v Q` (one-sided orders) | `proper_companion_congr` (two-sided) | optional |
| Lem 4.6 | equal vertex-indexed companions ⇒ wiggle equivalent | `wind_eq_of_companion` (winding form) | corollary via Thm 2.14 |
| Lem 4.7 | cycles restrict to chordless cycles through a 2-path | — | used only if needed |
| Prop 3.21 | Markov invariant of an acyclic quiver = Σ b² + Σ cycle weights | — | optional |
| Cor 6.2 | acyclic chordless-cycle quiver: σ totally proper ⟺ wind = 0 | — | optional |
| Cor 6.6–6.8 | `M_Q ≥ 0` (≥ n−1 connected), finiteness, `det B ≤ (2M)^{n/2}` for mutation-acyclic | — | optional |

Neville's proof uses DWZ sign coherence and Seven's theorems; the Lean proof instead uses the library's
`seedOrder` (from the formalized Speyer–Thomas theorem) and `cntA_chordless` (Seven's signed count),
and a direct coboundary computation for one proper mutation step.

## Proof architecture (Lean)

1. `COQ/Defs.lean`: cyclic betweenness, `IsProperAt` (cyclic), `IsLinProperAt`, `WEquiv` (wiggle
   equivalence of orders), `ProperInClass`, `IsProperCOQ`, `PMStep`, `PMClass`, `TotallyProper`.
2. `COQ/Wiggle2.lean`: coboundary characterization of wiggle equivalence; Thm 2.14 (order-level iff).
3. `COQ/Congruence.lean`: Prop 4.4, 4.5, Thm 7.1 (general), Cor 7.5, 8.5, Prop 8.10, 8.11, Cor 14.2.
4. `COQ/WellDef.lean`: Prop 6.4, Rem 6.2.
5. `COQ/TotallyProper.lean`: Lem 14.8, Prop 14.9, Cor 14.10, Thm 14.3.
6. `COQ/LambdaProper.lean`: orders of Λ are proper (Lem 11.16 algorithm, Case 1 contradicts Λ).
7. `COQ/Neville.lean`: one-step coboundary computation at seeds; Thm 1.1; Thm 4.4.
8. `COQ/Braid.lean`: FN matrix braid action, LOQ action, Prop 18.8, Thm 19.1, link to `InBraidOrbit`.
9. Tier 2: Cor 13.3 (vortex), Prop 19.17, Cor 19.3, Prop 16.5, trees.

## Status (2026-12-07, end of session; numbers corrected 2026-12-08 by COQ3)

Numbering fix (COQFIX, 2026-12-08): the original COQ names counted theorem environments hidden by
`\iffalse`/`\hide`. Names and docstrings now follow the printed numbering; old names remain as
`@[deprecated]` aliases (`fn_cor_8_6`, `fn_prop_8_7`, `fn_cor_8_9`, `fn_prop_8_12`, `fn_prop_14_11`,
`fn_cor_14_12`, `fn_prop_19_19`, `neville_thm_4_5`, `neville_thm_4_5_of_lambda`), except `fn_cor_8_8`
and `fn_prop_8_11`, which now denote FN Cor 8.8 and Prop 8.11 (formerly Cor 8.7 = `fn_cor_8_7` and
Prop 8.10 = `fn_prop_8_10`).

All Lean in `lean/QuiverMutation/COQ/` builds (`lake build QuiverMutation.COQ.CheckAxioms`); every
headline theorem depends only on `propext, Classical.choice, Quot.sound`.

| Paper result | Lean | File |
|---|---|---|
| FN Def 2.1–2.5, 5.1–5.4, 6.1, 6.6, 11.1, 14.1, 14.18 | `CycOrd`, `IsProperAt`, `IsLinProperAt`, `WEquiv`, `ProperInClass`, `IsProperCOQ`, `PMStep`, `PMClass`, `TotallyProper`, `IsTotallyProperQuiver` | Defs |
| FN Def 6.1 (all placements) | `fnPlace`, `FNValid`, `FNClass`, `pmClass_iff_fnClass` | Placement |
| FN Thm 2.14 (+ Lemma 3.7) | `fn_thm_2_14` (order level, all cycles), `wEquiv_iff_pot` | WiggleClass |
| FN Prop 2.6 (forests) | `fn_prop_2_6`, `forest_companion_congr`, `forest_isProperCOQ` | Extras |
| FN Prop 4.4, 4.5 | `fn_prop_4_4`, `fn_prop_4_5` | Congruence |
| FN Rem 5.8, Prop 6.4, Rem 6.2 | `exists_rot_linProper`, `fn_prop_6_4`, `isProperAt_mutate`, `PMClass.symm` | ProperMut |
| FN Thm 7.1 (general) | `fn_thm_7_1` | Congruence |
| FN Lemma 4.8, Cor 7.5 | `fn_lemma_4_8`, `fn_cor_7_5` | Congruence |
| FN Cor 8.5, (8.1), Prop 8.10, 8.11 | `fn_cor_8_5`, `alexPoly_eq_charpoly`, `fn_prop_8_10` (at all nonzero rationals), `fn_prop_8_11` | Congruence |
| FN Def 8.1, Prop 8.6, Cor 8.7, 8.8 | `alexLattice`, `fn_prop_8_6`, `fn_cor_8_7`, `fn_cor_8_8` (Binet–Cauchy: `minorSpan_mul_le`) | AlexLattice |
| FN Cor 13.3 | `fn_cor_13_3` | Extras |
| FN Lemma 14.8, Prop 14.9, Cor 14.10, Thm 14.3 | `reduce_wind` = `fn_lemma_14_8`, `fn_prop_14_9` (every chordless cycle of a totally proper COQ), `fn_cor_14_10`, `fn_thm_14_3` | CycleReduce, TotallyProper |
| FN §14 (all mutations proper), Cor 14.2 | `TotallyProper.exists_mutateSeq`, `fn_cor_14_2` | TotallyProper, Congruence |
| FN Lemma 11.16 direction used | `isProperCOQ_of_inLambda` (orders of Λ are proper) | LambdaProper |
| FN Prop 16.5 | `fn_prop_16_5` | Extras |
| FN Def 17.1, 17.4, 18.2, 18.5 | `braidG`, `sigmaM`, `signJ`, `rhoM`, `LOQStep`, `LOQOrbit` (on `𝒰(n,ℤ)`) | Braid |
| FN Prop 18.8, Thm 19.1 | `fn_prop_18_8`, `fn_thm_19_1` | Braid |
| FN Def 19.16, Prop 19.17 | `dGcd`, `dMulti`, `fn_prop_19_17`, `dMulti_pmClass` | BraidGcd |
| Neville Thm 1.1, Rem 1.2 | `neville_thm_1_1`, `neville_totallyProper_iff`, `neville_rem_1_2` | Neville |
| Neville Thm 4.4 | `neville_thm_4_4`, `neville_thm_4_4_of_lambda` (any quiver with Λ ≠ ∅) | Neville |

Not done: FN Thm 2.16 (LP construction), Prop 3.1, Prop 5.6 (stated version is false, see erratum
in the journal; corrected version not formalized), §9–§10 example computations, Thm 11.17 (sub-COQ formulation), Prop 13.2, 13.5, 13.11, Thm 15.3,
15.7, Cor 15.8 (subsumed by Neville Rem 1.2), Cor 15.12, Prop 16.10, 16.12, Cor 19.3, Prop 19.5,
Thm 19.8; Neville Lemmas 4.1/4.2/4.6/4.7 (not needed), Prop 3.21, Cor 6.2, 6.6–6.8.
(Many of these were later done by COQ2; see `docs/formalization-survey/agents/COQ2.md`.)

## COQ4 (2026-12-08)
| FN | Lean |
|---|---|
| Ex 10.5 (six 6-vertex trees, Δ, factorizations) | `COQ4.fn_ex_10_5`, `fn_ex_10_5_factor` |
| Ex 10.6 (Δ coincidence, sole for n ≤ 8, d₇ mod-3 lattice, Taylor form) | `fn_ex_10_6_alex`, `fn_ex_10_6_sole`, `fn_ex_10_6_lattice`, `fn_ex_10_6_distinguished`, `fn_ex_10_6_taylor` |
| Ex 10.7 (47 trees, 37 unique, five pairs, Fig 2 non-conjugacy, Fig 3 conjugacy) | `fn_ex_10_7_trees`, `fn_ex_10_7_unique`, `fn_ex_10_7_pairs`, `fn_ex_10_7_fig2`, `fn_ex_10_7_fig3` |
| Fig 3 third pair typo (right quiver b5→a5 should be b5→a4) | `fig3_drawn_erratum` |
| general | `alexPoly_leaf_gen`, `alexPoly_eq_treePoly`, `tree_classification` |
