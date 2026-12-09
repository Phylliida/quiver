# Errata in Beineke–Brüstle–Hille, *Cluster-cyclic quivers with three vertices and the Markov equation* (Algebr. Represent. Theory 14 (2011); arXiv math/0612213)

Found while formalizing the paper (formalization survey, agents BBH/BBH2, 2026-12-07). Each item is
**proved in Lean** (standard axioms only) in `lean/QuiverMutation/BBH/`. The main classification results
(Thms 1.1, 1.2, Cor 1.3, Lemmas 2.1–5.2, Thm 4.2 a)–c), Thm 5.1 b)) are correct and formalized.

| # | claim in the paper | status | counterexample | Lean |
|---|---|---|---|---|
| 1 | Introduction: m₊(x, m₋(x, y)) = y | false | (x, y) = (10, 3): m₊(10, m₋(10, 3)) ≥ 10 (it is m₋ that returns 3) | `bbh_erratum` |
| 2 | Thm 4.2 d), 3rd sentence: all orbits in a non-compact connected component have a sequence of elements converging to infinity | false | (3, 0, 0) ∈ V(9): smooth (gradient (6,0,0)), orbit = the 6 points (±3,0,0) up to permutation, component not compact | `bbh_thm_4_2d_false` |
| 3 | Thm 4.2 e): all finite orbits lie in the compact components or the singular part | false | same point (3, 0, 0) ∈ V(9); the paper's own Cor 1.3(1) lists the finite orbits (x, 0, 0) | `bbh_thm_4_2e_false` |
| 4 | Thm 5.1 a): every real cluster-cyclic triple has a *unique* point of F in the closure of its orbit | uniqueness false | t₀ = (2cosh 1, 2cosh(√2−1), 2cosh √2), C = 4: both (2,2,2) and (2cosh 1, 2cosh 1, 2) ∈ F lie in the orbit closure | `bbh_thm_5_1a_false`, `two_F_points_in_closure` |

Corrected version of Thm 5.1 a) (`bbh_thm_5_1a`): existence holds for every real cluster-cyclic triple; if
C < 4 or the triple is integral, the point lies in the orbit and is the unique point of F in the closure.

Readings chosen where the paper is vague (see `docs/formalization-survey/agents/BBH.md`): "smooth manifold" =
every point regular with a chart; "cone singularity" = nondegenerate indefinite quadratic part; Lemma 4.1 c)
quadrant claim proved for z > 2 (for z < −2 the components lie in the mixed quadrants); Thm 1.2 (5) read with
the §5 domain F (z′ ≥ 2) — the literal statement fails on cluster-acyclic triples, e.g. the orbit of (5,5,25)
contains (0,−5,−5) and (5,−5,−25).

## Our own writeup (found by agent FNP, 2026-12-07)

`writeup/acyclicity.tex` ~l.467 (Fomin–Neville small pair): the "proper cyclic order" used for Q there is **not** an
order in Λ(Q) (`FNPair.smallQ_not_inLambda`); every Λ(Q)-companion has cosquare characteristic polynomial
x⁴+9x³+16x²+9x+1 vs Q′'s x⁴+17x³+17x+1 (computation, not formalized), so no Λ-companion of Q is congruent to Q′'s.
The sentence should be qualified accordingly.

## Fomin–Neville, *Cyclically ordered quivers* (arXiv 2406.03604, `COQ-9.tex`) — found by agent COQ (2026-12-07)

`prop:n-cycle proper vertices` (Prop 5.6; source l.2263): the "resp." cases are swapped in both halves. Lean
(`lean/QuiverMutation/COQ2/`, agent COQ2): the library's `wind`, `r`, `ℓ` match FN's definitions exactly
(`wind_eq_desc`: wind = #descents − ℓ); under them all four printed clauses are refuted on the oriented 3-cycle
(`fn_prop_5_6_as_printed_false`), and the corrected statement is proved (`fn_prop_5_6`):
- wind < r−1 ⇒ every v_i with v_{i−1} → v_i is proper in the wiggle class;
- wind > 1−ℓ ⇒ every v_i with v_{i−1} ← v_i is proper;
- wind = r−1 ⇒ no v_i with v_{i−1} → v_i → v_{i+1} is proper;
- wind = 1−ℓ ⇒ no v_i with v_{i−1} ← v_i ← v_{i+1} is proper.
The commented-out line just below the proposition in the source states this pairing. (FN Ex 6.3 shows, for arrows
a→b, b→c, that the order (a,b,c) is proper at all three vertices; the oriented 3-cycle in its own order is the
counterexample to the printed version.) FN Prop 11.14 (symmetric) is unaffected.

Numbering (agent COQ2, checked against `paper.pdf` labels): in the current source, Thm 2.16 is the LP construction and
uniqueness of totally proper orderings is Thm 14.3; COQ's §8/§14/§19 numbers were off (8.6–8.12 → 8.5–8.11,
14.10–14.12 → 14.8–14.10, Def 14.20 → 14.18, Def 19.18 → 19.16, 19.19 → 19.17, Conj 12.10 → 12.9); Neville's
"Cor 7.x" are Cor 6.x and "Thm 4.5" is Thm 4.4.

Figure typo (agent COQ4, coordinator re-checked with sympy): `fig:9-vertex-trees-3`, third pair, right quiver
(source ~l.4712). As typeset (top path a1→a2→a3→a4→a5; b2→a2, b3→a3, b4→b3, b5→a5 — the last bullet of the bottom
row has `\arrow[u]`), the tree has Δ = t⁹ − t⁸ − t⁷ + 4t⁶ − 7t⁵ + 7t⁴ − 4t³ + t² + t − 1, which is not the displayed
t⁹ − t⁸ − 2t⁷ + 6t⁶ − 10t⁵ + 10t⁴ − 6t³ + 2t² + t − 1 and is unique among the 47 nine-vertex trees. With b5 attached
to a4 (`\arrow[ul]`) one gets exactly the displayed Δ and the true collision partner of the left tree. All other
§10 counts (6/11/23/47 trees, one collision for n ≤ 8, 37 unique + 5 pairs at n = 9) check out.

## Fomin–Pylyavskyy–Shustin–Thurston, *Morsifications and mutations* (arXiv 1711.10598, `fpst14.tex`)

- Figure typo (agent FPC): `fig:4-lines-quivers`, third quiver (source l.2756): one leaf arrow is drawn reversed
  (region (60,90) → node (60,120)); it violates FPST's orientation rule in either global orientation. Correct:
  `\put(60,117){\red{\vector(0,-1){22}}}`. Mutation class unaffected.
- Rem 12.3 (agent FPCONJ): "Q(Φ(D)) = Q(D)" is false as stated (FPST's own Fig 27/28 example fails, even up to
  isomorphism and reversal). Correct version: with the node at level l sent to σ_l τ_l (l odd) / τ_l σ_l (l even),
  Q(Φ₁(D)) = Q(D) exactly, and Q(Φ(D)) = μ_S Q(D) with S = node faces at even levels. FPST's theorems only use
  mutation equivalence (Prop 6.12), so they stand. Details: `docs/formalization-survey/fpst-conj/PROOF.md`.

## Derksen–Weyman–Zelevinsky, *Quivers with potentials and their representations I* (Selecta 2008, arXiv 0704.0649)

`pr:reduced-2-acyclic` (Prop 4.15; source l.1716), the "if" direction, is false as literally stated (agent SMALL1,
`QP.dwz_prop_4_15_if_false`, `lean/QuiverMutation/QP3/Reduced.lean`; coordinator re-checked by hand). DWZ allow any
maximal collection {a_k, b_k} of arrows with b_k a_k a cyclic 2-path, including mixed orientations. Quiver 1 ⇄ 2 with
a₁, a₂ : 1 → 2, b₁, b₂ : 2 → 1, S = (a₁+a₂)(b₁+b₂), collection {(a₁,b₁), (b₂,a₂)}: D = det[[1,0],[0,1]] = 1 ≠ 0,
but S⁽²⁾ has rank 1, so the reduced part keeps the 2-cycle. Presumably the intended statement requires consistently
oriented collections; the correct rank form is proved as `QP.reduced_twoAcyclic_iff`. (The D-form with consistent
orientation and part 2, the regular map H, are not formalized.)
