# FPST divide quivers: data (agent FPC, 2026-12-07)

Scripts: `docs/formalization-survey/fpst/scripts/` (exact integer/rational arithmetic; Python with sympy for
polynomials). Raw data: `docs/formalization-survey/fpst/data/*.json`. Lean: `lean/QuiverMutation/FPSTData/`.
Reproduce: `python3 check_catalogue.py` (catalogue + all checks, ~1 min), `python3 run_deciders.py 1800 48`,
`python3 no_cert_search.py`, `python3 walks.py 12 25`, `python3 qh_pairs.py <max_mu> [<min_mu>]`,
`python3 make_data_md.py`, `python3 dfamily_check.py`, `python3 gen_instances_lean.py`.

## 1. Construction and checks against the papers

* `divides.py`: a divide is a set of polylines with rational vertices; the planar arrangement, the cell structure
  of the body `I(D)`, the A'Campo–Gusein-Zade diagram (FPST Def. 3.1; region–node edges = corners of the region's
  boundary walk, so double edges appear when a closure is not simply connected) and the quiver `Q(D)` (FPST
  Def. 4.2, orientation node → (+) → (−) → node) are computed exactly. Each divide is also checked internally:
  FPST Lemma 4.5 (`ν = ρ + ι − 1`), `μ = nodes + regions`, `r = intervals + 2·circles`, `δ = nodes + circles`
  and FPST Prop. 4.7 (`μ = n`, `r = n − rank B + 1`, `δ = n − rank B / 2`).
* `pictures.py`: an interpreter of the LaTeX `picture` code of `fpst14.tex` (`\qbezier` sampled at rational
  parameters, `\line`, `\circle` via the rational parametrisation, `\savebox`/`\usebox` tiles with `\makebox(0,0)`
  centring, `\circle*` dots with the `%nodes`/`%regions` comments, `\vector` arrows, `\circledplus/\circleddash`
  labels). Every divide drawn in FPST is turned into polylines and its quiver computed.
* `generators.py`: Lissajous divides (FPST Def. 16.1: black squares of a `(b−1)×(a−1)` checkerboard replaced by
  crossings, white squares keep their outer sides), alternating wiring diagrams (Def. 16.3), the `A_n`/`D_n`
  divides of FPST Prop. 18.7 (two-strand chains, plus one transversal line for `D_n`).
* `fences.py`: Casals' plabic-fence quivers `Q(𝔾)` of positive braid words (Casals Def. 4.6) with the descent
  grading `d_𝔾` (Casals §4.6), and graded mutation with balanced cancellation (Casals Def. 2.13).
* `euler.py`: Casals' `E(t)` (Prop. 3.6), `det E(t)`, invariant factors of `coker E(t)` over `Q[t]`, `F_2[t]`,
  `F_3[t]`; divide quivers use Casals' grading `d_D` (§6.4: (+) → (−) arrows of degree 1, others 0).

**Catalogue** (264 quivers): Lissajous `(a,b)` with both colourings and wiring diagrams for `(a−1)(b−1) ≤ 30`;
`A_1 … A_12`, `D_4 … D_12` divides (all positions of the line); all divides drawn in FPST Figs. 1, 2, 4, 5, 6, 7, 9, 12, 13, 27, 47 and others (`fig:4-lines`, `fig:x^4-y^4=0`, `fig:morsification-or-not`, `fig:divides-quasihom` (26),
`fig:divides-D5-D6-E7` (7), `fig:divides-non-quasihom`, `fig:divides-two-transversal cusps`, `fig:non-partitions`,
`fig:E6-morsifications`, `fig:4-lines-quivers`, `fig:counterexample-balke-kaenders`, `fig:divides-lissajous` (8),
`fig:divides-wiring`, `fig:morsifications-An`, `fig:morsifications-Dn`, `fig:link-equivalent=>mutation-equivalent`,
`fig:transforming-into-scannable`, `fig:isotopic-scanning`, `fig:link-scannable`); Casals Fig. 1 (Lissajous (5,4),
from the TikZ macro `\LissajousFiveFourQuiverPicture`); Casals' fences for the torus braids `T(p,q)` with
`(p−1)(q−1) ≤ 30`, the braids of Casals Ex. 7.3–7.4 (`D_11`, `Z_11`, `D_12`, `Z_12`) and Kalman's knots
`13n981`, `13n1104` (Casals Rem. 7.6).

**Result of the checks** (`data/check_catalogue.out`):
* all 260 quivers with a known singularity have `n = μ`, `n − rank B + 1 = r`, `n − rank B/2 = δ` **and**
  `det E(t) = Δ(t)` (the characteristic polynomial of the monodromy: Brieskorn–Milnor–Orlik formula for `x^a + y^b`,
  Casals Table `tab:main` / eq. (D) otherwise), for divides with Casals' grading `d_D` and for fences with `d_𝔾`;
  all divides pass FPST Lemma 4.5 and Prop. 4.7;
* Casals' remark for `D_12`/`Z_12`: both `coker E(t) ⊗ Q ≅ Q[t]/(t−1) ⊕ Q[t]/(t^11−1)` ✓; `D_11`: `Φ1Φ4Φ20`,
  `Z_11`: `Φ1Φ3Φ15` ✓.

**Drawn quivers and AG diagrams** (geometric identification of the drawn dots with nodes/regions):

| figure | result |
|---|---|
| FPST `fig:E6-morsifications` (2 quivers) | computed `Q(D)` = drawn quiver (up to global reversal), node/region markers agree |
| FPST `fig:4-lines-quivers` (4 quivers) | 3 identical; **3rd quiver: one arrow drawn reversed** (see below) |
| FPST `fig:link-equivalent=>mutation-equivalent` (2 quivers, separate pictures) | isomorphic (up to reversal) |
| FPST `fig:counterexample-balke-kaenders` | FPST's claim `Q(D_1) ≅ Q(D_2)` holds |
| FPST `fig:A3-ACGZ`, `fig:E6-ACGZ` (4 AG diagrams) | identical, colours agree (up to `⊕↔⊖`) |
| FPST `fig:AG-multiple-edges` | isomorphic (as coloured multigraph, both double edges) to the computed AG diagram of `fig:non-partitions`(a) |
| Casals Fig. 1 (Lissajous (5,4), `Gr(4,9)` quiver) | identical |

**The reversed arrow (figure typo).** FPST `fig:4-lines-quivers`, third quiver (divide of
`(x^2 − (y − 1.2t)^2)(x^2 + y^2 − t^2) = 0`; `fpst14.tex` line 2756): drawn `\put(60,93){\red{\vector(0,1){22}}}`,
i.e. an arrow from the region dot `(60,90)` to the node dot `(60,120)` (the crossing of the two lines above the
circle). The computed quiver has `node (60,120) → region (60,90)`. This is not a global-reversal artefact: in the
drawn quiver the same region `(60,90)` receives arrows from the nodes `(50.4,81.6)` and `(69.6,81.6)`, so the
drawn arrows at this region violate FPST's rule `● → ⊕ → ⊖ → ●` in either global orientation; all other 13 drawn
arrows agree with `Q(D)`. The arrow should read `\put(60,117){\red{\vector(0,-1){22}}}`. (It is a leaf arrow, so
the mutation class is unaffected.)

## 2. Mutation-acyclicity (deciders)

`run_deciders.py` runs the project decider `mutation_acyclic.py` (exact; YES answers carry certificates re-checked
independently; NO answers rest on Theorem D of the project write-up) on one representative per isomorphism class
up to reversal (124 classes), 30 min per class. 65 YES, 8 NO, 51 TIMEOUT. `no_cert_search.py` looked for
Beineke–Brüstle–Hille/Buan–Marsh–Reiten NO-certificates (a full 3-vertex subquiver that is a cyclic triangle with
weights `≥ 2` and Markov constant `≤ 4`) along random mutation walks (4000 walks × 40 steps, entries `≤ 50`) for the
NO/TIMEOUT classes: none found.

| singularity | μ | r | δ | Δ(t) | quivers (classes up to iso/reversal) | det E(t)=Δ | mutation-acyclic | acyclic representative |
|---|---|---|---|---|---|---|---|---|
| A1 | 1 | 2 | 1 | Φ1 | 2 quivers, 1 classes | yes | YES | A1 |
| x^2+y^2 | 1 | 2 | 1 | Φ1 | 7 quivers, 1 classes | yes | YES | A1 |
| A2 | 2 | 1 | 1 | Φ6 | 1 quivers, 1 classes | yes | YES | A2 |
| x^3+y^2 | 2 | 1 | 1 | Φ6 | 4 quivers, 1 classes | yes | YES | A2 |
| A3 | 3 | 2 | 2 | Φ1Φ4 | 2 quivers, 1 classes | yes | YES | A3 |
| x^4+y^2 | 3 | 2 | 2 | Φ1Φ4 | 7 quivers, 2 classes | yes | YES | A3 |
| A4 | 4 | 1 | 2 | Φ10 | 1 quivers, 1 classes | yes | YES | A4 |
| D4 | 4 | 3 | 3 | Φ1^2Φ3 | 2 quivers, 2 classes | yes | YES | D4 |
| x^3+y^3 | 4 | 3 | 3 | Φ1^2Φ3 | 7 quivers, 2 classes | yes | YES | D4 |
| x^5+y^2 | 4 | 1 | 2 | Φ10 | 4 quivers, 2 classes | yes | YES | A4 |
| A5 | 5 | 2 | 3 | Φ1Φ3Φ6 | 2 quivers, 1 classes | yes | YES | A5 |
| D5 | 5 | 2 | 3 | Φ1Φ8 | 4 quivers, 2 classes | yes | YES | D5 |
| x^6+y^2 | 5 | 2 | 3 | Φ1Φ3Φ6 | 7 quivers, 2 classes | yes | YES | A5 |
| A6 | 6 | 1 | 3 | Φ14 | 1 quivers, 1 classes | yes | YES | A6 |
| D6 | 6 | 3 | 4 | Φ1^2Φ5 | 6 quivers, 3 classes | yes | YES | D6 |
| E6 | 6 | 1 | 3 | Φ6Φ12 | 8 quivers, 2 classes | yes | YES | E6 |
| x^4+y^3 | 6 | 1 | 3 | Φ6Φ12 | 5 quivers, 3 classes | yes | YES | E6 |
| x^7+y^2 | 6 | 1 | 3 | Φ14 | 3 quivers, 2 classes | yes | YES | A6 |
| A7 | 7 | 2 | 4 | Φ1Φ4Φ8 | 4 quivers, 1 classes | yes | YES | A7 |
| D7 | 7 | 2 | 4 | Φ1Φ4Φ12 | 3 quivers, 3 classes | yes | YES | D7 |
| E7 | 7 | 2 | 4 | Φ1Φ9 | 2 quivers, 2 classes | yes | YES | E7 |
| x^8+y^2 | 7 | 2 | 4 | Φ1Φ4Φ8 | 5 quivers, 2 classes | yes | YES | A7 |
| A8 | 8 | 1 | 4 | Φ6Φ18 | 2 quivers, 1 classes | yes | YES | A8 |
| D8 | 8 | 3 | 5 | Φ1^2Φ7 | 4 quivers, 4 classes | yes | YES | D8 |
| x^5+y^3 | 8 | 1 | 4 | Φ15 | 8 quivers, 4 classes | yes | YES | E8 |
| x^9+y^2 | 8 | 1 | 4 | Φ6Φ18 | 2 quivers, 1 classes | yes | YES | A8 |
| A9 | 9 | 2 | 5 | Φ1Φ5Φ10 | 2 quivers, 1 classes | yes | YES | A9 |
| D9 | 9 | 2 | 5 | Φ1Φ16 | 4 quivers, 4 classes | yes | YES | D9 |
| x^10+y^2 | 9 | 2 | 5 | Φ1Φ5Φ10 | 4 quivers, 1 classes | yes | YES | A9 |
| x^4+y^4 | 9 | 4 | 6 | Φ1^3Φ2^2Φ4^2 | 20 quivers, 5 classes | yes | NO | - |
| A10 | 10 | 1 | 5 | Φ22 | 1 quivers, 1 classes | yes | YES | A10 |
| D10 | 10 | 3 | 6 | Φ1^2Φ3Φ9 | 7 quivers, 5 classes | yes | YES | D10 |
| x^11+y^2 | 10 | 1 | 5 | Φ22 | 2 quivers, 1 classes | yes | YES | A10 |
| x^6+y^3 | 10 | 3 | 6 | Φ1^2Φ2^2Φ3Φ6^2 | 11 quivers, 3 classes | yes | NO | - |
| A11 | 11 | 2 | 6 | Φ1Φ3Φ4Φ6Φ12 | 2 quivers, 1 classes | yes | YES | A11 |
| D11 | 11 | 2 | 6 | Φ1Φ4Φ20 | 7 quivers, 6 classes | yes | YES | D11 |
| Y11_T255 | 11 | 2 | 6 | Φ1Φ2^2Φ10^2 | 2 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| Z11 | 11 | 2 | 6 | Φ1Φ3Φ15 | 1 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^12+y^2 | 11 | 2 | 6 | Φ1Φ3Φ4Φ6Φ12 | 4 quivers, 1 classes | yes | YES | A11 |
| A12 | 12 | 1 | 6 | Φ26 | 1 quivers, 1 classes | yes | YES | A12 |
| D12 | 12 | 3 | 7 | Φ1^2Φ11 | 7 quivers, 7 classes | yes | YES | D12 |
| Z12 | 12 | 3 | 7 | Φ1^2Φ11 | 1 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^5+y^4 | 12 | 1 | 6 | Φ10Φ20 | 7 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^7+y^3 | 12 | 1 | 6 | Φ21 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^8+y^3 | 14 | 1 | 7 | Φ6Φ12Φ24 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^6+y^4 | 15 | 2 | 8 | Φ1Φ3Φ4Φ6Φ12^2 | 16 quivers, 8 classes | yes | undecided (decider timeout 30 min) | - |
| Wstar11 | 16 | 1 | 8 | Φ12Φ26 | 1 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^5+y^5 | 16 | 5 | 10 | Φ1^4Φ5^3 | 5 quivers, 3 classes | yes | undecided (decider timeout 30 min) | - |
| x^9+y^3 | 16 | 3 | 9 | Φ1^2Φ3Φ9^2 | 4 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^10+y^3 | 18 | 1 | 9 | Φ6Φ15Φ30 | 2 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^7+y^4 | 18 | 1 | 9 | Φ14Φ28 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^11+y^3 | 20 | 1 | 10 | Φ33 | 2 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^6+y^5 | 20 | 1 | 10 | Φ10Φ15Φ30 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^8+y^4 | 21 | 4 | 12 | Φ1^3Φ2^2Φ4^2Φ8^3 | 8 quivers, 5 classes | yes | undecided (decider timeout 30 min) | - |
| x^12+y^3 | 22 | 3 | 12 | Φ1^2Φ2^2Φ3Φ4^2Φ6^2Φ12^2 | 4 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^7+y^5 | 24 | 1 | 12 | Φ35 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^9+y^4 | 24 | 1 | 12 | Φ6Φ12Φ18Φ36 | 2 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^6+y^6 | 25 | 6 | 15 | Φ1^5Φ2^4Φ3^4Φ6^4 | 5 quivers, 4 classes | yes | undecided (decider timeout 30 min) | - |
| x^10+y^4 | 27 | 2 | 14 | Φ1Φ4Φ5Φ10Φ20^2 | 2 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^8+y^5 | 28 | 1 | 14 | Φ10Φ20Φ40 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| x^11+y^4 | 30 | 1 | 15 | Φ22Φ44 | 2 quivers, 1 classes | yes | undecided (decider timeout 30 min) | - |
| x^7+y^6 | 30 | 1 | 15 | Φ14Φ21Φ42 | 3 quivers, 2 classes | yes | undecided (decider timeout 30 min) | - |
| non-algebraic / knot (no singularity) | - | - | - | - | 4 quivers, 3 classes | yes | YES | tree, cartan det -52, tree, cartan det -6, tree, cartan det -93 |


Notes. Every quiver of a simple singularity (all `A_n`, `D_n`, `E_n` divides, all colourings/figures) is
mutation-acyclic, with acyclic representative of the same Dynkin type (also proved in Lean for all `n`, §5).
`x^4 + y^4` (`X_9`, 4 lines; elliptic type `E_7^{(1,1)}`) and `x^6 + y^3` (`J_10`, `E_8^{(1,1)}`) are **not**
mutation-acyclic (decider NO for every class). For the other non-simple singularities (`μ ≥ 11`) the decider did
not finish in 30 min and no BBH/BMR certificate was found: undecided. Non-algebraic examples: the Balke–Kaenders
divides (FPST `fig:counterexample-balke-kaenders`, 7 nodes + 6 regions) have a mutation-acyclic quiver whose acyclic representative is a tree with
Cartan determinant `−6` (wild); Casals' fences of Kalman's knots `13n981`, `13n1104` are already acyclic (trees,
Cartan determinants `−52`, `−93`).

## 3. Graded mutation walks (check of FPA's Theorem A; not a proof)

`walks.py`: 16 start quivers (fences `T(2,5)`, `T(3,4)`, `T(3,5)`, `T(4,4)`, `T(3,6)`, `T(4,5)`, `D_11`, `Z_11`,
`D_12`, `Z_12` with `d_𝔾`; Lissajous divides `(4,3)`, `(5,3)`, `(5,4)`, `(4,4)` (both colourings), `(6,3)` with
`d_D`) × 12 random walks × 25 left graded mutations = 4800 steps. In **every** step all 2-cycles of the pre-mutation
cancel in pairs of degree sum 1 (so the graded mutation lifts the quiver mutation `μ_k`), and `det E(t)` and the
invariant factors of `coker E(t)` over `Q[t]`, `F_2[t]`, `F_3[t]` (checked every 5 steps) never change.
(Raw: `data/walks.json`.)


## 4. Mutation equivalences between morsifications of one quasi-homogeneous singularity

`qh_pairs.py`: for each `x^a + y^b`, the divide quivers of the catalogue fall into isomorphism classes (up to
reversal); each class is connected to the first by bidirectional breadth-first search (≤ 10 levels, entries ≤ 4).
Certificates `(ks, π)` with `μ_ks(B₁) = π·(±B₂)` are emitted to `FPSTData/QHInstances.lean` and checked there by
`decide +kernel` (Lean names `qh_a_b_i_equiv : FPSTEquiv qh_a_b_0 qh_a_b_i`).

| singularity | classes of divide quivers (representative: members) | connected? | sequence (from class 0) | Lean |
|---|---|---|---|---|
| `x^3+y^3` (`D_4`) | Lissajous(3,3) [line + circle]; Wiring(3,3) [3 lines] | yes | `μ_2 μ_3` | `qh_3_3_1_equiv` (also Theorem S) |
| `x^4+y^3` (`E_6`) | Lissajous(4,3) (both colourings: mirror); `fig:divides-quasihom#13` | yes | `μ_3μ_4μ_5μ_2` | `qh_4_3_1_equiv` (also Theorem S) |
| `x^4+y^4` (`X_9`) | Lissajous(4,4;0) [+ fig:4-lines#1, x^4−y^4#0, quasihom#21]; Lissajous(4,4;1) [+ fig:4-lines#3, quasihom#25, 4-lines-quivers#3]; Wiring(4,4) [both, + fig:4-lines#0, quasihom#18]; fig:4-lines#2 [+ x^4−y^4#1, quasihom#23, 4-lines-quivers#2] | **yes (all 4)** | `μ_2μ_6μ_5`; `μ_0μ_1μ_7μ_2μ_5μ_8μ_6μ_2`; `μ_0μ_1μ_7μ_2μ_8` | `qh_4_4_{1,2,3}_equiv` |
| `x^5+y^3` (`E_8`) | Lissajous(5,3) (both: mirror) [+ quasihom#10]; quasihom#14; quasihom#16 | yes | `μ_0μ_6μ_7μ_5μ_1`; `μ_4μ_5μ_6μ_2μ_7μ_3μ_6` | `qh_5_3_{1,2}_equiv` (also Theorem S) |
| `x^6+y^3` (`J_10`) | Lissajous(6,3) (both: mirror) [+ quasihom#11, #15]; Wiring(6,3) (both) [+ quasihom#17, divides-wiring#1] | yes | `μ_0μ_7μ_8μ_3μ_9μ_0` | `qh_6_3_1_equiv` |
| `x^{a}+y^2` (`A_{a−1}`) | Lissajous (both), wiring, figures | yes | (paths; Theorem S) | Theorem S |

This confirms, with explicit sequences, FPST Example 5.6 (the four `x^4+y^4` quivers of Fig. 13 are mutation
equivalent) and FPST Example 5.7 for the cells of Fig. 4 with `μ ≤ 10`.

For `μ > 10`: a single class (up to isomorphism and reversal) for `(5,4)` (Lissajous both colourings, FPST
`fig:divides-quasihom#19`, `fig:divides-lissajous#2,#3`, Casals Fig. 1), `(6,5), (7,3), (7,4), (7,5), (7,6), (8,3),
(8,5), (9,4), (10,3), (11,3), (11,4)`; several classes, not connected by our search (bidirectional BFS, 10 levels,
entries ≤ 4; stopped after 30 min without a result): `(5,5)` (Lissajous / wiring), `(6,4)` (7 classes: Lissajous c=0 [+ `fig:morsification-or-not`
morsification, quasihom#22, lissajous#7], c=1 [+ quasihom#20, lissajous#6], quasihom#24 = non-partitions(a), and
four intermediate divides of `fig:transforming-into-scannable`), `(6,6)`, `(8,4)` (4 classes, incl. the two
scannable divides of Fig. 47), `(9,3)`, `(10,4)`, `(12,3)`.

## 5. Lean (`lean/QuiverMutation/FPSTData/`, standard axioms only)

| file | content |
|---|---|
| `CartanInv.lean` | `cartan_det_eq_of_mutEquiv`: `det (2I − |Q|)` is a mutation invariant of acyclic quivers (Seven, determinant part) |
| `Dynkin.lean` | `dynA/dynD/dynE`; `det_prepend` (Laplace); `det cartan`: `A_n = n+1`, `D_n = 4`, `E_n = 9−n` |
| `DFamily.lean` | `dq m c` (D_n divide quivers, line through a region); closed forms `slide m c τ`; `mutate_dq`, `mutate_slide`, `mutateSeq_dq`; `dq_mutationAcyclic` |
| `DTree.lean` | `orD` orientations of the D_n tree; `reflTransGen_orD` (flips); `slide_zero_eq_relabel`; `dq_mutEquiv_dynD`, `dtails_mutEquiv_dynD` |
| `EInstances.lean` | the 7 E-type divide quivers (FPST figures) `~ dynE` (`decide +kernel`) |
| `ADE.lean` | `FPSTEquiv`; `pathAlt`; `IsSimpleDivideQuiver`; `simple_rep`; **`fpst_main_simple`** (Main Conjecture for simple singularities, both directions); `fpst_simple_decide`; `simple_mutationAcyclic` |
| `QHInstances.lean` | §4 certificates |
| `CheckAxioms.lean` | `#print axioms` of the headline theorems |

## 6. Per-quiver data

Per-quiver data (name, source, size, rank B, class representative, decider answer):

| quiver | source | n | rank B | divide (nodes, regions, intervals, circles) | class | decider |
|---|---|---|---|---|---|---|
| Lissajous(2,2;c=0) | FPST Def 16.1 (Lissajous) | 1 | 0 | 1, 0, 2, 0 | Lissajous(2,2;c=0) | YES |
| Lissajous(2,2;c=1) | FPST Def 16.1 (Lissajous) | 1 | 0 | 0, 1, 0, 1 | Lissajous(2,2;c=0) | YES |
| Wiring(2,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 1 | 0 | 1, 0, 2, 0 | Lissajous(2,2;c=0) | YES |
| Wiring(2,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 1 | 0 | 1, 0, 2, 0 | Lissajous(2,2;c=0) | YES |
| Lissajous(3,2;c=0) | FPST Def 16.1 (Lissajous) | 2 | 2 | 1, 1, 1, 0 | Lissajous(3,2;c=0) | YES |
| Lissajous(3,2;c=1) | FPST Def 16.1 (Lissajous) | 2 | 2 | 1, 1, 1, 0 | Lissajous(3,2;c=0) | YES |
| Lissajous(3,3;c=0) | FPST Def 16.1 (Lissajous) | 4 | 2 | 2, 2, 1, 1 | Lissajous(3,3;c=0) | YES |
| Lissajous(3,3;c=1) | FPST Def 16.1 (Lissajous) | 4 | 2 | 2, 2, 1, 1 | Lissajous(3,3;c=0) | YES |
| Wiring(3,3;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 4 | 2 | 3, 1, 3, 0 | Wiring(3,3;c=0) | YES |
| Wiring(3,3;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 4 | 2 | 3, 1, 3, 0 | Wiring(3,3;c=0) | YES |
| Lissajous(4,2;c=0) | FPST Def 16.1 (Lissajous) | 3 | 2 | 2, 1, 2, 0 | Lissajous(4,2;c=0) | YES |
| Lissajous(4,2;c=1) | FPST Def 16.1 (Lissajous) | 3 | 2 | 1, 2, 0, 1 | Lissajous(4,2;c=0) | YES |
| Wiring(4,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 3 | 2 | 2, 1, 2, 0 | Lissajous(4,2;c=0) | YES |
| Wiring(4,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 3 | 2 | 2, 1, 2, 0 | Lissajous(4,2;c=0) | YES |
| Lissajous(4,3;c=0) | FPST Def 16.1 (Lissajous) | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| Lissajous(4,3;c=1) | FPST Def 16.1 (Lissajous) | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| Lissajous(4,4;c=0) | FPST Def 16.1 (Lissajous) | 9 | 6 | 5, 4, 2, 1 | Lissajous(4,4;c=0) | NO |
| Lissajous(4,4;c=1) | FPST Def 16.1 (Lissajous) | 9 | 6 | 4, 5, 0, 2 | Lissajous(4,4;c=1) | NO |
| Wiring(4,4;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| Wiring(4,4;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| Lissajous(5,2;c=0) | FPST Def 16.1 (Lissajous) | 4 | 4 | 2, 2, 1, 0 | Lissajous(5,2;c=0) | YES |
| Lissajous(5,2;c=1) | FPST Def 16.1 (Lissajous) | 4 | 4 | 2, 2, 1, 0 | Lissajous(5,2;c=0) | YES |
| Lissajous(5,3;c=0) | FPST Def 16.1 (Lissajous) | 8 | 8 | 4, 4, 1, 0 | Lissajous(5,3;c=0) | YES |
| Lissajous(5,3;c=1) | FPST Def 16.1 (Lissajous) | 8 | 8 | 4, 4, 1, 0 | Lissajous(5,3;c=0) | YES |
| Lissajous(5,4;c=0) | FPST Def 16.1 (Lissajous) | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| Lissajous(5,4;c=1) | FPST Def 16.1 (Lissajous) | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| Lissajous(5,5;c=0) | FPST Def 16.1 (Lissajous) | 16 | 12 | 8, 8, 1, 2 | Lissajous(5,5;c=0) | TIMEOUT |
| Lissajous(5,5;c=1) | FPST Def 16.1 (Lissajous) | 16 | 12 | 8, 8, 1, 2 | Lissajous(5,5;c=0) | TIMEOUT |
| Wiring(5,5;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 16 | 12 | 10, 6, 5, 0 | Wiring(5,5;c=0) | TIMEOUT |
| Wiring(5,5;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 16 | 12 | 10, 6, 5, 0 | Wiring(5,5;c=0) | TIMEOUT |
| Lissajous(6,2;c=0) | FPST Def 16.1 (Lissajous) | 5 | 4 | 3, 2, 2, 0 | Lissajous(6,2;c=0) | YES |
| Lissajous(6,2;c=1) | FPST Def 16.1 (Lissajous) | 5 | 4 | 2, 3, 0, 1 | Lissajous(6,2;c=0) | YES |
| Wiring(6,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 5 | 4 | 3, 2, 2, 0 | Lissajous(6,2;c=0) | YES |
| Wiring(6,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 5 | 4 | 3, 2, 2, 0 | Lissajous(6,2;c=0) | YES |
| Lissajous(6,3;c=0) | FPST Def 16.1 (Lissajous) | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| Lissajous(6,3;c=1) | FPST Def 16.1 (Lissajous) | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| Wiring(6,3;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 10 | 8 | 6, 4, 3, 0 | Wiring(6,3;c=0) | NO |
| Wiring(6,3;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 10 | 8 | 6, 4, 3, 0 | Wiring(6,3;c=0) | NO |
| Lissajous(6,4;c=0) | FPST Def 16.1 (Lissajous) | 15 | 14 | 8, 7, 2, 0 | Lissajous(6,4;c=0) | TIMEOUT |
| Lissajous(6,4;c=1) | FPST Def 16.1 (Lissajous) | 15 | 14 | 7, 8, 0, 1 | Lissajous(6,4;c=1) | TIMEOUT |
| Lissajous(6,5;c=0) | FPST Def 16.1 (Lissajous) | 20 | 20 | 10, 10, 1, 0 | Lissajous(6,5;c=0) | TIMEOUT |
| Lissajous(6,5;c=1) | FPST Def 16.1 (Lissajous) | 20 | 20 | 10, 10, 1, 0 | Lissajous(6,5;c=0) | TIMEOUT |
| Lissajous(6,6;c=0) | FPST Def 16.1 (Lissajous) | 25 | 20 | 13, 12, 2, 2 | Lissajous(6,6;c=0) | TIMEOUT |
| Lissajous(6,6;c=1) | FPST Def 16.1 (Lissajous) | 25 | 20 | 12, 13, 0, 3 | Lissajous(6,6;c=1) | TIMEOUT |
| Wiring(6,6;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 25 | 20 | 15, 10, 6, 0 | Wiring(6,6;c=0) | TIMEOUT |
| Wiring(6,6;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 25 | 20 | 15, 10, 6, 0 | Wiring(6,6;c=0) | TIMEOUT |
| Lissajous(7,2;c=0) | FPST Def 16.1 (Lissajous) | 6 | 6 | 3, 3, 1, 0 | Lissajous(7,2;c=0) | YES |
| Lissajous(7,2;c=1) | FPST Def 16.1 (Lissajous) | 6 | 6 | 3, 3, 1, 0 | Lissajous(7,2;c=0) | YES |
| Lissajous(7,3;c=0) | FPST Def 16.1 (Lissajous) | 12 | 12 | 6, 6, 1, 0 | Lissajous(7,3;c=0) | TIMEOUT |
| Lissajous(7,3;c=1) | FPST Def 16.1 (Lissajous) | 12 | 12 | 6, 6, 1, 0 | Lissajous(7,3;c=0) | TIMEOUT |
| Lissajous(7,4;c=0) | FPST Def 16.1 (Lissajous) | 18 | 18 | 9, 9, 1, 0 | Lissajous(7,4;c=0) | TIMEOUT |
| Lissajous(7,4;c=1) | FPST Def 16.1 (Lissajous) | 18 | 18 | 9, 9, 1, 0 | Lissajous(7,4;c=0) | TIMEOUT |
| Lissajous(7,5;c=0) | FPST Def 16.1 (Lissajous) | 24 | 24 | 12, 12, 1, 0 | Lissajous(7,5;c=0) | TIMEOUT |
| Lissajous(7,5;c=1) | FPST Def 16.1 (Lissajous) | 24 | 24 | 12, 12, 1, 0 | Lissajous(7,5;c=0) | TIMEOUT |
| Lissajous(7,6;c=0) | FPST Def 16.1 (Lissajous) | 30 | 30 | 15, 15, 1, 0 | Lissajous(7,6;c=0) | TIMEOUT |
| Lissajous(7,6;c=1) | FPST Def 16.1 (Lissajous) | 30 | 30 | 15, 15, 1, 0 | Lissajous(7,6;c=0) | TIMEOUT |
| Lissajous(8,2;c=0) | FPST Def 16.1 (Lissajous) | 7 | 6 | 4, 3, 2, 0 | Lissajous(8,2;c=0) | YES |
| Lissajous(8,2;c=1) | FPST Def 16.1 (Lissajous) | 7 | 6 | 3, 4, 0, 1 | Lissajous(8,2;c=0) | YES |
| Wiring(8,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 7 | 6 | 4, 3, 2, 0 | Lissajous(8,2;c=0) | YES |
| Wiring(8,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 7 | 6 | 4, 3, 2, 0 | Lissajous(8,2;c=0) | YES |
| Lissajous(8,3;c=0) | FPST Def 16.1 (Lissajous) | 14 | 14 | 7, 7, 1, 0 | Lissajous(8,3;c=0) | TIMEOUT |
| Lissajous(8,3;c=1) | FPST Def 16.1 (Lissajous) | 14 | 14 | 7, 7, 1, 0 | Lissajous(8,3;c=0) | TIMEOUT |
| Lissajous(8,4;c=0) | FPST Def 16.1 (Lissajous) | 21 | 18 | 11, 10, 2, 1 | Lissajous(8,4;c=0) | TIMEOUT |
| Lissajous(8,4;c=1) | FPST Def 16.1 (Lissajous) | 21 | 18 | 10, 11, 0, 2 | Lissajous(8,4;c=1) | TIMEOUT |
| Wiring(8,4;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 21 | 18 | 12, 9, 4, 0 | Wiring(8,4;c=0) | TIMEOUT |
| Wiring(8,4;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 21 | 18 | 12, 9, 4, 0 | Wiring(8,4;c=0) | TIMEOUT |
| Lissajous(8,5;c=0) | FPST Def 16.1 (Lissajous) | 28 | 28 | 14, 14, 1, 0 | Lissajous(8,5;c=0) | TIMEOUT |
| Lissajous(8,5;c=1) | FPST Def 16.1 (Lissajous) | 28 | 28 | 14, 14, 1, 0 | Lissajous(8,5;c=0) | TIMEOUT |
| Lissajous(9,2;c=0) | FPST Def 16.1 (Lissajous) | 8 | 8 | 4, 4, 1, 0 | Lissajous(9,2;c=0) | YES |
| Lissajous(9,2;c=1) | FPST Def 16.1 (Lissajous) | 8 | 8 | 4, 4, 1, 0 | Lissajous(9,2;c=0) | YES |
| Lissajous(9,3;c=0) | FPST Def 16.1 (Lissajous) | 16 | 14 | 8, 8, 1, 1 | Lissajous(9,3;c=0) | TIMEOUT |
| Lissajous(9,3;c=1) | FPST Def 16.1 (Lissajous) | 16 | 14 | 8, 8, 1, 1 | Lissajous(9,3;c=0) | TIMEOUT |
| Wiring(9,3;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 16 | 14 | 9, 7, 3, 0 | Wiring(9,3;c=0) | TIMEOUT |
| Wiring(9,3;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 16 | 14 | 9, 7, 3, 0 | Wiring(9,3;c=0) | TIMEOUT |
| Lissajous(9,4;c=0) | FPST Def 16.1 (Lissajous) | 24 | 24 | 12, 12, 1, 0 | Lissajous(9,4;c=0) | TIMEOUT |
| Lissajous(9,4;c=1) | FPST Def 16.1 (Lissajous) | 24 | 24 | 12, 12, 1, 0 | Lissajous(9,4;c=0) | TIMEOUT |
| Lissajous(10,2;c=0) | FPST Def 16.1 (Lissajous) | 9 | 8 | 5, 4, 2, 0 | Lissajous(10,2;c=0) | YES |
| Lissajous(10,2;c=1) | FPST Def 16.1 (Lissajous) | 9 | 8 | 4, 5, 0, 1 | Lissajous(10,2;c=0) | YES |
| Wiring(10,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 9 | 8 | 5, 4, 2, 0 | Lissajous(10,2;c=0) | YES |
| Wiring(10,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 9 | 8 | 5, 4, 2, 0 | Lissajous(10,2;c=0) | YES |
| Lissajous(10,3;c=0) | FPST Def 16.1 (Lissajous) | 18 | 18 | 9, 9, 1, 0 | Lissajous(10,3;c=0) | TIMEOUT |
| Lissajous(10,3;c=1) | FPST Def 16.1 (Lissajous) | 18 | 18 | 9, 9, 1, 0 | Lissajous(10,3;c=0) | TIMEOUT |
| Lissajous(10,4;c=0) | FPST Def 16.1 (Lissajous) | 27 | 26 | 14, 13, 2, 0 | Lissajous(10,4;c=0) | TIMEOUT |
| Lissajous(10,4;c=1) | FPST Def 16.1 (Lissajous) | 27 | 26 | 13, 14, 0, 1 | Lissajous(10,4;c=1) | TIMEOUT |
| Lissajous(11,2;c=0) | FPST Def 16.1 (Lissajous) | 10 | 10 | 5, 5, 1, 0 | Lissajous(11,2;c=0) | YES |
| Lissajous(11,2;c=1) | FPST Def 16.1 (Lissajous) | 10 | 10 | 5, 5, 1, 0 | Lissajous(11,2;c=0) | YES |
| Lissajous(11,3;c=0) | FPST Def 16.1 (Lissajous) | 20 | 20 | 10, 10, 1, 0 | Lissajous(11,3;c=0) | TIMEOUT |
| Lissajous(11,3;c=1) | FPST Def 16.1 (Lissajous) | 20 | 20 | 10, 10, 1, 0 | Lissajous(11,3;c=0) | TIMEOUT |
| Lissajous(11,4;c=0) | FPST Def 16.1 (Lissajous) | 30 | 30 | 15, 15, 1, 0 | Lissajous(11,4;c=0) | TIMEOUT |
| Lissajous(11,4;c=1) | FPST Def 16.1 (Lissajous) | 30 | 30 | 15, 15, 1, 0 | Lissajous(11,4;c=0) | TIMEOUT |
| Lissajous(12,2;c=0) | FPST Def 16.1 (Lissajous) | 11 | 10 | 6, 5, 2, 0 | Lissajous(12,2;c=0) | YES |
| Lissajous(12,2;c=1) | FPST Def 16.1 (Lissajous) | 11 | 10 | 5, 6, 0, 1 | Lissajous(12,2;c=0) | YES |
| Wiring(12,2;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 11 | 10 | 6, 5, 2, 0 | Lissajous(12,2;c=0) | YES |
| Wiring(12,2;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 11 | 10 | 6, 5, 2, 0 | Lissajous(12,2;c=0) | YES |
| Lissajous(12,3;c=0) | FPST Def 16.1 (Lissajous) | 22 | 20 | 11, 11, 1, 1 | Lissajous(12,3;c=0) | TIMEOUT |
| Lissajous(12,3;c=1) | FPST Def 16.1 (Lissajous) | 22 | 20 | 11, 11, 1, 1 | Lissajous(12,3;c=0) | TIMEOUT |
| Wiring(12,3;c=0) | FPST Def 16.3 (alternating wiring, b | a) | 22 | 20 | 12, 10, 3, 0 | Wiring(12,3;c=0) | TIMEOUT |
| Wiring(12,3;c=1) | FPST Def 16.3 (alternating wiring, b | a) | 22 | 20 | 12, 10, 3, 0 | Wiring(12,3;c=0) | TIMEOUT |
| A1(i) | FPST Prop 18.7 / Fig 64 | 1 | 0 | 1, 0, 2, 0 | Lissajous(2,2;c=0) | YES |
| A1(ii) | FPST Prop 18.7 / Fig 64 | 1 | 0 | 0, 1, 0, 1 | Lissajous(2,2;c=0) | YES |
| A2(iii) | FPST Prop 18.7 / Fig 64 | 2 | 2 | 1, 1, 1, 0 | Lissajous(3,2;c=0) | YES |
| A3(i) | FPST Prop 18.7 / Fig 64 | 3 | 2 | 2, 1, 2, 0 | Lissajous(4,2;c=0) | YES |
| A3(ii) | FPST Prop 18.7 / Fig 64 | 3 | 2 | 1, 2, 0, 1 | Lissajous(4,2;c=0) | YES |
| A4(iii) | FPST Prop 18.7 / Fig 64 | 4 | 4 | 2, 2, 1, 0 | Lissajous(5,2;c=0) | YES |
| A5(i) | FPST Prop 18.7 / Fig 64 | 5 | 4 | 3, 2, 2, 0 | Lissajous(6,2;c=0) | YES |
| A5(ii) | FPST Prop 18.7 / Fig 64 | 5 | 4 | 2, 3, 0, 1 | Lissajous(6,2;c=0) | YES |
| A6(iii) | FPST Prop 18.7 / Fig 64 | 6 | 6 | 3, 3, 1, 0 | Lissajous(7,2;c=0) | YES |
| A7(i) | FPST Prop 18.7 / Fig 64 | 7 | 6 | 4, 3, 2, 0 | Lissajous(8,2;c=0) | YES |
| A7(ii) | FPST Prop 18.7 / Fig 64 | 7 | 6 | 3, 4, 0, 1 | Lissajous(8,2;c=0) | YES |
| A8(iii) | FPST Prop 18.7 / Fig 64 | 8 | 8 | 4, 4, 1, 0 | Lissajous(9,2;c=0) | YES |
| A9(i) | FPST Prop 18.7 / Fig 64 | 9 | 8 | 5, 4, 2, 0 | Lissajous(10,2;c=0) | YES |
| A9(ii) | FPST Prop 18.7 / Fig 64 | 9 | 8 | 4, 5, 0, 1 | Lissajous(10,2;c=0) | YES |
| A10(iii) | FPST Prop 18.7 / Fig 64 | 10 | 10 | 5, 5, 1, 0 | Lissajous(11,2;c=0) | YES |
| A11(i) | FPST Prop 18.7 / Fig 64 | 11 | 10 | 6, 5, 2, 0 | Lissajous(12,2;c=0) | YES |
| A11(ii) | FPST Prop 18.7 / Fig 64 | 11 | 10 | 5, 6, 0, 1 | Lissajous(12,2;c=0) | YES |
| A12(iii) | FPST Prop 18.7 / Fig 64 | 12 | 12 | 6, 6, 1, 0 | A12(iii) | YES |
| D4(i,tails) | FPST Prop 18.7 / Fig 65 | 4 | 2 | 3, 1, 3, 0 | Wiring(3,3;c=0) | YES |
| D4(ii,reg1) | FPST Prop 18.7 / Fig 65 | 4 | 2 | 2, 2, 1, 1 | Lissajous(3,3;c=0) | YES |
| D5(iii,reg1) | FPST Prop 18.7 / Fig 65 | 5 | 4 | 3, 2, 2, 0 | D5(iii,reg1) | YES |
| D5(iii,tails) | FPST Prop 18.7 / Fig 65 | 5 | 4 | 3, 2, 2, 0 | D5(iii,tails) | YES |
| D6(i,bigon1) | FPST Prop 18.7 / Fig 65 | 6 | 4 | 4, 2, 3, 0 | D6(i,bigon1) | YES |
| D6(i,tails) | FPST Prop 18.7 / Fig 65 | 6 | 4 | 4, 2, 3, 0 | D6(i,tails) | YES |
| D6(ii,reg1) | FPST Prop 18.7 / Fig 65 | 6 | 4 | 3, 3, 1, 1 | D6(ii,reg1) | YES |
| D7(iii,reg1) | FPST Prop 18.7 / Fig 65 | 7 | 6 | 4, 3, 2, 0 | D7(iii,reg1) | YES |
| D7(iii,reg2) | FPST Prop 18.7 / Fig 65 | 7 | 6 | 4, 3, 2, 0 | D7(iii,reg2) | YES |
| D7(iii,tails) | FPST Prop 18.7 / Fig 65 | 7 | 6 | 4, 3, 2, 0 | D7(iii,tails) | YES |
| D8(i,bigon1) | FPST Prop 18.7 / Fig 65 | 8 | 6 | 5, 3, 3, 0 | D8(i,bigon1) | YES |
| D8(i,tails) | FPST Prop 18.7 / Fig 65 | 8 | 6 | 5, 3, 3, 0 | D8(i,tails) | YES |
| D8(ii,reg1) | FPST Prop 18.7 / Fig 65 | 8 | 6 | 4, 4, 1, 1 | D8(ii,reg1) | YES |
| D8(ii,reg2) | FPST Prop 18.7 / Fig 65 | 8 | 6 | 4, 4, 1, 1 | D8(ii,reg2) | YES |
| D9(iii,reg1) | FPST Prop 18.7 / Fig 65 | 9 | 8 | 5, 4, 2, 0 | D9(iii,reg1) | YES |
| D9(iii,reg2) | FPST Prop 18.7 / Fig 65 | 9 | 8 | 5, 4, 2, 0 | D9(iii,reg2) | YES |
| D9(iii,reg3) | FPST Prop 18.7 / Fig 65 | 9 | 8 | 5, 4, 2, 0 | D9(iii,reg3) | YES |
| D9(iii,tails) | FPST Prop 18.7 / Fig 65 | 9 | 8 | 5, 4, 2, 0 | D9(iii,tails) | YES |
| D10(i,bigon1) | FPST Prop 18.7 / Fig 65 | 10 | 8 | 6, 4, 3, 0 | D10(i,bigon1) | YES |
| D10(i,bigon2) | FPST Prop 18.7 / Fig 65 | 10 | 8 | 6, 4, 3, 0 | D10(i,bigon2) | YES |
| D10(i,tails) | FPST Prop 18.7 / Fig 65 | 10 | 8 | 6, 4, 3, 0 | D10(i,tails) | YES |
| D10(ii,reg1) | FPST Prop 18.7 / Fig 65 | 10 | 8 | 5, 5, 1, 1 | D10(ii,reg1) | YES |
| D10(ii,reg2) | FPST Prop 18.7 / Fig 65 | 10 | 8 | 5, 5, 1, 1 | D10(ii,reg2) | YES |
| D11(iii,reg1) | FPST Prop 18.7 / Fig 65 | 11 | 10 | 6, 5, 2, 0 | D11(iii,reg1) | YES |
| D11(iii,reg2) | FPST Prop 18.7 / Fig 65 | 11 | 10 | 6, 5, 2, 0 | D11(iii,reg2) | YES |
| D11(iii,reg3) | FPST Prop 18.7 / Fig 65 | 11 | 10 | 6, 5, 2, 0 | D11(iii,reg3) | YES |
| D11(iii,reg4) | FPST Prop 18.7 / Fig 65 | 11 | 10 | 6, 5, 2, 0 | D11(iii,reg4) | YES |
| D11(iii,tails) | FPST Prop 18.7 / Fig 65 | 11 | 10 | 6, 5, 2, 0 | D11(iii,tails) | YES |
| D12(i,bigon1) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 7, 5, 3, 0 | D12(i,bigon1) | YES |
| D12(i,bigon2) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 7, 5, 3, 0 | D12(i,bigon2) | YES |
| D12(i,tails) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 7, 5, 3, 0 | D12(i,tails) | YES |
| D12(ii,reg1) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 6, 6, 1, 1 | D12(ii,reg1) | YES |
| D12(ii,reg2) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 6, 6, 1, 1 | D12(ii,reg2) | YES |
| D12(ii,reg3) | FPST Prop 18.7 / Fig 65 | 12 | 10 | 6, 6, 1, 1 | D12(ii,reg3) | YES |
| fig:4-lines#0 | FPST fig:4-lines | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| fig:4-lines#1 | FPST fig:4-lines | 9 | 6 | 5, 4, 2, 1 | Lissajous(4,4;c=0) | NO |
| fig:4-lines#2 | FPST fig:4-lines | 9 | 6 | 5, 4, 2, 1 | fig:4-lines#2 | NO |
| fig:4-lines#3 | FPST fig:4-lines | 9 | 6 | 4, 5, 0, 2 | Lissajous(4,4;c=1) | NO |
| fig:x^4-y^4=0#0 | FPST fig:x^4-y^4=0 | 9 | 6 | 5, 4, 2, 1 | Lissajous(4,4;c=0) | NO |
| fig:x^4-y^4=0#1 | FPST fig:x^4-y^4=0 | 9 | 6 | 5, 4, 2, 1 | fig:4-lines#2 | NO |
| fig:morsification-or-not#2 | FPST fig:morsification-or-not | 15 | 14 | 8, 7, 2, 0 | Lissajous(6,4;c=0) | TIMEOUT |
| fig:divides-quasihom#0 | FPST fig:divides-quasihom | 1 | 0 | 1, 0, 2, 0 | Lissajous(2,2;c=0) | YES |
| fig:divides-quasihom#1 | FPST fig:divides-quasihom | 2 | 2 | 1, 1, 1, 0 | Lissajous(3,2;c=0) | YES |
| fig:divides-quasihom#2 | FPST fig:divides-quasihom | 3 | 2 | 2, 1, 2, 0 | Lissajous(4,2;c=0) | YES |
| fig:divides-quasihom#3 | FPST fig:divides-quasihom | 4 | 4 | 2, 2, 1, 0 | Lissajous(5,2;c=0) | YES |
| fig:divides-quasihom#4 | FPST fig:divides-quasihom | 5 | 4 | 3, 2, 2, 0 | Lissajous(6,2;c=0) | YES |
| fig:divides-quasihom#5 | FPST fig:divides-quasihom | 1 | 0 | 0, 1, 0, 1 | Lissajous(2,2;c=0) | YES |
| fig:divides-quasihom#6 | FPST fig:divides-quasihom | 3 | 2 | 1, 2, 0, 1 | Lissajous(4,2;c=0) | YES |
| fig:divides-quasihom#7 | FPST fig:divides-quasihom | 5 | 4 | 2, 3, 0, 1 | Lissajous(6,2;c=0) | YES |
| fig:divides-quasihom#8 | FPST fig:divides-quasihom | 4 | 2 | 3, 1, 3, 0 | Wiring(3,3;c=0) | YES |
| fig:divides-quasihom#9 | FPST fig:divides-quasihom | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:divides-quasihom#10 | FPST fig:divides-quasihom | 8 | 8 | 4, 4, 1, 0 | Lissajous(5,3;c=0) | YES |
| fig:divides-quasihom#11 | FPST fig:divides-quasihom | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| fig:divides-quasihom#12 | FPST fig:divides-quasihom | 4 | 2 | 2, 2, 1, 1 | Lissajous(3,3;c=0) | YES |
| fig:divides-quasihom#13 | FPST fig:divides-quasihom | 6 | 6 | 3, 3, 1, 0 | fig:divides-quasihom#13 | YES |
| fig:divides-quasihom#14 | FPST fig:divides-quasihom | 8 | 8 | 4, 4, 1, 0 | fig:divides-quasihom#14 | YES |
| fig:divides-quasihom#15 | FPST fig:divides-quasihom | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| fig:divides-quasihom#16 | FPST fig:divides-quasihom | 8 | 8 | 4, 4, 1, 0 | fig:divides-quasihom#16 | YES |
| fig:divides-quasihom#17 | FPST fig:divides-quasihom | 10 | 8 | 6, 4, 3, 0 | Wiring(6,3;c=0) | NO |
| fig:divides-quasihom#18 | FPST fig:divides-quasihom | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| fig:divides-quasihom#19 | FPST fig:divides-quasihom | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| fig:divides-quasihom#20 | FPST fig:divides-quasihom | 15 | 14 | 7, 8, 0, 1 | Lissajous(6,4;c=1) | TIMEOUT |
| fig:divides-quasihom#21 | FPST fig:divides-quasihom | 9 | 6 | 5, 4, 2, 1 | Lissajous(4,4;c=0) | NO |
| fig:divides-quasihom#22 | FPST fig:divides-quasihom | 15 | 14 | 8, 7, 2, 0 | Lissajous(6,4;c=0) | TIMEOUT |
| fig:divides-quasihom#23 | FPST fig:divides-quasihom | 9 | 6 | 5, 4, 2, 1 | fig:4-lines#2 | NO |
| fig:divides-quasihom#24 | FPST fig:divides-quasihom | 15 | 14 | 8, 7, 2, 0 | fig:divides-quasihom#24 | TIMEOUT |
| fig:divides-quasihom#25 | FPST fig:divides-quasihom | 9 | 6 | 4, 5, 0, 2 | Lissajous(4,4;c=1) | NO |
| fig:divides-D5-D6-E7#0 | FPST fig:divides-D5-D6-E7 | 5 | 4 | 3, 2, 2, 0 | D5(iii,reg1) | YES |
| fig:divides-D5-D6-E7#1 | FPST fig:divides-D5-D6-E7 | 6 | 4 | 3, 3, 1, 1 | D6(ii,reg1) | YES |
| fig:divides-D5-D6-E7#2 | FPST fig:divides-D5-D6-E7 | 7 | 6 | 4, 3, 2, 0 | fig:divides-D5-D6-E7#2 | YES |
| fig:divides-D5-D6-E7#3 | FPST fig:divides-D5-D6-E7 | 5 | 4 | 3, 2, 2, 0 | D5(iii,tails) | YES |
| fig:divides-D5-D6-E7#4 | FPST fig:divides-D5-D6-E7 | 6 | 4 | 4, 2, 3, 0 | D6(i,bigon1) | YES |
| fig:divides-D5-D6-E7#5 | FPST fig:divides-D5-D6-E7 | 7 | 6 | 4, 3, 2, 0 | fig:divides-D5-D6-E7#5 | YES |
| fig:divides-D5-D6-E7#6 | FPST fig:divides-D5-D6-E7 | 6 | 4 | 4, 2, 3, 0 | D6(i,tails) | YES |
| fig:divides-non-quasihom#0 | FPST fig:divides-non-quasihom | 16 | 16 | 8, 8, 1, 0 | fig:divides-non-quasihom#0 | TIMEOUT |
| fig:divides-two-transversal cusps#0 | FPST fig:divides-two-transversal cusps | 11 | 10 | 6, 5, 2, 0 | fig:divides-two-transversal cusps#0 | TIMEOUT |
| fig:divides-two-transversal cusps#1 | FPST fig:divides-two-transversal cusps | 11 | 10 | 5, 6, 0, 1 | fig:divides-two-transversal cusps#1 | TIMEOUT |
| fig:non-partitions#0 | FPST fig:non-partitions | 15 | 14 | 8, 7, 2, 0 | fig:divides-quasihom#24 | TIMEOUT |
| fig:non-partitions#1 | FPST fig:non-partitions | 21 | 18 | 12, 9, 4, 0 | fig:non-partitions#1 | TIMEOUT |
| fig:E6-morsifications#0 | FPST fig:E6-morsifications | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:E6-morsifications#1 | FPST fig:E6-morsifications | 6 | 6 | 3, 3, 1, 0 | fig:divides-quasihom#13 | YES |
| fig:4-lines-quivers#0 | FPST fig:4-lines-quivers | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| fig:4-lines-quivers#1 | FPST fig:4-lines-quivers | 9 | 6 | 5, 4, 2, 1 | Lissajous(4,4;c=0) | NO |
| fig:4-lines-quivers#2 | FPST fig:4-lines-quivers | 9 | 6 | 5, 4, 2, 1 | fig:4-lines#2 | NO |
| fig:4-lines-quivers#3 | FPST fig:4-lines-quivers | 9 | 6 | 4, 5, 0, 2 | Lissajous(4,4;c=1) | NO |
| fig:counterexample-balke-kaenders#0 | FPST fig:counterexample-balke-kaenders | 13 | 12 | 7, 6, 2, 0 | fig:counterexample-balke-kaenders#0 | YES |
| fig:counterexample-balke-kaenders#1 | FPST fig:counterexample-balke-kaenders | 13 | 12 | 7, 6, 2, 0 | fig:counterexample-balke-kaenders#0 | YES |
| fig:divides-lissajous#0 | FPST fig:divides-lissajous | 8 | 8 | 4, 4, 1, 0 | Lissajous(5,3;c=0) | YES |
| fig:divides-lissajous#1 | FPST fig:divides-lissajous | 8 | 8 | 4, 4, 1, 0 | Lissajous(5,3;c=0) | YES |
| fig:divides-lissajous#2 | FPST fig:divides-lissajous | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| fig:divides-lissajous#3 | FPST fig:divides-lissajous | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| fig:divides-lissajous#4 | FPST fig:divides-lissajous | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| fig:divides-lissajous#5 | FPST fig:divides-lissajous | 10 | 8 | 5, 5, 1, 1 | Lissajous(6,3;c=0) | NO |
| fig:divides-lissajous#6 | FPST fig:divides-lissajous | 15 | 14 | 7, 8, 0, 1 | Lissajous(6,4;c=1) | TIMEOUT |
| fig:divides-lissajous#7 | FPST fig:divides-lissajous | 15 | 14 | 8, 7, 2, 0 | Lissajous(6,4;c=0) | TIMEOUT |
| fig:divides-wiring#0 | FPST fig:divides-wiring | 9 | 6 | 6, 3, 4, 0 | Wiring(4,4;c=0) | NO |
| fig:divides-wiring#1 | FPST fig:divides-wiring | 10 | 8 | 6, 4, 3, 0 | Wiring(6,3;c=0) | NO |
| fig:morsifications-An#0 | FPST fig:morsifications-An | 7 | 6 | 4, 3, 2, 0 | Lissajous(8,2;c=0) | YES |
| fig:morsifications-An#1 | FPST fig:morsifications-An | 7 | 6 | 3, 4, 0, 1 | Lissajous(8,2;c=0) | YES |
| fig:morsifications-An#2 | FPST fig:morsifications-An | 8 | 8 | 4, 4, 1, 0 | Lissajous(9,2;c=0) | YES |
| fig:morsifications-Dn#0 | FPST fig:morsifications-Dn | 10 | 8 | 6, 4, 3, 0 | D10(i,bigon1) | YES |
| fig:morsifications-Dn#1 | FPST fig:morsifications-Dn | 10 | 8 | 5, 5, 1, 1 | D10(ii,reg2) | YES |
| fig:morsifications-Dn#2 | FPST fig:morsifications-Dn | 11 | 10 | 6, 5, 2, 0 | D11(iii,reg1) | YES |
| fig:link-equivalent=>mutation-equivalent#0 | FPST fig:link-equivalent=>mutation-equivalent | 21 | 18 | 12, 9, 4, 0 | fig:non-partitions#1 | TIMEOUT |
| fig:link-equivalent=>mutation-equivalent#1 | FPST fig:link-equivalent=>mutation-equivalent | 21 | 18 | 10, 11, 0, 2 | Lissajous(8,4;c=1) | TIMEOUT |
| fig:transforming-into-scannable#0 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:divides-quasihom#24 | TIMEOUT |
| fig:transforming-into-scannable#2 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:transforming-into-scannable#2 | TIMEOUT |
| fig:transforming-into-scannable#4 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:transforming-into-scannable#4 | TIMEOUT |
| fig:transforming-into-scannable#6 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:transforming-into-scannable#4 | TIMEOUT |
| fig:transforming-into-scannable#8 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:transforming-into-scannable#8 | TIMEOUT |
| fig:transforming-into-scannable#10 | FPST fig:transforming-into-scannable | 15 | 14 | 8, 7, 2, 0 | fig:transforming-into-scannable#10 | TIMEOUT |
| fig:isotopic-scanning#0 | FPST fig:isotopic-scanning | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:isotopic-scanning#1 | FPST fig:isotopic-scanning | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:isotopic-scanning#2 | FPST fig:isotopic-scanning | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:isotopic-scanning#3 | FPST fig:isotopic-scanning | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:isotopic-scanning#4 | FPST fig:isotopic-scanning | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| fig:link-scannable#1 | FPST fig:link-scannable | 6 | 6 | 3, 3, 1, 0 | Lissajous(4,3;c=0) | YES |
| Casals-Fig1-Lissajous(5,4) | Casals Fig. 1 | 12 | 12 | 6, 6, 1, 0 | Lissajous(5,4;c=0) | TIMEOUT |
| fence T(2,2) | Casals Def 4.6, torus braid | 1 | 0 | (fence) | Lissajous(2,2;c=0) | YES |
| fence T(2,3) | Casals Def 4.6, torus braid | 2 | 2 | (fence) | Lissajous(3,2;c=0) | YES |
| fence T(2,4) | Casals Def 4.6, torus braid | 3 | 2 | (fence) | fence T(2,4) | YES |
| fence T(2,5) | Casals Def 4.6, torus braid | 4 | 4 | (fence) | fence T(2,5) | YES |
| fence T(2,6) | Casals Def 4.6, torus braid | 5 | 4 | (fence) | fence T(2,6) | YES |
| fence T(2,7) | Casals Def 4.6, torus braid | 6 | 6 | (fence) | fence T(2,7) | YES |
| fence T(2,8) | Casals Def 4.6, torus braid | 7 | 6 | (fence) | fence T(2,8) | YES |
| fence T(3,3) | Casals Def 4.6, torus braid | 4 | 2 | (fence) | Lissajous(3,3;c=0) | YES |
| fence T(3,4) | Casals Def 4.6, torus braid | 6 | 6 | (fence) | fence T(3,4) | YES |
| fence T(3,5) | Casals Def 4.6, torus braid | 8 | 8 | (fence) | fence T(3,5) | YES |
| fence T(3,6) | Casals Def 4.6, torus braid | 10 | 8 | (fence) | fence T(3,6) | NO |
| fence T(3,7) | Casals Def 4.6, torus braid | 12 | 12 | (fence) | fence T(3,7) | TIMEOUT |
| fence T(3,8) | Casals Def 4.6, torus braid | 14 | 14 | (fence) | fence T(3,8) | TIMEOUT |
| fence T(4,4) | Casals Def 4.6, torus braid | 9 | 6 | (fence) | fence T(4,4) | NO |
| fence T(4,5) | Casals Def 4.6, torus braid | 12 | 12 | (fence) | fence T(4,5) | TIMEOUT |
| fence T(4,6) | Casals Def 4.6, torus braid | 15 | 14 | (fence) | fence T(4,6) | TIMEOUT |
| fence T(4,7) | Casals Def 4.6, torus braid | 18 | 18 | (fence) | fence T(4,7) | TIMEOUT |
| fence T(4,8) | Casals Def 4.6, torus braid | 21 | 18 | (fence) | fence T(4,8) | TIMEOUT |
| fence T(5,5) | Casals Def 4.6, torus braid | 16 | 12 | (fence) | fence T(5,5) | TIMEOUT |
| fence T(5,6) | Casals Def 4.6, torus braid | 20 | 20 | (fence) | fence T(5,6) | TIMEOUT |
| fence T(5,7) | Casals Def 4.6, torus braid | 24 | 24 | (fence) | fence T(5,7) | TIMEOUT |
| fence T(5,8) | Casals Def 4.6, torus braid | 28 | 28 | (fence) | fence T(5,8) | TIMEOUT |
| fence T(6,6) | Casals Def 4.6, torus braid | 25 | 20 | (fence) | fence T(6,6) | TIMEOUT |
| fence T(6,7) | Casals Def 4.6, torus braid | 30 | 30 | (fence) | fence T(6,7) | TIMEOUT |
| fence D11 (Casals Ex. 7.3/7.4) | Casals §7.2 | 11 | 10 | (fence) | fence D11 (Casals Ex. 7.3/7.4) | YES |
| fence Z11 (Casals Ex. 7.3/7.4) | Casals §7.2 | 11 | 10 | (fence) | fence Z11 (Casals Ex. 7.3/7.4) | TIMEOUT |
| fence D12 (Casals Ex. 7.3/7.4) | Casals §7.2 | 12 | 10 | (fence) | fence D12 (Casals Ex. 7.3/7.4) | YES |
| fence Z12 (Casals Ex. 7.3/7.4) | Casals §7.2 | 12 | 10 | (fence) | fence Z12 (Casals Ex. 7.3/7.4) | TIMEOUT |
| fence 13n981 (Casals Rem. 7.6, Kalman) | Casals §7.3 | 9 | 8 | (fence) | fence 13n981 (Casals Rem. 7.6, Kalman) | YES |
| fence 13n1104 (Casals Rem. 7.6, Kalman) | Casals §7.3 | 10 | 10 | (fence) | fence 13n1104 (Casals Rem. 7.6, Kalman) | YES |
