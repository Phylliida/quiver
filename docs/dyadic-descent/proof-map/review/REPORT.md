# Proof atlas · editorial review

**Recommendation:** make the reader want the next idea. The best material is the sequence of things one can do with the same triangle. The weakest feature of the original reading order is that none of those calculations appears in it. Keep the dependency graph strict; add optional worked stops to the reading order. Put insertion in a separate part and delay the fast schedule until it is needed.

[Revised atlas](../index.html) · [Structural revision and proof](../SPLIT.md) · [Detailed scores](SCORES.md) · [Criterion CSV](scores.csv) · [126 card notes](cards.csv) · [Gates](gates.csv) · [Sections](sections.csv) · [Variable rubric](../../../../../writing/rubrics/R10-variable-use.md)

## Scores of the version reviewed, before revision

| View | Score / 100 | Interpretation |
|---|---:|---|
| R1 Research organization | 74.7 | A useful research guide, but the overview did not travel with an export. |
| R2 Statements and proofs | 78.8 | Strong modularity. Qualify the statements at their points of reuse. |
| R3 Prose and notation | 79.2 | Short paragraphs and readable math. Some overloads and prior references. |
| R4 Exposition | 71.2 | The examples are good but far too easy to miss. |
| R5 Talks | N/A | No slides, speaker, audience observation or time allocation. |
| R6 Anticipation | 59.6 | Definitions and estimates precede the need to make a choice. |
| R7 Learning by doing | 89.5 | Once found, the triangle is a productive calculation. |
| R8 Conceptual independence | 78.9 | The main interfaces work with the proofs covered. A few need context. |
| R9 Continuity and closure | 84.2 | The triangle and the rank-four obstruction explain different limitations. |
| R10 Variable use | 73.8 | Good indexing; naming at transitions needs work. |

Using the collection’s unrounded weighted scores, the **research mix is 77.2**, the **exposition mix 75.1**. These are descriptive scores of a proof-planning tool, not publication or referee grades. R6–R10 are reported separately. The R3 house-style if/then check, for example, affects editorial points, not logical validity. No gate applied with the standing conventions in the text. In particular the high R7 and lower R6 are not contradictory: one is about what can be calculated *once the example is in front of you*; the other about how early you know what to try.

## What was reviewed

- The [frozen paper text](baseline/paper.txt), [glossary](baseline/glossary.txt), [local notation assignments](baseline/context.txt) and [formal reading guide](baseline/landmarks.txt) before adapting the structure. Paper IDs and lines in the scores refer to this copy. The intended reader knows quivers and linear algebra but is new to these recognition algorithms. The atlas is a mathematical reference and a tool for assembling a paper, not a talk or a finished submission.
- One rating per criterion across the artifact. The first 126 entries each have a separate actionable note or retention rationale, including the 9 citation cards. The formal reading aids were checked for scope and for consistency with the bundled formal boundary. This is not a writing grade of generated Lean declarations, a new proof audit of Mathlib, or a separate human review of each of 672 possible papers.
- Of 252 criteria, 215 were scored and 37 marked N/A with reasons. All 21 gates are recorded, including the four inapplicable ones. Marks are editorial judgments by the assistant that worked on the atlas. R6–R9 are reconstructions with prior knowledge, **not** independent reader experiments. No score for a changed passage is substituted for the original score.
- The default selected 82 entries. Across [all 672 recorded plans](baseline/routes.json), no proof-only export included `qm`, `qcalc`, `qplane`, `qfive`, `fail`, `twins`, `perturb`, `pivotex` or the historical note `tang`. Nor did all the alternatives need `sharp` or `qualitative`. The latter two should remain optional. The numbers count references, not quality.

## Reader experiments and proposed repairs

**R6 · At `tree` and `checks`.** Before tree normalization, I can compute the period of a given order, but I need to do something without trying every order. The signed tree offsets remove exactly that dependence. Before the mass tests I know that flips halve the taller vector, but I still do not know why arbitrarily small stationary pivots are harmless. The original proof order gave the checks at position 53 and their immediate payoff, `freeze`, only at 73. The entire positive semidefinite argument intervened. Ask first: *Which columns must have a lower height bound?* Answer: only columns that can still change. Retest by covering the checks and predicting which input to a division must be tested before searching for its quotient.

**R7 · Triangle task.** The scored attempt uses the supplied height, local crossing and priority rules, with the worked moves and endpoint covered. Use the upper entries (12, −10, 2) and the row (0, −6, 5). Negate column 2. Priorities are now 1,3,2, although slots still read 1,2,3. At the first contact the frozen pivot 1 subtracts 12 copies from −e₂ and then 10 from e₃. The slots become 2,3,1 and the heights in that order are 6,5,0. The two new columns have contact two. The gap is 1, so the quotient is 5 and the remainder is zero. This reconstructs slots 3,2,1 with heights 0,1,0. A quotient of 4 would give a remainder equal to the divisor, not less. This error check is independent of knowing the endpoint.

With the worked calculation visible, the output columns give the double-arrow chain by congruence. For the same family at m=3 the quotient becomes 3. At m=1 the two heights are 1 and 2, so the **strict** close-pair inequality fails; one must not apply the close-pair algorithm just because an algebraic jump identity exists. The example should be offered before the general cost argument, with the calculation initially folded.

**R8 · Cover `balance`, `single`, `barrier`.** Substituting the cofactor floor 2^(1−n) in the balance statement yields the lower bound used by `single`. `single` supplies both a root bound and a bound on the **difference** of independent contact-two roots; the latter, not just the former, licenses the unbounded quotient search. The barrier statement supplies the completed sweeps **plus one interrupt** needed at `epochs`. I can discard the grid, supporting duals and normalization once those guarantees are obtained. By contrast `projsize` needs the specific W of `epochs`, not an arbitrary upper bound chosen from anywhere. With unrestricted W its logarithm could be arbitrarily big even at fixed input. That is a real statement risk if the card is detached; the earlier statement and glossary identify the intended convention. The revision binds W locally.

**R9 · Revisit the question.** A word of length m looks like an obstacle with binary input. The same example becomes a quotient rather than a word; the plane then supplies the previously given row; the perturbation explains the exact quotient boundary. The frame can be checked without expanding the word. The rank-four example shows why projecting is not enough: equal projection does not test full contact. The last theorem should bring the reader back to this distinction. The two prefix-only analyses do not silently become uniform polynomial bounds.

## R10 · Symbol ledger and substitution test

| Symbol in reviewed version | Type and binding | What a reader can check; repair |
|---|---|---|
| I, Iᵢ, I | Identity in `forms`, right dual column in `clock`, image in `monoe` | Bare I should remain identity. Keep the conventional dual with a type cue and use J_f for the image of a map f. |
| U,E,L | Integral square matrices; L maps input to hidden coordinates | For a column v, Lv is a column and vᵀLᵀELv is a scalar. LᵀEL=U alone is not a real-root assertion. |
| L, S₀ | Positive scalar thresholds in `checks` | The old local reset prevents a fatal ambiguity, but λ₊ and λ₋ carry their polarity into the formula. They lower-bound magnitudes and are both positive. |
| A,F | Algebraic rows, defined from columns and rows of K | A(v), F(v) are scalars. On Q₅ their values sum to 12r−4 on Δ, not the normalized sum; divide by q=4r for x,y. |
| a,b | Eigenrows vs two scalar heights | Write (av)/(bv) for the level. In crossings declare a=h(v), b=h(w). There is no matrix division. |
| Xᵢ, i | Current column, persistent label | An index tracking the third label must still refer to that column after it moves into slot one. Keep the successful convention. |
| W | Endpoint matrix vs maximum initial height | The uses are separated. Repeat the scalar definition at `projsize`; in a publication consider H₀ for that maximum. |
| B | Input vs local log-size exponent in `fpt` | Use a subscripted lowercase b for the latter. Keep input matrix B and its entries bᵢⱼ. |
| l, ℓ, 1 | Interval endpoint, height scale and numeral | Use s₋, s₊ for interval endpoints; keep ℓ for the proof-only height scale. |
| r | Spectral root vs a ratio of height products | Use R_step for the latter. Do not apply an eigenvalue bound to a product ratio. |

These are local decisions, not a rule forcing every uppercase letter to be a matrix. In particular, changing all spectral rows in isolation would break cross-references to the formulas used by the implementation. At the `clock` → `switch` transition, verify orientation: y=Lx implies a hidden functional a becomes aL, not aLᵀ. On a pivot mutation read the entire old matrix before applying the simultaneous update.

## After the feedback

The [updated structure](../SPLIT.md) addresses the biggest problems without grading itself a second time. In the revised reading order the correctness proof finishes before the first dyadic epoch. The default insertion proof no longer needs the signed-frame criterion. Proof-order readers now have optional calculations and background; these are **not** prerequisites in the graph. The `test` card follows the row construction, and the grid alternative carries the identity that was previously only displayed on the other route. Formula changes are reflected in the local key. Not every minor copy-edit in the CSV has been applied.

### Reproducing the accounting

The marks and gate reasons are recorded in `marks.txt` and `gates.txt`, the card findings in `cards.txt`. Run `python3 -I score.py` here or give it the path to the `writing` directory as its first argument. It validates the independent marks against the exported criterion IDs, weights and gate IDs; it does **not** generate opinions. `routes.cjs` is the browser enumeration used on the original page; its captured data is frozen. For validation of the **current** page use `../check-parts.cjs` and the other atlas checks in the README.

Mechanical review used the card bodies and proof paragraphs (13,751 whitespace tokens; approximately 2.75 normalization units of 5,000). Headword definitions were not counted as prose sentence starts. Under R3’s counting bands, 1–5 occurrences in this corpus are in the score-2 range. The clearest repeated house-style departure was if-clauses without explicit “then”; the paper uses them systematically, even allowing exceptions for short instructions. Many are perfectly legible. Of 23 potential adjacent-formula lines, definition lists and equations were mostly benign. The optional `shadow` argument contained the one prose sentence over 35 words when each inline expression counted as one token. Individual judgments and locations are in `scores.csv`.
