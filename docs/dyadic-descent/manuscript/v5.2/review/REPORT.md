# Writing review: v5.1 → v5.2

**Recommendation:** use v5.2 for a mathematical reader evaluating the proof. Keep v5.1 for someone already familiar with the method who wants the short version. The extra six pages are mostly for readers deciding what each step buys. The largest remaining hurdle is the transition from root products to exceptional sequences in §2, not the algorithm itself.

This is an editorial self-review, not independent refereeing, a novelty determination or validation in Lean. The grade concerns what a reader can check from the draft. A ten-point difference does not have a statistical interpretation.

### Scorecard

| Measure | v5.1 | v5.2 |
|---|---:|---:|
| R1 Research paper | 76.1 | 93.5 |
| R2 Statements and proofs | 72.0 | 87.4 |
| R3 Prose and notation | 76.2 | 93.3 |
| R4 Exposition | 61.7 | 86.7 |
| **Paper (40% R1, 40% R2, 20% R3)** | **74.5** | **91.0** |
| **Exposition (50% R4, 30% R2, 20% R3)** | **67.7** | **88.2** |

R5 is diagnostic only; the manuscript has no delivery to score. [The score ledger](scores.csv) includes all 208 criteria, weights, exclusions and evidence for each deduction. The same project rubrics (`writing/rubrics/rubrics.json`) were used on both versions. The baseline was recorded before the rewrite. Scores are 0–3, weighted, divided by 3 times the applicable weights and scaled to 100. A dash excludes the row from both numerator and denominator. Section and composite scores use unrounded inputs. R2-F is for posed solutions and R4-F for exercises; neither applies. R1-A7 drops out when §9 actually answers the question of word length. Using only rows applicable to both drafts gives a baseline paper score of 74.7.

### Why the revisions matter

1. **What failure means.** The first page now asks how to recognise a negative instance, instead of leading with notation. The comparison of the two directed triangles leads to the semidefinite game. Example 4.2 makes the change of reserved vertex concrete: the first two mutations cancel. The algorithm need not find a shortest path.
2. **Why order selection is not enough.** Example 8.3 passes the eigenrow sign test. A difference of two independent roots would have to lie in the radical. The chamber functional would give them identical heights, contrary to Lemma 8.2. Compatibility and the kernel calculation force that same companion. This is a negative instance, not just a poor choice of order.
3. **How precision affects descent.** Follow the pencil on p. 6, the order on p. 14, the vanishing height and diagram on p. 15, and the division on p. 21. Approaching from the right determines a quotient of four, not five. The appendix uses the same comparison without constructing the large integer row.
4. **Which order is changing?** The label carries its height, the slot is its position and the priority lasts only until the next restart. The diagram on p. 20 shows the obstruction to a return crossing. The phase count is not a claim about all pivot schedules.
5. **Why decision differs from search.** §9 proves that the rank-three family needs exactly m mutations with only logarithmically many input bits. The distance observation was already in the project's `docs/moonshots/forks/REPORT.md`. The new contribution here is its role in this exposition, not a priority claim. The argument uses the rank-three mutation rule directly.

### Section subtotals

| Rubric | Section | v5.1 | v5.2 |
|---|---|---:|---:|
| R1-A | Purpose, audience, claims | 70.2 | 88.9 |
| R1-B | Title, abstract, introduction, ending | 79.2 | 95.8 |
| R1-C | Architecture | 74.2 | 92.4 |
| R1-D | Context, credit, citations | 75.0 | 97.2 |
| R1-E | Professional finish | 88.9 | 96.3 |
| R2-A | Theorem and lemma statements | 66.7 | 86.7 |
| R2-B | Definitions | 66.7 | 84.3 |
| R2-C | Justification and logical status | 84.1 | 87.0 |
| R2-D | Proof structure and readability | 68.2 | 87.9 |
| R2-E | Error-resistance | 66.7 | 100.0 |
| R2-F | Solutions module (competition, homework, exercises, prover output) | — | — |
| R3-A | Notation design | 73.0 | 87.3 |
| R3-B | Formulas inside sentences | 79.4 | 96.8 |
| R3-C | Logic words and ambiguity | 64.8 | 92.6 |
| R3-D | Grammar, usage, punctuation | 91.1 | 97.8 |
| R3-E | Sentences, paragraphs, voice, tense, tone | 74.4 | 92.3 |
| R3-F | Typesetting and layout | 77.8 | 94.4 |
| R4-A | Audience and purpose | 60.0 | 90.0 |
| R4-B | Motivation and narrative | 51.5 | 84.8 |
| R4-C | Examples and intuition | 53.7 | 81.5 |
| R4-D | Selection and accuracy | 87.2 | 97.4 |
| R4-E | Readability | 54.2 | 79.2 |
| R4-F | Exercises (N/A if none) | — | — |

### Gates

No applicable cap triggered in this reading. No external originality or formal proof audit is implied. The observations below concern both versions unless a revision is named.

| Gate | Assessment |
|---|---|
| R1-G1 No precise main statement. | §1 specifies the matrix problem, parameters and polynomial claim. |
| R1-G2 Overclaim. | §1 and §9 restrict the result to skew-symmetric input. No claim of a polynomial mutation word. |
| R1-G3 Unsupported foundation. | §2 identifies the representation inputs. The proofs of selection, rounding and termination are internal, not delegated to the code. |
| R1-G4 Copied text or uncredited results. | No uncredited result identified. Draft ancestry and AI assistance are disclosed; this was not a plagiarism scan. |
| R2-G1 False statement. | No false assertion identified in the reviewed draft; see the independent finite checks below. |
| R2-G2 Central gap. | No central dependency found missing in the chain from §2 to §9. The classification inputs in §2 and the sign rotations in §6 merit expert review. |
| R2-G3 Ambiguous main statement. | §1 states the binary cost model; §9 covers all components and both acceptance and rejection. |
| R2-G4 Incomplete solution (module F). | Not a posed solution. |
| R3-G1 Notation collision in a main argument. | Several local reuses cost points, but no conflict changing the interpretation of the main proof was found. |
| R3-G2 Systematic quantifier ambiguity. | The local quantifier deductions in the baseline do not amount to systematic ambiguity. |
| R4-G1 Unlabeled falsehood. | No simplification found that silently changes the theorem. |
| R4-G2 No examples. | The triangle is worked even in v5.1. |
| R4-G3 Wrong audience. | The level rises sharply in §2, not throughout the paper. |
| R5-G1 No takeaway. | The decision problem is explicit on p. 1. Transfer check only. |
| R5-G2 Runs over. | Not a timed talk. |
| R5-G3 The paper on screen. | No slides. |

### R5: transferable lessons, not a talk grade

| Criterion | Page-level assessment or reason for exclusion |
|---|---|
| R5-A1 | §1 → §9: replacing a mutation search by a root certificate returns at the end. |
| R5-A2 | §1 starts with two small triangles, then sets out the prerequisites. §2 is still steep. |
| R5-A3 | §9 ends with the difference between deciding and printing the mutations. |
| R5-A4 | The examples are pitched to quiver researchers; there is no live host or audience to calibrate against. |
| R5-A5 | Title identifies problem and complexity. Abstract gives model and two branches; order terminology remains technical. |
| R5-B1 | Not a lecture. Keep the proof intact, but use §1's shorter route through the triangle for a skim. |
| R5-B2 | Examples 3.2, 6.4 and 8.7 plus §7 show one calculation in stages. |
| R5-B3 | §8 shows the barrier on three labels before proving the full bound. |
| R5-B4 | §1 separates the strategy from §§2–9; the appendix states a separate variant and its caps. |
| R5-B5 | The zero first height in §1 is resolved by right-sided rounding in §7 and quotient four in §8. |
| R5-B6 | §9 answers why an explicit word is too much to ask; no speculative outlook is needed. |
| R5-B7 | §1 prior results and §2 proof inputs are named. The draft still needs publication credits. |
| R5-B8 | No jokes or anecdotes. Not applicable. |
| R5-C1 | The two triangle extremes frame the question; a family of triangles closes the main text. |
| R5-C2 | No clock or time slot. The main proof closes before the optional comparison algorithm. |
| R5-C3 | §1 reading guide, intermediate results, and §9 summary algorithm give re-entry points. |
| R5-C4 | No rehearsal or live delivery to judge. |
| R5-D1 | No slides; not scored. The two diagrams each make one point. |
| R5-D2 | No real-time copying. The step-by-step calculation can be read at the reader's own pace. |
| R5-D3 | No board or presentation technique to judge. |
| R5-D4 | §7 distinguishes marks by shape, not only color. §8 marks the trapped label with a box. |
| R5-D5 | §2 separates U, E, L; §§5–7 remain notation-heavy for oral delivery. |
| R5-D6 | No speaker or room to judge. |

### Checks and limitations

- The expanded TeX sources were checked with the project's `mathlint.py`. The baseline and final files were about 9,746 and 12,514 prose words by that tool, not PDF word counts. Mechanical bands use confirmed violations per 5,000 prose words. Examples of raw candidate changes: sentence-initial bare demonstratives 19 → 0, initial *If* without *then* 17 → 0, adjacent formulas 11 → 5. The last five are lists or paired definitions. The last two overlength candidates are a table and diagram. Literal counts of *any* or *only* are not counts of errors.
- All 48 final labels have uses; the PDF builds with cached Tectonic. The single-arrow and doubled triangles, the pivot, selection, the gap obstruction, the wall and the barrier were checked algebraically or in the rendered document. `check_examples.py` is independent of the solver. It verifies the worked matrix identities, mutation trace, sign inequalities and distance for m from 1 to 10. The argument for all m is in the paper.
- No solver changes. The appendix describes the exact ordered-pair alternative, not a verification of the implementation or of adaptive resumption. The package is a paper and finite checks, not a replacement for the software distribution.
- Next reader test: ask someone familiar with quivers but not this proof to explain why a product of reflections supplies the route lemma (§§2 and 8) and why the adjugate controls a frame the algorithm never sees (§7). If either answer requires reconstructing conventions, spend the next edit there rather than adding another global summary.
