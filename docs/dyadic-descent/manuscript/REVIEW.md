# Editorial audit: dyadic descent

This is a **self-review**, not peer review or a mathematical certificate. Scores are retrospective assessments of the saved builds (39, 45, 46 and 48 pages), using the local research, proof and prose rubrics in `writing/rubrics/`. The first three snapshots were each revised. Evidence refers to stable section numbers or proof names, since page numbers moved. Criterion scores are judgments, not a conversion of regex match counts. I used `mathlint.py` as a screen: flags include ordinary lists, iff statements, and necessary double indices. Counts below are candidates unless described as confirmed. Some style scores in particular are approximate.

## Findings and changes

1. **First draft → revision 1.** Proof gate R2-G2 (cap 50). In the valid-frame invariant, §5 cited (I5) for preservation of real roots after a crossing. That invariant goes in the reverse direction. The replacement proof treats ordinary reflections directly and proves both proposed division outputs are real roots by a recurrence, before the height guard. Defined committed steps and the zero-bit convention, separated guard scopes, repaired two overfull displays, split the height functional from its pullback and corrected the build date. No additional gate was assessed; this was a proof gap, not evidence the theorem was false.
2. **Revision 1 → revision 2.** No further gate identified. The reverse section induction, signs in rerooting and the map between slot and simple coordinates were hard to reconstruct. Expanded the minimum-index case, rewrote the source calculation using one-step matrices, added a coordinate guide, a proof roadmap for the barrier and an explicit pivot example. Rechecked the local IS, ST and NZ conventions.
3. **Revision 2 → revision 3.** No gate identified. Clarified positive versus merely successful comparisons, the two-stage failure rule, and notation for seed matrices. Added a rank-four computed example separating a passing sign test from a successful descent. Expanded the raw rank-two calculation and marked the difference between a computed trace, a proof, and the formal specification.

## Results

Scores are 0–3 with `–` for not applicable. Use weights in the table, divide by three times the applicable weight sum, and apply gates before the 40:40:20 combination. The final column is **not** a probability of correctness. No competition-solution module or talk rubric applies.

|Section|Draft|Rev 1|Rev 2|Rev 3|
|---|---:|---:|---:|---:|
|R1-A|66.7|77.8|83.3|88.9|
|R1-B|87.5|91.7|100.0|100.0|
|R1-C|80.3|80.3|95.5|98.5|
|R1-D|56.4|71.8|79.5|79.5|
|R1-E|70.8|83.3|91.7|91.7|
|**R1**|73.6|81.0|90.5|92.6|
|R2-A|60.0|71.1|80.0|88.9|
|R2-B|56.9|68.6|86.3|92.2|
|R2-C|55.1|73.9|94.2|94.2|
|R2-D|66.7|74.2|92.4|92.4|
|R2-E|80.0|80.0|86.7|100.0|
|R2-F|–|–|–|–|
|R2 uncapped|61.0|72.8|89.0|92.7|
|**R2**|50.0|72.8|89.0|92.7|
|R3-A|61.9|66.7|79.4|79.4|
|R3-B|63.5|73.0|81.0|81.0|
|R3-C|63.0|70.4|70.4|70.4|
|R3-D|75.6|80.0|80.0|80.0|
|R3-E|66.7|66.7|76.9|82.1|
|R3-F|66.7|77.8|88.9|88.9|
|**R3**|65.6|71.6|78.4|79.1|
|**Paper**|62.6|75.8|87.5|89.9|

## What I would ask a human reader to check

- §7: the use of the inverse column sign in the Nakanishi–Zelevinsky recurrence with these arrow conventions.
- §8: the projector normalization, wall indices, and degree bound for the final rounding argument.
- §9: transfer of the radical support at the first block and the signs of the second game.
- Editorial: compress the remaining long paragraphs and confirm bibliography versions and author credits before public circulation.


## R1

|Criterion|Weight|Draft|Rev 1|Rev 2|Rev 3|Evidence / remaining issue|
|---|---:|---:|---:|---:|---:|---|
|R1-A1 The paper has a definite contribution|3|3|3|3|3|Main Theorem: one recognition question and one bit bound.|
|R1-A2 A definite audience, served consistently|3|2|2|2|3|§§2,7: initial categorical jump; dictionary, coordinate guide and expanded rerooting reduce the prerequisite load.|
|R1-A3 Claims are calibrated|3|2|3|3|3|§5 forward transport unsupported initially; main claim consistently limited to skew-symmetric decision.|
|R1-A4 Epistemic status is labeled everywhere|3|2|2|3|3|Appendix B separates executable and transcription; final Appendix A marks rejection trace as computed.|
|R1-A5 Novelty is stated against prior work|3|2|2|2|2|§1 compares Tang's method at theorem level but not all competing algorithmic work.|
|R1-A6 Big claims survive the skeptic's checks|3|1|2|2|2|§5 invariant repaired; §§7–8 still deserve independent verification against conventions and constants.|
|R1-A7 Open questions are recorded precisely|1|–|–|–|–|No open-problem survey; limitations on producing a word stated instead.|
|R1-B1 Layered summaries|2|2|2|3|3|Abstract, §1 roadmap and §10 proof now operate at three levels of detail.|
|R1-B2 Specific, informative title|2|2|3|3|3|Initial long title wrapped after “polynomial”; new title fits two balanced lines.|
|R1-B3 Self-contained abstract|2|3|3|3|3|Abstract identifies input type, binary encoding, order, descent and separate semidefinite treatment.|
|R1-B4 Main results reached early|3|3|3|3|3|Main Theorem at the start, before setup.|
|R1-B5 Genuine, proportionate motivation|2|2|2|3|3|§1 triangle family: now gives the actual rank-three decrement, not just the growth order.|
|R1-B6 Techniques and key idea previewed|2|3|3|3|3|§1 hidden frame and the three obstacles preview both the proof and the algorithm.|
|R1-B7 Roadmap|1|3|3|3|3|§1 reading guide explicitly routes proof readers and implementers.|
|R1-B8 Strong opening|1|3|3|3|3|Two contrasting triangles open the problem without machinery.|
|R1-B9 Ending adds something or is absent|1|3|3|3|3|§11 ends by joining time and correctness; appendices have distinct jobs.|
|R1-C1 Organized for the reader|3|2|2|3|3|§1 notation table and local summaries make it possible to read §§4–5 separately.|
|R1-C2 Dependency order respected|3|3|3|3|3|§3 proves affirmative certification before the completeness hypotheses in §§6–8.|
|R1-C3 Explanation before technicality|2|2|2|2|3|§9 now states the insertion problem before introducing its norm-two counting device; some early lemmas remain terse.|
|R1-C4 Milestones are stated results|2|3|3|3|3|§§4–5 split soundness, termination and valid-input completeness into distinct results.|
|R1-C5 Lemmas well designed|2|2|2|3|3|§7 separates dual signs, transport, stabilization, flip invariance and selection.|
|R1-C6 Importance is visible|2|2|2|3|3|§8 now motivates the final precision independently of the implementation.|
|R1-C7 Formal and informal kept apart|2|3|3|3|3|§10 states the decision procedure separately from its proof; §11 separates arithmetic from the decision logic.|
|R1-C8 Sections signposted|1|2|2|3|3|§7 now announces the role of the three steps before the dual calculations.|
|R1-C9 Locality and reminders|1|2|2|2|2|§§6–8 require flipping back for the convention for p,q and projectives.|
|R1-C10 Nothing superfluous|2|2|2|3|3|Unused sign-stability lemma removed from end of §6.|
|R1-C11 No repeated proofs|1|3|3|3|3|§8 uses a complementary spectral-projector calculation rather than repeating §3.|
|R1-C12 Tells what to remember|1|3|3|3|3|§10 last paragraph explains why the final rounded run need not imitate the exact one.|
|R1-D1 Citations carry locators|2|1|2|2|2|§7 NZ has precise theorem numbers. Sign coherence still located indirectly through NZ rather than a numbered DWZ result.|
|R1-D2 Versions identified|1|2|2|2|2|§2 ST specifies preprint numbering; not every other preprint is pinned to a particular revision.|
|R1-D3 No reliance on unavailable work|2|3|3|3|3|No reliance on internal notes for cap or pivot; Appendix B explicitly optional.|
|R1-D4 Accurate, specific credit|3|1|2|2|2|Initial credits too narrow. Front matter now credits the supplied implementation and project; collaborator history not independently established.|
|R1-D5 Citation phrasing encodes reliability|1|2|2|3|3|§3 distinguishes motivating Ringel citation from the pencil proof actually used.|
|R1-D6 Informative citations|1|2|2|3|3|§§2,7 explain adapted inverse-Coxeter and left-end recurrence conventions.|
|R1-D7 Own earlier work restated, not recycled|1|2|2|3|3|Earlier project arguments on sections and caps restated with derivations; appendix distinguishes formal routes.|
|R1-D8 Bibliography correct and consistent|1|2|2|2|2|References: IS/ST/Ringel page ranges checked; not every reference verified against publisher records.|
|R1-D9 Acknowledgments complete|1|1|2|2|2|Front note now identifies provenance without assigning authorship; named credits require the owner's review.|
|R1-E1 Standard format|1|2|3|3|3|Initial build date was 1979. Revised amsart heading uses an explicit draft month.|
|R1-E2 Single numbering sequence|1|3|3|3|3|Common numbering across algorithms, theorems and examples within sections.|
|R1-E3 Proofread|2|1|2|2|2|Initially two protruding displays; final PDF has no overfull boxes. Dense inline notation still calls for copy-editing.|
|R1-E4 Figures accessible and self-sufficient|1|–|–|–|–|No figures. Tables considered under layout and reproducibility.|
|R1-E5 Reproducible computations|1|2|2|3|3|Appendix A supplies binary input order, commands, and state inspection; no benchmark or experimental theorem.|
|R1-E6 Professional tone|2|3|3|3|3|Tone of §11 separates the model from implementation claims.|
|R1-E7 Reader's aids appropriate to length|1|2|2|3|3|Contents, notation table, reading paths and Appendix B crosswalk.|

## R2

|Criterion|Weight|Draft|Rev 1|Rev 2|Rev 3|Evidence / remaining issue|
|---|---:|---:|---:|---:|---:|---|
|R2-A1 Statements are self-contained|3|2|2|2|2|§§3,7 use ambient wild and labelling assumptions; theorem headers not always readable in isolation.|
|R2-A2 Statements are short|2|2|2|2|2|Sweep anatomy in §5 still bundles four assertions.|
|R2-A3 Exactly the right hypotheses|3|1|2|3|3|§§4–5 now specify successful state boundaries, nonempty descent and bit-length convention; §7 has the relabelling convention.|
|R2-A4 States what is actually proved, in usable form|2|2|3|3|3|§4 exact upper bound now uses an inequality on initial fuel; §10 states precisely acceptance iff mutation-acyclic.|
|R2-A5 Statements are introduced|1|2|2|2|3|§6 positivity and §7 rerooting now get motivation; some setup results still introduced immediately.|
|R2-A6 Labels reflect roles|1|2|2|3|3|Eventual shift and spectral data labels now identify the actual conclusion.|
|R2-A7 Quantifiers in statements are explicit|3|2|2|2|3|§7 explicitly chooses a common K and bounds the index in transport; §10 covers empty input.|
|R2-B1 Definitions only define|2|3|3|3|3|Definitions of a frame and validity list conditions, not consequences.|
|R2-B2 Definitions are precise and readable|3|1|2|2|3|§4 distinguishes a committed state from a temporary computation and separates D4's substeps.|
|R2-B3 Every nonstandard term is defined|3|2|2|3|3|§§2,4,9 specify root signs, bit length at zero, and source firing.|
|R2-B4 Minimal, standard terminology|2|2|2|2|2|§§4–5 use local terms traveller, goal, ghost and interval in close succession.|
|R2-B5 Names fit their concepts|1|3|3|3|3|§5 barrier and §8 wall terms correspond to fixed order and scalar inequalities.|
|R2-B6 One term, one sense|3|1|2|3|3|§5 separates the hidden functional from its pullback; §8 uses a separate scaling symbol.|
|R2-B7 Definitional choices explained|1|2|2|3|3|§8 motivates the irrational factor and the neighboring-chamber trick.|
|R2-B8 Complicated definitions come with examples|2|1|1|2|2|§§4,9 and Appendix A now have examples; §6 still lacks a numerical section example.|
|R2-C1 Every justification is locatable|3|1|2|3|3|§5 forward real-root preservation now proved directly, §7 NZ inverse formula explained.|
|R2-C2 The status of every claim is clear|3|2|2|3|3|§§10–11 separate deferred numerical termination and logical correctness; appendix identifies machine scope.|
|R2-C3 No "clearly" as a substitute for a reason|3|3|3|3|3|No “clearly” or “obviously” carrying arguments in the proof or lint output.|
|R2-C4 Hypotheses are visibly used|2|2|2|3|3|Reality, integrality and independence used separately in §5 strict gap and §8 norm bounds.|
|R2-C5 Choices and reductions are justified|3|1|2|3|3|§6 missing reverse section case expanded; §7 labels and global signs tracked.|
|R2-C6 Deferred claims are discharged, and there is no circularity|2|2|3|3|3|§8 avoids the apparent loop between size of bases and least simple height by a good auxiliary parameter.|
|R2-C7 Cited results are quotable|2|2|2|2|2|§2 states exact form of IS and ST, §7 spells out NZ. External literature conventions still need human review.|
|R2-C8 No false statements, even temporarily|3|1|2|3|3|§4 fixed state scope, zero-height fuel and quotient block. No additional false statement identified on review.|
|R2-C9 Difficulties are not glossed over|2|1|2|2|2|§8 parts 3–6 explicit but dense: projector, H-star substitution, and logarithmic estimates merit checking.|
|R2-D1 Strategy announced and progress signposted|2|2|2|3|3|§5 roadmap gives three obstructions before the invariant proofs.|
|R2-D2 Sketch before long proofs|2|2|2|3|3|§7 now explains columnwise exceptions before the long shift proof.|
|R2-D3 The crux is isolated and highlighted|3|2|2|3|3|§§5,8 separate barrier preservation and avoiding small-height circularity.|
|R2-D4 Detail is calibrated|3|1|2|2|2|§§5,7 expanded substantially. §8 exponent arithmetic and §11 Sturm remain compact for this audience.|
|R2-D5 Long arguments are decomposed|2|3|3|3|3|§8 proof has six titled steps and §11 separates mathematical subroutines.|
|R2-D6 Proofs run forward|2|2|2|3|3|§7 moves from transport to local change to stabilization with the same labelling.|
|R2-D7 Computations are readable|2|1|2|2|2|§4 overlong display repaired and §7 matrices abbreviated; §5 preservation and §7 rotation still inline-heavy.|
|R2-D8 Cases are complete and separated|2|2|2|3|3|§6 handles both extrema of the section and §9 covers both pivot sign cases.|
|R2-D9 Inductions are explicit|1|2|2|3|3|§5 interval invariant initialized and preserved; §6 reverse induction now explicit.|
|R2-D10 Contradiction is used only when it does real work|2|3|3|3|3|§3 contradiction rules out a positive-axis convergence obstruction; §5 uses the finite inversion set essentially.|
|R2-D11 Easier parts first|1|3|3|3|3|§10 immediate acyclic case and direct soundness precede hidden-basis completeness.|
|R2-E1 Sanity checks are present|2|2|2|2|3|Reproducible YES, spectral NO, blocked insertion and post-sign-test NO in final draft.|
|R2-E2 The argument does not prove too much|2|3|3|3|3|§10 first extension failure never used as a negative certificate; §11 costs do not assume success.|
|R2-E3 Verification is modular|1|2|2|3|3|Main theorem depends on separate §10 and §11 statements; §5 forward transport no longer depends on a reverse claim.|
|R2-F1 Answer first|2|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F2 All directions present|3|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F3 Key idea labeled; claims isolated|2|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F4 Passes the detail test|2|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F5 Citations do not trivialize|1|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F6 Answers the question asked|2|–|–|–|–|Competition/solution module not applicable to a research manuscript.|
|R2-F7 Clean presentation|1|–|–|–|–|Competition/solution module not applicable to a research manuscript.|

## R3

|Criterion|Weight|Draft|Rev 1|Rev 2|Rev 3|Evidence / remaining issue|
|---|---:|---:|---:|---:|---:|---|
|R3-A1 One symbol, one meaning; one meaning, one symbol|3|1|1|2|2|§5 pullback, §8 scalar and §7 seed matrix disentangled. Local reuse of P and H persists in §§4,8,11.|
|R3-A2 Conventional letter roles respected|2|2|2|2|2|§7 uses D for the dual matrix but §9 uses D for the pivot companion. Both explicitly scoped.|
|R3-A3 Related objects get related names|1|2|2|3|3|Cartan C and seed matrix now visually differentiated; upper and lower eigenrows use paired subscripts.|
|R3-A4 No confusable glyphs|1|2|2|2|2|§7 lowercase l for the left dual can look like a numeral one.|
|R3-A5 Notation is minimal and purposeful|2|2|2|2|2|§§7–8 require a substantial notation inventory despite local abbreviations.|
|R3-A6 No heavy indices|2|1|1|1|1|§7 translated seed indices and §6 doubly indexed walls remain dense. Lint flags many benign two-level indices too.|
|R3-A7 Constants and asymptotics have stated dependence|2|3|3|3|3|§11 defines polynomial in n,s and separately states bit versus arithmetic cost.|
|R3-A8 Notation is not cute or private|1|3|3|3|3|§2 usual Euler and reflection notation; no ad hoc glyphs for elementary operations.|
|R3-A9 Global and local notation are placed appropriately|1|1|2|3|3|§1 coordinate guide now lists recurrent matrices; §7 temporary A,C,D explicitly scoped.|
|R3-A10 Notation is reinforced in passing|1|2|2|3|3|§10 restates spectral row construction and order orientation at the point of use.|
|R3-A11 Levels are distinguished|2|1|2|3|3|§5 input versus hidden space explicit; §7 slot to vertex indexing specified.|
|R3-A12 Notation matches the field|2|3|3|3|3|§2 identifies exchange-sign convention; §7 records re-rooting conventions.|
|R3-A13 Formulas are typeset unambiguously|1|2|2|2|2|§8 uses both scalar v and its evaluation v(g); some long chains still require careful parsing.|
|R3-B1 Formulas are punctuated as parts of sentences|2|2|2|2|2|Several §8 displays lead directly into lower-case explanations with dense punctuation.|
|R3-B2 No sentence starts with a symbol or numeral|2|2|3|3|3|Initial §6 Q and §9 S at sentence starts repaired; no further lint candidates.|
|R3-B3 Adjacent formulas are separated by words|2|1|1|1|1|Several short adjacent formulas in §4 initialization and §8 constants, even allowing natural lists.|
|R3-B4 No logic symbols or blackboard abbreviations in prose|2|3|3|3|3|Lint found no blackboard abbreviations or symbolic implication used as a prose connective.|
|R3-B5 Verb in words; formulas as noun units|2|2|2|2|2|§4 D1 and D3 lists use formula-style fragments, not full sentences.|
|R3-B6 Variables are declared before use|2|1|2|2|2|Definitions of local quantities in §§4,7 sometimes follow the first displayed use.|
|R3-B7 Every new symbol has a type and a logical status|3|2|2|3|3|§2 indicators, tree labels and §4 state conventions now explicit.|
|R3-B8 Restrictions in words|1|2|2|2|2|§6 parenthesized domains and §7 root indices sometimes follow rather than precede their use.|
|R3-B9 Sentences read aloud naturally|1|1|2|2|2|§7 multiple primes and nested indices are hard to read aloud.|
|R3-B10 Each equation's logical role is in words|2|2|2|3|3|§8 projector and coordinate inequalities get a lead-in explaining what is being bounded.|
|R3-B11 Formulas and notation are referred to cleanly|1|2|3|3|3|§7 symbolic plurals in duals and indicator sums replaced by nouns.|
|R3-B12 Lists and ellipses are correct|1|3|3|3|3|§2 lists and §6 cyclic relabellings show both endpoints.|
|R3-C1 No alternative reading|3|1|2|2|2|§4 traveller versus lower-priority partner is now distinguished but still requires attention.|
|R3-C2 Quantifiers are explicit everywhere|3|2|2|2|2|§7 ambient seed hypotheses span several paragraphs. Domain restrictions generally explicit.|
|R3-C3 "Any" only when unambiguous|1|3|3|3|3|Uses of any in §3 and §11 are universal or ordinary negative constructions.|
|R3-C4 Conditionals are well formed|2|2|2|2|2|§4 uses imperative conditionals; §7 has some mathematical if-clauses without an explicit then.|
|R3-C5 Pronouns and demonstratives have clear referents|2|2|2|2|2|§9 pivot proof uses short backward references to the cycle support.|
|R3-C6 Connectives are chosen precisely|2|2|2|2|2|Repeated causal “as” in §§5,7; generally resolvable by context.|
|R3-C7 Modifiers are placed correctly|2|2|2|2|2|Several placement-sensitive modifiers in §§4,7. Many lint hits for only are harmless equivalences.|
|R3-C8 Sentences parse left to right|1|1|2|2|2|§7 transport is improved; §8 projector proof remains clause-heavy.|
|R3-C9 Precise relational vocabulary|1|3|3|3|3|§§4–5 consistently distinguish positive contact, shorter height and lower priority.|
|R3-C10 No overloaded words or redundant qualifiers|1|2|2|2|2|“Order” serves for a vertex permutation and matrix size; usually clear by context.|
|R3-D1 Correct, standard English|2|2|2|2|2|Generally standard English; compressed §4 pseudocode occasionally reads as a fragment.|
|R3-D2 That/which used consistently|1|3|3|3|3|Restrictive clauses in §10 and descriptive clauses in §11 are distinguishable.|
|R3-D3 Commas serve the logic|1|2|2|2|2|Long lists and interrupting clauses in §§5,7 still tax comma placement.|
|R3-D4 Independent clauses are joined correctly|2|1|2|2|2|Several adjacent clauses linked with so or hence in §5; lint also flags valid dependent clauses.|
|R3-D5 Spelling and confusable words|1|3|3|3|3|No confirmed spelling errors in reviewed displayed text and front matter.|
|R3-D6 "non-" without a hyphen|1|3|3|3|3|Nonnegative and nonzero consistent; non-oriented retained as a deliberate field convention.|
|R3-D7 Hyphens and dashes|1|2|2|2|2|Hyphenation of compound modifiers such as upper labelled could be regularized further.|
|R3-D8 References by number, capitalized|1|3|3|3|3|Numbered references with automatic links to definitions and theorems.|
|R3-D9 No informal register|1|3|3|3|3|No contractions or exclamations in the prose.|
|R3-D10 No filler or dead phrases|1|2|2|2|2|§3 “in terms of” and §4 repeated procedural reminders could be shortened.|
|R3-D11 Articles used correctly|1|2|2|2|2|Some compact formula introductions omit articles, e.g. §7 transport facts.|
|R3-D12 Numbers: numerals for values, consistently|1|3|3|3|3|Binary values and multiplicities as numerals; simple counts in narrative as words.|
|R3-D13 One dialect throughout|1|2|2|2|2|Traveller/neighbour and normalize/labelled are compatible with Oxford spelling; no complete dialect audit.|
|R3-E1 Short, single-minded sentences|2|1|0|0|1|Long sentences in §§4–7. Roughly thirty candidates per draft; mathematical lists and code require manual filtering.|
|R3-E2 Subject early, active voice, no noun stacks|1|2|2|2|2|§§3,7 often delay the active verb until after hypotheses and indices.|
|R3-E3 Rhythm and emphasis|1|2|2|2|2|Dense §8 estimates benefit from paragraphs but still have repeated consecutive displays.|
|R3-E4 Parallel structure for parallel content|1|2|2|3|3|D4 steps now parallel; §9 two sign cases separately listed.|
|R3-E5 Paragraphs are units|2|1|2|3|3|§7 rerooting and §9 pivot calculations now broken at logical transitions.|
|R3-E6 Consistent voice|1|3|3|3|3|First-person plural for argument, imperatives for algorithms.|
|R3-E7 Present tense for mathematics, with tenses consistent|1|3|3|3|3|Mathematical assertions present tense, experimental trace distinguished in the past tense.|
|R3-E8 Respectful tone|2|3|3|3|3|No dismissive language or appeal to obviousness in difficult steps.|
|R3-E9 Repetition used well|1|2|2|3|3|§10 restates indispensable hypotheses instead of repeating the proofs.|
|R3-E10 Plain, precise words|1|2|2|2|2|§7 and §8 still contain compact technical phrases such as transported dual matrices.|
|R3-F1 Displays and equation numbers used purposefully|1|2|2|3|3|§4 crossing identities and §7 update calculations now displayed separately.|
|R3-F2 Page balance|1|2|2|2|2|Final build has one underfull vertical box in §4; no figure layout issues.|
|R3-F3 Breaks and spacing|1|1|2|3|3|Initial §2 and §4 horizontal overflow eliminated, final PDF text and references checked.|
|R3-F4 Proof and heading conventions|1|2|3|3|3|amsart theorem environments consistent; incorrect reproducible-build date removed.|
|R3-F5 Restraint with typographic tools|1|3|3|3|3|Restrained black body text, headings and linked references; no decorative graphics.|
|R3-F6 Mathematical typography|1|2|2|2|2|§8 uses multi-letter interval endpoint variables and some compact log notation.|
