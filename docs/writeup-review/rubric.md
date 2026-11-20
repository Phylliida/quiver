# Rubric for math writeups (from the explainer literature review)

Source: `~/math/math-explainer-litreview/what-makes-a-good-math-explainer-video.md` (2026-11-11).
That review is about videos; each item below translates one of its findings to a written paper.
Evidence tags are the review's: Strong (meta-analyses), Moderate, Suggestive, Craft.
Score each item 0–3: 0 absent/harmful, 1 weak, 2 adequate, 3 exemplary.

| # | Criterion (for a paper) | Video finding it comes from | Evidence |
|---|---|---|---|
| R1 | **Audience and one idea.** Says who it is for, what the single main result is, and what the reader needs to know. | Expertise reversal; "be niche", "know your genre" | Moderate |
| R2 | **Fast motivation.** The first paragraph says what the problem is and why it matters; the main theorem appears on page 1. | SoME 30-second motivation; 86% want the topic named at the start | Suggestive |
| R3 | **Concrete before abstract.** A small worked example appears early and before the general machinery; definitions arrive as destinations, not openers. | Worked examples; concreteness fading; Sanderson "never start with definitions" | Moderate |
| R4 | **Name the tempting wrong idea.** States the natural approaches that fail (and why) and the pitfalls a reader would fall into, before the right idea. | Refutation videos d≈0.8; erroneous examples | Moderate |
| R5 | **Signaling.** Key structure is flagged: roadmap, status table, named steps, one meaning per symbol, notation fixed and consistent. | Signaling meta-analysis d=0.38 | Strong |
| R6 | **Contiguity.** Definitions sit next to first use; an example or figure sits next to the claim it illustrates; forward references are rare and pointed. | Contiguity principle | Strong |
| R7 | **Coherence.** The main line is not interrupted by tangents; side material is in remarks, a later section or an appendix, and each section says why it is needed. | Seductive-details / coherence meta-analyses | Strong |
| R8 | **Segmenting.** Long proofs are split into named steps or lemmas, and each step's result is stated where it is reached. | Segmenting; transient-information effect | Moderate |
| R9 | **Causal links.** Steps and sections are connected by "therefore"/"but"/"so we need", not "next we prove". | Case, craft | Craft |
| R10 | **Active reader.** The reader is given checkable things: small cases to verify, numbers to reproduce, a question before an answer. | Interpolated tests; doing beats watching | Moderate |
| R11 | **Summary.** The paper (and long sections) close by restating what was shown and what remains. | 80% want a closing summary | Suggestive |
| R12 | **Honest status** (project rule, not from the review). Proven / formalized / computed / conjectured is marked at each claim; numerics never stand in for proof. | User's standing rule; guards against the fluency illusion | — |
| R13 | **Reader test.** A fresh reader, asked to *explain* (state the main theorem, run the algorithm on the example, say what is conjectural) rather than to rate clarity, gets it right. | Fluency illusion; test on real viewers by asking them to explain or solve | Moderate |

Process: score → fix the lowest items → recompile → re-score. R13 is scored by a cold reader (a fresh
subagent with no context) answering fixed comprehension questions, never by the author's own sense
of clarity.
