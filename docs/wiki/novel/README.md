# Novel results

Everything the project has proved that we believe is **new**, as opposed to formalizations of known theorems.
Each entry says how sure we are that it is new and how it is verified.

## Novelty tags
- **[new: checked]**: a literature check was done (agent report linked) and found nothing, or the source authors state
  the problem is open. Still not refereed.
- **[new: likely]**: no hit in a quick search; needs an expert check.
- **[new proof]**: the theorem is known; our proof route is different from the published ones (as far as we know).
- **[first formalization]**: a known theorem; as far as we know, the first machine-checked proof.
- **[erratum]**: an error found in a published or circulated paper (the precise statement and the counterexample).

Verification tags (as in the rest of the wiki): **[Lean]** (standard axioms only, theorem names given), **[paper]**
(written proof, not refereed), **[num]** (exact computation).

## Pages
| page | contents |
|---|---|
| [SURVEY-2026-12.md](SURVEY-2026-12.md) | results of the formalization survey (2026-12-07/08): cluster theory, invariants, singularities, logic, plus first formalizations |
| [ERRATA.md](ERRATA.md) | errors found in the literature and in our own writeups |
| [INDEX-EARLIER.md](INDEX-EARLIER.md) | the earlier project (whole-repo sweep, agent NOVEL 2026-12-08): [DECIDABILITY.md](DECIDABILITY.md), [STRUCTURE.md](STRUCTURE.md), [UNDECIDABILITY.md](UNDECIDABILITY.md), [SIGN-COHERENCE.md](SIGN-COHERENCE.md) |
| [COVERAGE.md](COVERAGE.md) | checklist of every repo area and where its results are listed |

## Conventions
- One line per result: statement, tags, Lean names (or paper/section), and the evidence for novelty.
- A result only goes here with an honest novelty tag; when in doubt use **[new: likely]** and say what was searched.
- Prover-log claims that are not verified in Lean or checked on paper do not go here (they stay in the topic pages
  with **[paper]**/**[num]**).
