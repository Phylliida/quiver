# Open problems

Grouped by topic. "Prompt" means a self-contained prover prompt exists in the repo.

## Decidability

| problem | notes |
|---|---|
| **Corank 2**: decide B ~ B* for all-even B of corank 2 with a positive weak-budget kernel vector | prompt: `docs/kernel-descent/PROVER-PROMPT-DECIDE.md` Target A. Corank 1 is decidable and large corank undecidable; restoring groups in corank 2 are trivial or ℤ [paper] |
| **Polynomial time** for corank-1 weak-source classes, modulo graph isomorphism | same prompt, Target B; plain descent is exponential, so acceleration is needed |
| minimum corank for undecidability | between 2 and the corank of the 264-vertex construction |
| C-matrix dichotomy: which half fails for the 244-vertex B₀ (seed membership vs C-matrix growth)? | queued for Lean as the dichotomy itself |
| linear-in-X descent for mutation-acyclicity in every rank and type (would cut the exponent 272) | `docs/RESULTS.md`, `docs/adjacent-descent/` prompts |
| mutation equivalence in polynomial time when one side is mutation-acyclic (labelled), or via GI (unlabelled) | RESULTS |
| smallest rank of a counterexample to (mutable-part) eventual sign coherence | the 16-vertex example is known; rank 3 abundant is true (B–N); ranks 4–15 open. Also: prove that the example's C-entries all → ∞ (GN Remark 2.4(3)) |
| Lean: formalize the 16-vertex (ESC) counterexample | Theorem A / `run_ge` plus block gathering (close to our pair extraction) and G ∩ Gᵀ = {I} |

## Size of undecidable quivers

| problem | notes |
|---|---|
| **x₀-isotropy conjecture** (would unlock stage 3, 4m + 2): bil(z_h, z_h) ≥ 0, with equality iff h ∈ C | numerically supported (37k words); `SELF-CANCEL.md` stage 3 |
| synchronization: replace ℤ in the 16-vertex register's F₃ ×_ℤ F₃ by an undecidable quotient | the main route below 50 vertices |
| ~~programmable selector~~: done by the prover (59 → 47 → 43; **35** with Ren's 3-relator universal group) [paper] | now open: **make the 35-vertex reduction CEP-free** (prompt `docs/size-reduction/PROVER-PROMPT-CEPFREE-35.md`) and audit the selector soundness |
| **import Ren's 3-relator universal group** (as was done for KLR) | gives 100 vertices in our verified SC2 pipeline, ~52 with small cancellation. Lean code located (`32805433/Small-Groups`, Lean 4.35, 89k-line cone); plan in `docs/size-reduction/REN.md`; queued |
| a baseline quotient containing ℤ * S₄ | would enable the octahedral initializer (39) |
| **31 vertices**: choose g₁, g₂, g₃ so that ⟨T, G \| [T², G], θ(g_i)g_i, θ(h_{g_i})h_{g_i}⟩ is undecidable (four-batch baseline) | the old centralization argument fails (counterexample in C₂ * C₂); the prover suggests adapting Ren's construction |
| **27/31 vertices: norm-relation presentations** | find an undecidable (or universal) group presented by relators of the forms θ(w)w or [x,y] with θ(x) = x⁻¹, θ(y) = y⁻¹, embeddable in the 27-vertex platform's programming kernel |
| five-norm presentation | saving one infrastructure norm gives a selector-free 34 (the prover's next target) |
| ~~**CEP-free (r+3)-norm theorem**~~ | **done** [Lean]: `NormRoute.normThm` (2026-12-01, CEP replaced by the symmetric small-cancellation embedding `symm_twist_mem_iff`) — it underlies the verified 54/62/38 quivers; unconditional k ≤ 5 instance `CMatDichotomy.normThm_le5`. Still open: the 35-vertex step (★) in `PROVER-PROMPT-CEPFREE-35.md` (S₃-closed window certificate; route in `docs/formalization-survey/misc/CEPFREE-ASSESSMENT.md` §4) |
| stage-3 re-audit of the flag argument | queued; if valid, 4m + 2 (KLR 242, Collatz 194) |
| ~~small cancellation formalized (Collatz 100, KLR 124)~~ | **done** (2026-12-01): `SmallCancel.QuiverJ.collatz_quiverJ_iff` (Mat 100) and `klrSourceJ_undecidable` (Mat 124), standard axioms |
| an 8-relator group with undecidable word problem | would push the 4m+2 architecture below 50 |
| a shorter KLR long relator (currently ~5·10²¹ letters) | would make `klrSource` printable |

## Collatz

| problem | notes |
|---|---|
| ~~Lean: distance ≥ 8T(n) − 4, then an upper bound, the 196-vertex transfer, digit-weighted~~ | **done** (2026-12-01): `collatz_distance_lower`, `collatz_distance_upper`, `collatz196_distance_fin`, `tern_distance_digits` (see COLLATZ.md) |
| exact Θ(digit complexity) distance on one fixed verified family | prover claims at 206 vertices, conditional. Binary family: impossible by our method (area ceiling, `DISTANCE-BLUEPRINT.md` §8). **In progress:** ternary group plus van Kampen band argument on top of `SmallCancel/Diagram` (`docs/collatz/BAND-BLUEPRINT.md`); no external formalization of corridors found |
| shortest mutation certificates; distance vs stopping time vs proof area | research questions |
| composable quiver arithmetic: chain ReLU-type gates inside one fixed principal block | the linear average channel is the obstruction; idea: reconfigurable opposite-column pairs |
| compress the direct quiver computer further (now 36,241 vertices for one push, down from 5.9·10⁸) | next ideas: reusable subroutines, a binary instruction pointer; which transition graphs admit affine legality tests? |

## Structure

| problem | notes |
|---|---|
| is the polygon-area invariant new? | no hit in a quick search; ask an expert |
| classify rank-4 restoring groups | free hyperplane stabilizers, separation [paper] |
| cone theorem in Lean (t = 1 first) | needs representation-theory infrastructure |
| RACG embedding in Lean | via Tits' word problem rather than CAT(0) |
| two-data-row rigidity | needed for the prover's distance claims and stage 3 |
| single-selector rigidity (original 18-vertex weights): every selector's visible stabilizer image has an injective or abelian projection | 17,580 selectors and all one-sided words through length 18 support it [num]; equivalent to "no selected F₂ × F₂". False for redesigned weights (the 23-vertex selector) |
