# Draft prompts for queued agents (coordinator)

Common header for every prompt:
> You are agent **<ID>** of the formalization-survey program in /home/bepis/math/quiver-mutation.
> First read, completely: `docs/formalization-survey/COMMON.md` (binding rules: parallel safety, zero axioms, no
> hypotheses, no git writes, journal, do NOT read conversation logs/transcripts), then `docs/formalization-survey/REPORT.md` §<sec>.
> Your Lean directory: `lean/QuiverMutation/<Dir>/`. Your journal: `docs/formalization-survey/agents/<ID>.md`.
Common footer: "Only a complete proof is wanted. Final report as in COMMON.md."

## FPA — FPST item 1: combinatorial proof of the Euler-pairing invariance (dir `FPST`, docs `docs/formalization-survey/fpst/`) — LAUNCH FIRST
Sources: `docs/papers/fpst-morsifications-1711.10598/fpst14.tex` (FPST; quiver of a divide Def `def:quiver-of-divide`,
Thm 4.4 `th:quiver-determines-topology`, Prop `pr:top-inv-from-B`: n = μ, r = n − rank B + 1, δ = n − rank B/2) and
`docs/papers/monodromy-plane-curves-2608.12484/` (Casals 2026: Main Theorem; graded QPs §2; equivariant Euler matrix
`Eul(t)_{ij} = (1−t)δ_ij − Σ_{a:j→i} t^{d(a)} + Σ_{a:i→j} t^{1−d(a)}` (1Intro.tex eq. euler-formula-intro, §3
`def:euler`, `thm:unique-fence-G1`); its cokernel over ℤ[t^{±1}] is a mutation-class invariant, proved categorically —
"a combinatorial proof of such fact remains unknown to the author"; §3 `lem:FN-comparison`: for trees with d = 0,
E = Uᵀ − tU with U the Fomin–Neville unipotent companion). Fetch Fomin–Neville arXiv 2406.03604 and Neville
2409.17832 into `docs/papers/`.
Goal (complete, Lean, standard axioms, unconditional): (1) Phase 1 note `docs/formalization-survey/fpst/EULER-NOTE.md`:
a combinatorial proof that the ℤ[t^{±1}]-module coker E(t) is invariant under (graded) mutation, in exactly the
generality of Casals' invariance statement (state his graded mutation rule for d and the homogeneity condition
precisely), e.g. by exhibiting an explicit M(t) ∈ GL_n(ℤ[t^{±1}]) relating E before and after one mutation (compare
FN/NT: proper mutation acts on companions by integral congruence, `U_t = C_tᵀ U_0 C_t` in Lean for mutation-acyclic
quivers, `BraidCompanion.lean`, `ProperOrders.lean`, `SeedOrder.lean`). (2) Formalize it: definitions (graded quiver as
skew matrix + arrow grading data, E(t) over `LaurentPolynomial ℤ`, graded mutation), the invariance theorem
(cokernels isomorphic as modules, hence equal determinants up to units ±t^k), and corollaries: the one-variable
polynomial det E(t) and the rank invariants r, δ of FPST Prop `pr:top-inv-from-B` are mutation invariants of
graded quivers (rank part may cite `Inv/` from agent QW once committed). (3) Lean instances: for the trees/ADE case
recover Casals `lem:FN-comparison`.
Barriers: Casals' proof uses Ginzburg dg algebras (not in the library); our library has no potentials — if the
homogeneity condition needs a potential, define the minimal combinatorial data needed (e.g. the face cycles of a
plabic fence) and state the restriction honestly.

## FPC — FPST items 2+3: deciders on morsification quivers + decidability note (dir `FPSTData`, docs `docs/formalization-survey/fpst/`, scripts `docs/formalization-survey/fpst/scripts/`)
Goal: (1) implement (Python, exact integers) FPST's quivers of divides for the explicit families in FPST (quasi-
homogeneous x^a = y^b via Chebyshev/Lissajous divides, the plabic-fence quivers of Casals §4–5/§7, ADE, the examples in
FPST figures), with tests against the figures; (2) run `mutation_acyclic.py` (and `mutation_acyclic_bounded.py`) on
them: which singularities give mutation-acyclic quivers; for those, mutation equivalence between different
morsifications/real forms is decided by `decideME`-type certificates — produce Lean-verified instances (new files in
`FPSTData/`: explicit mutation sequences checked by `decide`, NO answers via invariants: rank, Coxeter polynomial,
det of E(t) once FPA lands, cokernel of B); (3) numerically test Casals' invariant det E(t) along random graded
mutation walks (as a check of FPA's statement, not a proof); (4) write `docs/formalization-survey/fpst/DECIDABILITY-NOTE.md`:
what is unconditional (FPST Thm 4.4 + Casals Main Theorem give computable NO-certificates on malleable irreducible
divide quivers via the Alexander polynomial; YES is r.e.), what follows from the FPST Main Conjecture (decidability of
mutation equivalence restricted to morsification quivers, contrasted with Tang's undecidability), and which
statements we proved in Lean for concrete families (e.g. ADE). No conditional statements in Lean (hypothesis rule):
the conjecture-dependent parts stay in the note.

## BMR (dir `BMR`, docs `docs/formalization-survey/bmr/`)
Goal: Buan–Marsh–Reiten (*Cluster mutation via quiver representations*, Comment. Math. Helv. 83 (2008); find the exact
theorem number — download arXiv math/0412077) — every full subquiver of a mutation-acyclic quiver is
mutation-acyclic: `IsSkew B → MutationAcyclic B → ∀ I : Finset (Fin n), MutationAcyclic (B restricted to I)` (state the
restriction with `Matrix.submatrix` along an embedding `Fin m ↪ Fin n`). Phase 1 blueprint (combinatorial proof on top
of ST/, Wide/ (wide subcategories, Statement S), c-vectors; no cluster categories in the library), message coordinator,
Phase 2 formalize.

## POLY (dir `PolyArea`)
Goal: the polygon-area invariant (wiki INVARIANTS B4; source `docs/kernel-descent/FLAT-DECIDABILITY.md` and
`polygon_check.py`): exact statement from the source, invariance under mutation with kernel transport for every real
kernel vector, for rank-2 skew B; then the corollary (OBSTRUCTIONS "rank 2 and rank 4"): a rank-2 transport has at
most one expanding eigenvalue. First pin down the precise statement (realization b_ij = det(z_i,z_j), angular order,
how z transforms under mutation) in the journal.

## WEAK (dir `KDescWeak`)
Goal: `docs/kernel-descent/FLAT-DECIDABILITY.md` Thm 3 (corank-1 weak sources: B ~ B* decidable for every B*) and Thm 4
(any corank, universally nondecreasing targets), on top of `KDesc/` (`kdDecide_iff`, `strictSource_unique`). Computable
decision procedures + correctness theorems, as `KDesc` does for the strict case.

## NPH (dir `TangNP`)
Goal: Tang arXiv:2611.00158 §9 (paper in `docs/papers/tang-2611.00158v2/`): strong NP-hardness of bounded mutation
equivalence via X3C. Formalize the reduction (computable, polynomial size) and its correctness; state NP-hardness as a
polynomial-time many-one reduction from X3C (define X3C instances concretely) with explicit size bounds, reusing
`Tang/` (Theorem 1.1 formalization) where possible.

## FNP (dir `FNPair`)
Goal: the Fomin–Neville 4-vertex pair Q, Q′ (data: `out_e13_FN_certificate.txt`, writeup §3.3 example, Lean
`Examples.lean`?): (1) their unipotent companions are integrally congruent (explicit certificate, kernel-checked);
(2) Q is not mutation-acyclic, Q′ is; hence `¬ MutEquiv Q Q′`. Theorem: "integral congruence of unipotent companions
is not a complete mutation invariant". (2) needs a kernel-checkable NO proof for Q (via `perronNO`/selection
failure, a loop rule (Pair/Tri/Flip) soundness theorem, or a direct invariant) — find the shortest.

## BN72 (dir `SignCoherenceBN`)
Goal: (1) Burcroff–Neville Conj. 7.2 (paper `docs/papers/burcroff-neville-2605.12865/`) is false: formalize the
counterexample of `docs/wiki/SIGN-COHERENCE.md` row "eventual version" (principal framing + rows a, −a), building on
`SignCoherence/` (`esc_counterexample`); (2) for the 16-vertex ESC example, all C-matrix entries tend to infinity
(GN Remark 2.4(3)) — precise statement from `docs/sign-coherence/NOTE.md`.

## LOWB (dir `LowerBounds`)
Goal: descent lower bounds (RESULTS "Descent analysis", DESCENT "lower bounds"): (1) U_k needs ≥ k/2 + 1 moves under
ANY move rule (extend `LowerBound.lean`); (2) Kronecker: a rank-3 quiver needs ≈ M/2 single moves (exact statement
from the source); (3) kernel descent can need Θ(max entry) steps (5-vertex example in DESCENT.md). Define "move rule"
generally (any sequence of admissible moves).

## SPEC (dir `SpectralGap`)
Goal: RESULTS "Spectral" R15.2 (log₂ρ ≥ 1/(18n²) for a simple strictly dominant real root ρ > 1 of a monic integer
polynomial of degree n), R16 (sgn(u+v) = sgn(u^q+v^q) for odd q and the base-field sign test), and the bound
m ≤ 1 + 241n⌈log₂H⌉ (sources: prover logs/insights R15–R16; find them via grep).

## FIN (dir `FiniteFacts`)
Goal: wiki INVARIANTS C3–C6 and CONSTRUCTIONS [num] rows as theorems: Markov register (3 vertices; Φ injective up to
sign; words 31/32 act as free shears [[1,−2],[0,1]], [[1,0],[−2,1]], and the generated action is free — ping-pong,
see `Tang/PingPong.lean`), P₅ register Lorentzian form and the two restoring words generating F₂, five-coordinate
self-cancelling identities, no-zero-subset control vectors, four-coordinate weighted controller.

## BRAID (dir `BraidOrbit`) — only if CKW does not already deliver it
Goal: `docs/note-braid-orbit-acyclic.md` Theorem A and Corollary 1 with a combinatorial proof.

## SKEW (docs `docs/skew-symmetrizable/`, dir `Skew`)
Goal: Phase 1 = the audit of `docs/skew-symmetrizable/PLAN.md` §3.1 (classify every ingredient of the decider's
correctness chain G/S/N/L) + Lean design (generalize `Mat`-level statements to skew-symmetrizable pairs (B, D));
Phase 2 formalize.

## RESTO (dir `Restoring`)
Goal: `docs/wiki/RESTORING-GROUPS.md` structure theorems, starting with corank 2 ⇒ restoring group trivial or ℤ, and
rank 2 ⇒ free; precise definitions from the source notes in `docs/kernel-descent/`.

## Big literature items (blueprint agents first, docs `docs/formalization-survey/<id>/BLUEPRINT.md`)
FZFT (FZ II finite type + BGZ), COQ (FN/NT COQ theory), GAB (BGP/Gabriel/Kac), SC (DWZ/GHKK sign-coherence),
POS (Lee–Schiffler positivity), FST (mutation-finite classification), MCM (McMullen Lehmer bound).

## MIRA1 (dir `CollatzCycle`, docs `docs/formalization-survey/mira1/`) — user approved: own proof
Source (untrusted, read-only, outside the build): `/home/bepis/math/mira-cult-math/src/turing-machines/collatz/cycle16/`
(`collatz-cycle16.tm`: `1RP1LA_0LC0LC_0RD1LC_1RP1RE_1LB0RF_1LG1RF_0RI0LH_1RE1LH_0LA0LJ_1LK1LJ_0RN0RL_1RM1RL_0LA1RI_0RO1RN_0RZ1LB_0LC1RP`,
states A–P, halt Z; README/ATTRIBUTION: adapted from Charlie Reams). Goal: (1) transcribe the table (cite Mira-Cult/math
and Reams in docstrings), (2) OUR OWN Lean proof that from blank tape the machine halts iff a nontrivial positive Collatz
cycle exists (do not copy their Lean; their README/notes may be read for the idea), (3) compile it with the library's
per-program pipeline (`Exec/PerProgramC.lean` `std_halts_iff_mutEquivC'`, `StdMachines.lean`; pick the smallest variant
among C/S/SC/SC2/M) into an explicit quiver pair with `collatzCycle_iff_mutEquiv : (∃ nontrivial cycle) ↔ MutEquiv src tgt`
and exact size theorems; (4) wiki/COLLATZ note text for the coordinator.

## MIRA2 (dir `PAIndep`, docs `docs/formalization-survey/mira2/`) — user approved: their skeleton, our rewrite
Source: `/home/bepis/math/mira-cult-math/src/turing-machines/pa-independent-beepers/` (Stair26, Lean 4.33.1, no Mathlib,
~34.7k lines + `lean/` libs tmlib/pa-logic/l2-logic/buchholz ~25k). Follow their proof structure but write all code
ourselves in our toolchain (never copy). Goal: a computable family of quiver pairs (Q_n, Q′_n) (beep-to-halt wrapper
machines compiled by our pipeline), all mutation equivalent, such that the arithmetical sentence "∀n, Q_n ~ Q′_n" is
not provable in PA (and its negation neither, if applicable). Blueprint first: PA syntax/provability, Stair26's
independence, and the crux — a PA-provable equivalence between the arithmetized family statement and Stair26's beeping
sentence (arithmetization of our compiler's correctness inside PA, or a route that avoids it). Message coordinator
with the plan before Phase 2.
