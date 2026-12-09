# Formalization-survey queue (coordinator-maintained)

Max 5 agents at once. IDs refer to `REPORT.md` sections. Status: queued / RUNNING (agent) / review / DONE (commit).
Lean dir = `lean/QuiverMutation/<Dir>/`; journal = `docs/formalization-survey/agents/<ID>.md`.

## Batch 1 (launched 2026-12-07)
| ID | item | Lean dir | status |
|---|---|---|---|
| QW | §1.1 invariants (rank, det, Smith form, congruence for MutEquiv), §1.2 parity graph mod 4, §1.3 GI subdivision half, §1.5 Lipschitz obstruction | `Inv` | DONE (Inv/: 4 files, ~1040 lines) |
| CKF | §2.2 + §1.4: Caldero–Keller for finite/affine (PSD) type; BGP tree orientations; Ã_n flip classes | `CKFin` | DONE (CKFin/: 2,546 lines; calderoKeller_psd, bgp, Ã classes, same_graph) |
| CKW | §3.1 Caldero–Keller wild case: blueprint (routes a/b), then formalize | `CKWild` | DONE (CKWild/: 1,257 lines; calderoKeller_wild, braidOrbit_theoremA_wild) |
| BBH | §2.1 Beineke–Brüstle–Hille rank-3 classification (Markov constant) | `BBH` | DONE (BBH/: 2,674 lines, 35 theorems; §4 + Thm 5.1 over ℝ -> BBH2) |
| LAU | §4 Laurent phenomenon (FZ 2002) for the concrete cluster algebra | `Laurent` | DONE (Laurent/: 1,858 lines; principal + coefficient-free) |

## Queued (rough priority order)
| ID | item | notes |
|---|---|---|
| FPA | FPST item 1 (user 2026-12-07): combinatorial proof + Lean of Casals' Euler-pairing invariance (coker E(t)), FPST rank invariants | DONE (FPST/: ~1,330 lines, 26 theorems; EULER-NOTE.md) |
| FPC | FPST items 2+3: divide→quiver code, deciders on morsification quivers, Lean instances, decidability note | DONE (FPSTData/: ~1,390 lines; fpst_main_simple = FPST conj for ADE; QH instances; 264-quiver catalogue; DATA.md, DECIDABILITY-NOTE.md) |
| BBH2 | BBH §4 (Lemma 4.1, Thm 4.2: real geometry of V(C)) + Thm 5.1 over ℝ (+ appendix HH if feasible) | DONE (BBH/ now 5,487 lines; 4 paper errata proved, see BBH-ERRATA.md; HH¹ identification not expressible in Mathlib) |
| LAU2 | FZ IV Prop 3.6 second half: F-polynomials F_{ℓ;t} ∈ ℤ[y] (define F-polynomials in ClusterAlg setting) | DONE (FPoly/GVec, 787 lines: F ∈ ℤ[y], Prop 5.1/5.2, separation formula, g-vectors at initial seed unconditional) |
| FPCONJ | prove the FPST Main Conjecture (both directions), so that mutation equivalence on morsification quivers is decidable (user rule: no conjecture-relative results; item 2 = prove it) | PARTIAL (FPSTConj/: ~3.6k lines, 29 theorems: divide quivers as Lean objects, Lemmas A/D/E, fence moves, liss_qequiv ∀a,b; wiring (b|a) on paper; FPST Rem 12.3 erratum) |
| QP | DONE (QP/: 11,810 lines, 64 theorems: DWZ I Props 2.4–4.10, Thm 4.6 splitting with uniqueness, Thms 5.2, 5.7, graded/AO 6.6, Casals link) — quivers with potential (DWZ): pre-mutation, reduction/splitting (graded: AO Thm 6.6), so Casals' QP-mutation ⇒ `IsGradedMutL` (EULER-NOTE Lemma 2.3) is in Lean; also prerequisite for SC (DWZ route) | blueprint first; large |
| FPA2 | Casals uniqueness: Thm 4.1, Lemma 4.7(ii), Cor 4.3 (canonical potential/grading for plabic fences) | folded into FPCONJ part 3 |
| QP3 | DWZ I Prop 4.5 (Jacobian algebra unchanged by trivial summand) and any remaining DWZ I statements | small; separate (SC route B does not need it) |
| BMR | §3.2 full subquivers of mutation-acyclic quivers are mutation-acyclic | DONE (BMR/: ~640 lines, buanMarshReiten = BMR Cor 5.3) |
| CKA | assemble unconditional `calderoKeller : ∀ n, CalderoKeller n` (wild: `CKWild.calderoKeller_wild`; PSD: CKF; disconnected via components); then unconditional `cor_class`, canonical companions L3, GI theorem §3.4 (MutEquiv version of `Inv.reflEquiv_quiverOfGraph_iff`), BRAID remainder (Theorem A for finite/affine and disconnected Q, Cor 1 of the braid note); dedupe `inLambda_refl_of_upper` | DONE (CK/: 2,039 lines; calderoKeller ∀ n, cor_class', GI lower bound, canonical companions, braid orbit complete invariant) |
| GIUP | GI upper bound (PAPER-DRAFT): algorithmic slope-reference construction with cost bound, component matching, poly-time reduction to a weighted-digraph isomorphism oracle in the library's cost model (`E2E/`, `DecideCost.lean`), correctness + cost | DONE (GIUp/: 2,248 lines; mutEquiv_reduces_to_iso, cost (n+s+3)^274, ≤ n³ oracle calls) |
| GIUP2 | complete "≡ GI": weighted-digraph iso ≤ GI (gadget) and GI ≤ GI(min degree ≥ 3) as costed poly-time reductions; lower bound GI → mutation equivalence costed; end-to-end equivalence theorem; n² oracle calls if possible | DONE (GIUp/ +1,584 lines; meq_polyEquiv_GI: both directions, costed, ≤ n² GI calls) |
| COQ3 | DONE except Ex 10.5–10.7 (COQ3/: Thm 2.16, Thm 19.8, E_k^(1,1) total properness k=6,7,8 by kernel certificates (Ell/: 288 generated files, 18 MB, ~10 CPU-h to build), Ex 9.5/9.6, cosquares 10.1–10.3, Ex 10.6 mod-3) — rest of FN/Neville: Thm 2.16 (LP construction), Thm 19.8 (n = 3), E_k^(1,1) total properness in Prop 16.12 (kernel certificates over mutation classes), Ex 9.5/9.6 lattices, Ex 10.5–10.7, cosquares of Ex 10.1–10.3; Prop 16.10 in general needs triangulated surfaces (item SURF) | RUNNING (a2b52ace35e5377c6; does COQFIX first) |
| BN72b | ESC 16-vertex walk: every mutation green, C-entries nonzero from t = 23, min|C_ij| → ∞ (numerics to t = 200 show exp(c t²) growth); needs a closed form of the C-matrix product; also the C4 'principal framing + a, −a' variant of BN Conj 7.2 (framed monotonicity [paper]) | queued |
| COQ4 | FN Ex 10.5 (Δ of the six 6-vertex trees + count), Ex 10.6 (Δ equality, d₇ congruence, sole example n ≤ 8), Ex 10.7 (47/37/5 counts, d₈, GL-conjugacy) — needs a leaf-recursion lemma and verified tree enumeration; (Derksen–Owen §2.3 → §1.3 fixed by coordinator) | queued |
| BUILDSPLIT | move COQ3/Ell (10 CPU-h) into an opt-in lean_lib so the default build stays fast | DONE by coordinator (user OK 2026-12-08): `lean/QuiverMutationHeavy/` (Ell/ + Elliptic + CheckAxioms), non-default `lean_lib QuiverMutationHeavy`; build with `lake build QuiverMutationHeavy` |
| SURF | quivers from triangulated surfaces (Fomin–Shapiro–Thurston): flips = mutations, tagged arcs; prerequisite for FN Prop 16.10 and FST mutation-finite classification | RUNNING (a476950a273758c0d, blueprint first) |
| COQFIX | fix FN theorem numbers in COQ/ names+docstrings (§8, §14, §19 off by one; table in agents/COQ2.md), keep old names as deprecated aliases; also COQ.md/PLAN.md | DONE (by COQ3, step 0) |
| SC3 | cone lemma for skew-symmetrizable B (would give a direct proof of the key step of GHKK Thm 1.24 in general; possibly a short note) + FZ IV Conj 5.5 (unique maximal monomial of each F-polynomial, coefficient 1) for skew B0; skew-symmetrizable sign-coherence (with SKEW) | queued |
| SMALL1 | batch: KACU (Kac universe), QP3 (DWZ I Prop 4.5), BN72 (Burcroff–Neville Conj 7.2 counterexample + ESC C-entries → ∞), LOWB (descent lower bounds) | RUNNING |
| KACU | generalize `kac_theorem` from `K : Type` to `K : Type u` (universe-polymorphic transfer) | small cleanup |
| DEDUP | merge duplicate lemmas CKFin/CKWild/upstream (list in agents/CKA.md) | low priority |
| POLY | §2.3 polygon-area invariant (rank 2) | DONE (PolyArea/: 2,445 lines; invariance, signature, ≤1 expanding eigenvalue) |
| WEAK | §2.4 corank-1 weak sources decidable (FLAT-DECIDABILITY Thm 3, Thm 4) | DONE (KDescWeak/: 1,464 lines; Thms 2–4 as deciders) |
| NPH | §2.5 Tang §9 strong NP-hardness (X3C) | DONE (TangNP/: 4,284 lines; tang_strong_np: X3C reduction, correctness, sizes, cost) |
| FNP | §2.6 FN pair: congruent companions, not mutation equivalent | DONE (FNPair/: ~1,225 lines; congruence_not_complete, Warkentin fork lemma, forkless closure) |
| CONGMA | research: on mutation-acyclic quivers, is integral congruence of Λ-companions strictly coarser than the braid orbit (= mutation class by `CK.braidOrbit_iff_mutEquiv`)? Is FN's big pair in one signed braid orbit? | open questions, low priority |
| BN72 | §2.7 Burcroff–Neville Conj 7.2 counterexample; ESC C-entries → ∞ | infra SignCoherence/ |
| LOWB | §2.8 descent lower bounds (any move rule, Kronecker M/2, kernel descent Θ(max)) | |
| SPEC | §2.9 R15.2 Perron gap, R16, m-bound | |
| FIN | §1.6 finite-check facts (Markov register, P₅ form, self-cancel identities, free-shear actions) | |
| BRAID | §3.3 braid-orbit Theorem A + Cor 1 (combinatorial proof needed) | DONE (CKW + CKA: braidOrbit_theoremA, cor1, braidOrbit_iff_mutEquiv) |
| SKEW | §3.5 skew-symmetrizable port of the decider | blueprint first |
| RESTO | §3.6 restoring-group structure theorems (corank 2, rank 2 first) | |
| V35 | §3.7 35-vertex undecidable quiver | blocked on CEP-free + selector audit |
| MISC | §3.8 C-matrix dichotomy, cone theorem (t=1), CEP-free (r+3)-norm | |
| FZFT | §4 FZ finite-type classification (2-finite ⇔ ADE first) + BGZ criterion | DONE except counts (FiniteType/: Thm 1, 2a, 2b via covering argument, BGZ, finiteType_classification) |
| FZCOUNT | RUNNING (aa01514fdc3eece6c) — FZ finite type Thm 4: #cluster variables = |Φ⁺|+n (needs g-vectors determine cluster variables in finite type), #clusters = generalized Catalan (A_n, D_n general n via triangulations/tagged arcs or Weyl-group Catalan combinatorics; E6–E8 verified kernel enumeration); FZFT BLUEPRINT §5; also the deferred LeafD omega speed-up | queued, 5–10k |
| COQ | §4 FN/NT COQ theory: proper mutation = braid move in general, [FN Thm 2.16] | DONE (COQ/: 4,548 lines, 34 theorems incl. FN Thms 2.14, 7.1, 14.3, 19.1, Neville Thm 1.1; FN Prop 5.6 erratum) |
| COQ2 | remaining FN/Neville: FN Thm 2.16, Prop 3.1, Thm 11.17 (sub-COQ form), Props 13.2/13.5/13.11, Thm 15.3 (uses FiniteType), Thm 15.7, Cor 15.12, Props 16.10/16.13, Cor 19.3, Prop 19.5, Thm 19.8, §9–10 example formulas (A_n polynomial etc.); Neville Prop 3.21, Cors 7.2/7.6–7.8; corrected Prop 5.6 | DONE (COQ2/: 5,085 lines, 58 results; FN Prop 5.6 corrected + printed version refuted) |
| GAB | §4 BGP reflection functors, Gabriel's theorem; Kac's theorem | DONE stage 1 (Gabriel/: 5,377 lines, 36 theorems: BGP + adjunction, Gabriel's theorem any quiver/field, Kac K1, K0, reflection bijection, Krull–Schmidt) |
| KAC | DONE (Kac/: 5,933 lines; kac_theorem over every algebraically closed field (K : Type); elementary fundamental-set step) — Kac's theorem (a)+(b) over algebraically closed fields: S2–S6 of `gab/KAC-BLUEPRINT.md` §5 (orientation-independence of I_α(q), absolutely indecomposables + Galois descent, Lefschetz transfer, indecomposable ⇒ root, root ⇒ indecomposable + real-root uniqueness, counting substitute for K6) | queued (fresh agent from agents/GAB.md HANDOFF) |
| KACPAR | Kac's theorem part (c): an imaginary root α has a (1 − q(α))-parameter family (needs Lang–Weil / dimension theory of varieties, not in Mathlib) | huge; after GAB's (a)+(b) |
| SC | §4 sign-coherence for all skew-symmetric B (DWZ or GHKK); then g-vectors w.r.t. non-initial seeds (LAU2 gap) and FK unconditional | DONE (SignCoh/: ~7.3k lines; rootSC_of_isSkew, scBoth_of_isSkew, unconditional Fu–Keller, g-vectors at all seeds, NZ dualities, F constant term 1) |
| POS | §4 positivity of cluster variables (Lee–Schiffler / GHKK theta functions) for skew-symmetric B0, + FZ IV Conj 5.5 if it comes along | RUNNING (blueprint first) |
| FST | §4 mutation-finite classification (FST) | huge |
| MCM | §4 McMullen Lehmer bound | large |
| MIRA1 | Collatz-cycle quiver: compile Mira-Cult `turing-machines/collatz/cycle16` (16 states, blank-tape halts iff a nontrivial Collatz cycle exists) with our per-program pipeline (`Exec/PerProgramS.lean`) → explicit quiver pair, MutEquiv ⇔ nontrivial cycle; own Lean proof of the machine's behaviour (or adapted with permission) | DONE (CollatzCycle/: 1,083 lines; collatzCycle_iff_mutEquiv, 9868 vertices) |
| MIRA2 | PA-independent family: Stair26 (+ beep-to-halt wrapper) → computable quiver-pair family, all equivalent, PA cannot prove it; needs tmlib/pa-logic (Lean 4.33.1, no Mathlib, ~60k lines) | DONE (PAIndep/: 4,266 lines; hardy_independence) |
| MIRA2-S | Stair26 as growth source for MIRA2's generic PA-independence theorem (rewrite Mira-Cult's Stair26 dynamics + worm engine + Kapila Hardy bound in our own code, +12–19k lines) | PARTIAL (ordinal half done, PAIndepStair/ 3.2k lines; machine half + assembly → MIRA2S2, next free slot) |
| FPCONJ2 | Lean for the rest of FPCONJ's (⇒) work: braid-move lemma, K(b) identity, wiring divides (wiring(a,b;c) ~ Lissajous(a,b;c+1) when b|a), Markov move, Lemma M; formalize FPST Cor 13.12 itself | DONE (FPSTConj2/: ~1.3k lines; braid move, FPST Cor 13.12, K(b), wiring_qequiv, qh_qequiv, qh_seven) |
| FPTOP | research: FPST Conj 14.10 (every algebraic divide is malleable) and Conj 13.2 (positive isotopy of braids) — the topology inputs of general (⇒); and (⇐) beyond Casals (ungraded certificate, e.g. E(−1) as Seven companion beyond mutation-acyclic) | open research |
| LITSC | literature/novelty check of SC's sign-coherence proof (mutation-invariance argument vs GHKK Thm 1.24, Nakanishi III, wall-crossing literature) + existing formalizations of sign-coherence; read-only | DONE (litsc/REPORT.md: route = GHKK/Nakanishi; apparently new = direct cone lemma ⇒ Nakanishi III Cor 6.21 (skew-symm.), ~60–70%; first formalization ~85%; concurrent: Mizuno's Mei/TauCeti) |
| NOVEL | wiki `docs/wiki/novel/`: sweep the ENTIRE repo (user 2026-12-08) for novel results, coverage checklist novel/COVERAGE.md (proved only), with novelty tags + quick literature checks (user request 2026-12-08) | DONE (novel/: INDEX-EARLIER, DECIDABILITY, STRUCTURE, UNDECIDABILITY, SIGN-COHERENCE, COVERAGE; 3 checked, ~50 likely, 6 new proof, ~12 first formalizations) |
| WATCH | Alpöge et al. statements (2026-12-07, `~/math/alpoge-statements/`, statements only, all `sorry`): if proofs are released and check, Skolem/positivity decidability could decide periodic-mutation-word questions in sign-stable (linear) regimes, e.g. eventual sign coherence along a loop. NOT usable before (rule 4) | not actionable |
| WIKI | wiki/PROGRESS corrections (§0); at the end add survey modules to root `lean/QuiverMutation.lean` imports | coordinator |
