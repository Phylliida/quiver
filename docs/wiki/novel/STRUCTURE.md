# Novel results: structure theorems, gadgets and obstructions (earlier project)

Sources: `writeup/acyclicity.tex` (status table), `lean/PROGRESS.md` (§§5–8, Combinatorial Theorem M, Former axioms),
`docs/audit-theorem-M.md`, `docs/moonshots/{audit,audit2,geo,mh}/`, `docs/RESULTS.md`, `docs/wiki/{INVARIANTS,
OBSTRUCTIONS,CONSTRUCTIONS,RESTORING-GROUPS}.md`, `docs/size-reduction/GADGET-MIN.md`. Tags as in
[README.md](README.md); Lean names checked to exist (2026-12-08), standard axioms only. Algorithms and their bounds are
on [DECIDABILITY.md](DECIDABILITY.md).

## Mutation-acyclic quivers and wild hereditary algebras

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Theorem M (monotonicity of the transjective component).** Q₀ connected wild acyclic, u = p/q the ratio of the two Perron functionals: if X ≇ Y in the transjective component and Hom(X, Y) ≠ 0 then u(X) > u(Y). Hence every chamber met by the Coxeter axis is a slice chamber | [new: likely] [Lean] (arrow form) + [paper] (Hom form, audited) | `tu_arrow` (`GenSection.lean`; u decreases along every arrow), `axis_chamber` (slice-chamber theorem); Hom form `acyclicity.tex` Thm M, audit `docs/audit-theorem-M.md` (no error, four minor gaps fixed) | web search (2026-12-08): known results are Hom-vanishing/sincerity for τ-shifts (Baer, Kerner, de la Peña) and slope monotonicity for weighted projective lines, not this statement |
| **Arrow inequality**: for a connected wild acyclic quiver with Perron vectors y^±, r = y⁻/y⁺ satisfies r_k < r_l < ρ² r_k along every arrow k → l (combinatorial proof of Theorem M's arrow form, by a circulation argument) | [new: likely] [Lean] | `arrow_ineq` (`ArrowIneq.lean`), corollary `ellP_yp_pos_comb` | `docs/combinatorial-M/PROOF.md` |
| **Theorem P (proper orders suffice).** The closure of every seed order (an order making C_tᵀU₀C_t unitriangular) is the totally proper cyclic ordering of Fomin–Neville; so Λ(B) ≠ ∅ for mutation-acyclic B, and one order per class of Λ(B) suffices | [new: likely] [Lean] | `thmP`, `lambda_nonempty`, `isTransport_of_inLambda` (`ProperOrders.lean`) | refines Neville, *Mutation-acyclic quivers are totally proper* (arXiv 2409.17832); Lean proof via Seven's chordless-cycle argument, not Neville's |
| **Selection theorem.** For B mutation equivalent to a connected wild acyclic quiver, exactly one class O⁺ of Λ(B) passes the λ₊ sign test; it is obtained from any class by the Perron rule (reverse the edges between vertices where one Perron vector has opposite signs), so it is computable in polynomial time; failures are NO certificates independent of Theorem M. Same for λ₋ | [new: likely] [Lean] | `select_pass'`, `select_unique'`, `select_exists'`, `perronNO'` (`Discharged.lean`, `SelectExists.lean`), `perron_rule` (`PerronFlip.lean`); λ₋ side `SelectMinus.lean` | audited (`moonshots/audit2`: CORRECT); no counterpart found |
| **Chain theorem.** The classes of Λ(B) at which some Coxeter power certifies form a chain O⁺ ⊕ cut(J), J an initial segment of (V_tr, r): at most n + 1 classes | [new: likely] [Lean] | `chain` (`ChainFull.lean`), via slope references `slopeRef_exists` | audited (`moonshots/audit2`, minor gaps); not used by the algorithm |
| **"One descent at any class suffices"**: every order of Λ(B) transports onto the root system like a seed order; at most n bad grid values per class (NO rule R2 without Theorem M) | [new: likely] [Lean] | `isTransport_of_inLambda`, `corR2`, `TF.theoremBp_reject` | audited (`moonshots/audit` (ii)–(iii)) |
| **Which Coxeter exponents certify** (Theorem W / `lem:gset`): Certify succeeds at m iff θρ^{2m} ∈ G(σ), computable from λ± alone | [new: likely] [Lean] | `gset` (`Gset.lean`) | audited (`moonshots/audit` (i)) |
| **τ-shift of seeds and Lemma D in sign form, without cluster categories**: each vector of the dual basis of the c-vectors is ≤ 0 or a projective class [P_i], proved from Speyer–Thomas by re-rooting at source rounds | [new proof] [Lean] | `tauShift` (`TauShift.lean`), `Comb/DualSign.lean`, `Comb/Reroot*.lean` | the statement follows from Fu–Keller + NZ (C = G^{−T}); our route is combinatorial (`docs/axiom-removal/BLUEPRINT.md`) |
| **Spectral gap, classification-free**: every wild Coxeter transformation has spectral radius ρ ≥ 1 + 1/231 (witness from the pattern lemma as a non-positivity certificate for tU + Uᵀ) | [new proof] [Lean] | `SpectralData.rho_ge_gap` (`WildGap.lean`) | weaker than the known bound ρ ≥ λ_Lehmer ≈ 1.17628 (McMullen, Publ. IHÉS 2002, which uses the classification of minimal hyperbolic diagrams); the proof without classification is ours |
| **Finite/affine structure, classification-free**: the c-vector Gram matrix is an admissible quasi-Cartan companion; it is PSD in finite/affine type, so every seed has \|b_ij\| ≤ 2; admissible companions are unique up to simultaneous sign changes without connectivity hypotheses (mod-2 coboundary) | [new proof] [Lean] | `cGram_admissible`, `abs_B_le_two`, `admissible_unique` (`UnitAdmissible.lean`, `UnitPSD.lean`, `UnitUnique.lean`) | admissible companions are Seven's; weights ≤ 2 in finite/affine type follow from FZ/FeST classifications; the classification-free route is ours |
| **Isotropic invariant**: "every nonzero isotropic vector has nonzero v-coordinate" survives every mutation away from v, and holds at some vertex of every finite/affine seed; blocking cycles carry isotropic vectors | [new: likely] [Lean] | `rad_mutateSeq` (`UnitRad.lean`), `ancestor_cycle` (`UnitBlockCycle.lean`), `pivot_aT`, `game2_noblock`, `isotropic_full_support`, `cvec_indep` | engine of the one-vertex extension algorithm; no counterpart found in a quick search |
| **Geodesic monotonicity toward acyclic quivers (partial results on Conjecture MH)**: (a) Lemma D1: for A acyclic and Z = μ_k A, every μ_j (j ≠ k) keeps max\|b\|, so Conjecture G holds at distance ≤ 2; (b) **Theorem K**: G (hence MH: an acyclic quiver is reachable without exceeding max\|b_ij\|) holds in every mutation class containing a key (Ervin, arXiv 2306.07502), every rank; (c) G holds at distance ≤ 3 | [new: likely] [paper] | `docs/moonshots/mh/REPORT.md` (D1, WF, Theorem K); audit of Theorem K/D1/WF in `docs/moonshots/geo/REPORT.md` §1 (CORRECT, four fixes); (c) `geo/REPORT.md` F1 (case split checked node by node on exact rank-4 balls; **not independently audited**) | MH and G are our conjectures; open in general |

## Complete invariants: Fomin–Neville's congruence problem

FN (*Cyclically ordered quivers*, arXiv 2406.03604, Problem `rem:conj-class-for-tp-determines-mut-class`) ask whether
the integral congruence class of the unipotent companion is a complete mutation invariant for totally proper COQs,
and (Example `eg:9-vertex-trees`) whether their 9-vertex tree collisions are separated by it. Found 2026-11-10/11
(`docs/journal.md` E13–E17; scripts `src/e13_congruence.gp`, `e16_opptype.py`, `e17_congr_general.gp`).

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Negative answer to FN's congruence problem**: FN's own 4-vertex collision pair Q₁, Q₂ (totally proper, not mutation-acyclic) has integrally congruent unipotent companions (certificate g with ≤ 440-digit entries, checked by `decide`), yet Q₁ ≁ Q₂ | [new: checked] [Lean] | `FNPair.congruence_not_complete` (`FNPair/Main.lean`), `FNPair.fn_congruent`, `fn_congruent_opp`, `fn_not_mutEquiv`, `fn_not_mutationAcyclic_1/2` (`FNPair/Big.lean`, formalized 2026-12-07; not listed in SURVEY-2026-12.md) | FN state it as an open problem (they only had GL(n,ℤ)-conjugacy of cosquares) |
| **Mutation-acyclic counterexamples too**: in the complete census of acyclic rank-4 quivers with weights ≤ 5 (8,345 reflection classes, 11,356 pairs with equal Alexander polynomial) exactly 96 pairs are integrally congruent: 85 of "opposite type" (Q ~ Q′^op, so U ≅ Uᵀ with Q ≁ Q^op: acyclic examples, which FN remark are unknown in rank 3) and **11 genuine** (different underlying graphs, hence not mutation equivalent by Caldero–Keller), e.g. (0,0,3,5,0,5) vs (0,0,3,5,1,3) | [new: likely] [num] | exact certificates re-verified in Python (`src/e16_opptype.py`); census `docs/journal.md` l. 566–586 | answers the problem negatively even on mutation-acyclic classes, where the braid orbit *is* complete (SURVEY, `CK.braidOrbit_iff_mutEquiv`) |
| **FN's 9-vertex tree collisions are separated by integral congruence**: all five cospectral pairs of 9-vertex trees have non-congruent unipotent companions (pairs A, C: the definite ternary lattices (ker B, χ) differ, elementary; pair B: a Hilbert-symbol obstruction at the primes over 2 and 7, so not even congruent over ℚ) | [new: likely] [num] | PARI/GP with `bnfcertify` (`src/e17_congr_general.gp`, `e17b_trees9.py`); `docs/journal.md` l. 536–560 | answers FN's question in Example `eg:9-vertex-trees` positively |

## Gadgets, invariants and obstructions (undecidability side)

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Minimum gadget size**: no active block with ≤ 3 vertices and even entries can shift a frozen–frozen entry G_fg, whatever the frozen data; Tang's 4-vertex gadget (word 1324, G_fg += 8) is therefore optimal | [new: likely] [Lean] | `no_small_gadget`, `min_gadget_size`, `tang_gadget` (`GadgetMin/Main.lean`); potentials in `GadgetMin/{Height,Markov,Acyclic}.lean`; Pfaffian invariant `Jinv_gmutate_left/right` (`GadgetMin/TwoIndex.lean`) | Tang uses a 4-vertex gadget without a minimality claim; `docs/size-reduction/GADGET-MIN.md` |
| **Reflection products mod 4** are ≡ I or ≡ Smat by parity of length (excludes the "−L" case in the self-cancelling stage 2; corrects a prover claim) | [new: likely] [Lean] | `neg_not_prod_refl` (`Tang/SC2Mod4.lean`) | internal lemma |
| **Lipschitz obstruction**: a fixed mutation word acts on frozen rows as a Lipschitz PL map; hence no fixed finite set of mutation words multiplies two unbounded registers under an affine encoding (frozen–frozen entries *can* multiply) | [new: likely] [Lean] | `frozenMap_lipschitzWith`, `frozenMap_smul`, `no_frozen_multiplication_finite`, `frozenMap_no_mul`, `frozenFrozen_mul` (`Inv/Lipschitz.lean`) | dated 2026-12-07 but not listed in SURVEY-2026-12.md; elementary, no literature counterpart searched beyond a quick check |

## First formalizations from the earlier project (as far as we know)
Speyer–Thomas Thm 1.4 (c-vectors of acyclic quivers) — `speyerThomas'` (`ST/Main.lean`); Ringel's spectral theorem
for Coxeter transformations (ρ > 1 simple, strictly dominant, positive eigenvectors; with A'Campo's bipartite case) —
`spectralData_nonempty` (`SpectralExists.lean`); Kac's sign theorem for real roots — `Kac.realRoot_sign` (`Kac.lean`);
Dyer's simple-system theorem for bases (case W′ = W) — `dyer_simple_system` (`Axioms/Dyer.lean`); "indefinite ⇒ wild"
(Kac trichotomy + Ringel/Howlett) by an elementary sweep — `isWild_of_not_psd`, `isWild_of_bil_neg`; Fomin–Neville
Thm 2.14 (wiggle equivalence) — `fn_wiggle` (`Wiggle.lean`); Seven's signed chordless-cycle count —
`cntA_chordless` (`SevenCycles.lean`); Igusa–Schiffler for c-vectors — `seedGram` (`SeedOrder.lean`); NZ
Gᵀ C = I at acyclic roots — `gmat_transpose_mul_cmat` (`GMat.lean`). None was searched individually beyond the
survey's checks (concurrent: Mizuno's scattering diagrams, AxiomMath/ClusterAlgebras).

## Not included (not verified)
Restoring-group structure theorems (kernel determination, CAT(0) cube complex, corank law F₂^t ⇒ corank ≥ 3t, rank
law, vertex law 5t, corank 2 trivial or ℤ, rank 2 free): all [paper] from the external prover, unaudited; the
example registers (P₅ with group F₂, 11-vertex F₂ × F₂, 23-vertex selector) are [num] only. Most of
`docs/wiki/OBSTRUCTIONS.md` §§1–4 (radical reflections need 4 vertices, locked pairs, encoding obstructions, size
barriers, selector theorems): [paper]. Polygon-area invariant: on SURVEY-2026-12.md.
