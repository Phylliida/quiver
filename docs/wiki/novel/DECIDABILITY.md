# Novel results: deciding mutation-acyclicity (earlier project, 2026-11-10 … 12-02)

Sources: `docs/RESULTS.md`, `lean/PROGRESS.md`, `writeup/acyclicity.tex` (status table §1),
`writeup/{simple,readable,frames}-decidability.tex`, `docs/OVERNIGHT-2026-11-12.md`, `docs/moonshots/audit*/AUDIT.md`,
`docs/related-work/tang-2611.00163.md`. Tags as in [README.md](README.md). Every Lean name below was checked to exist
(`command grep -rn "theorem NAME" lean/QuiverMutation`, 2026-12-08); all use only the standard axioms
(`lean/scripts/check_axioms.sh`). Structural theorems used by the algorithms (Theorems M, P, selection, chain,
spectral gap) are on [STRUCTURE.md](STRUCTURE.md).

**Priority.** Q. Tang, *Decidability of mutation-acyclicity*, hexagon:2611.00163 (7 Nov 2026; our project started
10 Nov) proves that mutation-acyclicity is decidable for all skew-symmetrizable matrices, and that mutation
equivalence is decidable when one side is mutation-acyclic, by two unbounded searches (tilted algebras, quantifier
elimination over Q̄), **with no runtime bound**. Everything we have on decidability *as such* is therefore a
**[new proof]** (skew-symmetric only). What is new beyond Tang: polynomial time, explicit bounds, certificates, and
the Lean proofs. Also earlier: rank 4 is decidable with a pseudo-polynomial search (Armstrong-Williams–Hirst–Jackson–Lee,
arXiv 2610.36179); rank 3 is BBH.

## New mathematics

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Mutation-acyclicity is in P.** For skew B with n vertices and entries of bit size s, a computable decider answers correctly with cost ≤ (n+s+3)^65, and ≤ 1.89·10²⁸·(n+s+3)^28 (earlier versions: exponents 272 → 118 → 83 → 81 → 75 → 74 → 68 → 67) | [new: checked] [Lean] | `mutationAcyclic_in_P_N6X`, `mutationAcyclic_in_P_N6X_sharp` (`E2E/A_XN6.lean`); first version `mutationAcyclic_in_P` (`DecideFinal.lean`, exponent 272) | Tang gives no bound; AHJL (2610.36179) is pseudo-polynomial in rank 4 only and proves no fixed semialgebraic test exists for n ≥ 4; FIL (*Universal quivers*), Neville's thesis and FN state no algorithm is known. Web search 2026-12-08: no polynomial-time result |
| **Theorem X′** (height range at a δ-good balanced-grid point): ≤ 16n(n+1)(size β + size n + 2) = O(n²(s + log n)), replacing 103(n+1)⁵(s+1); this is what brings the exponent to 65/28 | [new: likely] [Lean] | `wild_frame_X`, `caps_X` (`E2E/A_XFrame.lean`) | internal to our algorithm; found by the prover, checked and formalized here |
| **Explicit runtime bound for decidability** (Theorem D): a bounded axis walk decides in (n(1+β))^{8n⁵} operations, (n(1+β))^{6n⁴} with the depth potential. In Lean, the exponential search `decideMA'` checks at most (n+β+2)^{12(n+3)⁶} (quiver, certificate) pairs | [new: likely] [paper] (audited) + [Lean] (search size) | `writeup/acyclicity.tex` Thm D, Cor `cor:6n4` (audit `docs/moonshots/audit/AUDIT.md` (iv): CORRECT); `decideMA'_iff`, `decideMA'_search_le` (`DecideExp.lean`) | first explicit bound in all ranks (Tang has none); superseded by the polynomial bound |
| **Integer certificates for YES answers** (Theorem A): an order σ, a basis Γ, an exponent m and an integer matrix C, checkable in exact arithmetic; validity rests only on Speyer–Thomas and B^t = C_tᵀB⁰C_t | [new: likely] [Lean] | `theoremA` (`TheoremA.lean`); two-test variant `two_test_sound` (`Frames/TwoTest.lean`) | Tang's YES witness is a mutation sequence; no certificate of this kind found |
| **Small acyclic seeds**: a mutation-acyclic B has an acyclic quiver in its class with entries ≤ n + n(1+β)ⁿ | [new: likely] [Lean] | `smallSeed` (`SmallSeed.lean`) | AHJL bound the height in rank 4 only (max{ht Q, m(Q)}); our Conjecture MH (no height increase needed) is open |
| **Polynomial real-root test** for symmetric GCMs: decides whether v is a real root at cost ≤ (n+2)^57(n+s+2)^3, classification-free (gap ε < 1/231 from the pattern lemma) | [new: likely] [Lean] | `rootTestC_iff`, `cost_rootTestC_le` (`RootTest.lean`) | the classical test (reflect down to a simple root, Kac) is exponential in bit size; no polynomial test found in a quick search |
| **Polynomial certificate exponent**: the least Coxeter power m with sign coherence is ≤ 820(n+1)³(size β + 1) (was exponential) | [new: likely] [Lean] | `least_thr_le_mGap` (`WildGapCert.lean`) | internal to our algorithm |
| **Accelerated root descent in 3·10⁷·n⁵·(X+1) macro-steps** (X = log₂(H₀/h_min)), any symmetric GCM setting; earlier R28 bound 10¹³n¹⁷(X+1); ACCEL-R count nX + (nX+1)Σ U_r(X) | [new: likely] [Lean] | `linN_main` (`LinN/FinalN.lean`), `lin28_main` (`Lin28/Final.lean`), `accelr` (`AccelConcrete.lean`) | numbers-game acceleration with closed-form affine jumps; no analogue found |
| **Uniform growth (Conjecture UG) in the height-bounded numbers game**, proved classification-free; via the **pattern lemma**: every non-PSD principal subset of a symmetric GCM contains a non-PSD witness with ≤ 10 nodes and weights ≤ 231 | [new: likely] [Lean] | `ug_strategy`, `ug_strategy_uncond`, `pattern_lemma` (`UGStrategy.lean`, `UGPattern.lean`) | UG was our conjecture (`acyclicity.tex` `conj:UG`). "Minimal non-finite non-affine diagrams have rank ≤ 10" is classical (hyperbolic Coxeter diagrams, Kac ch. 4); the classification-free proof with explicit weights is ours |
| **Depth bound for the greedy descent** (Theorem H′): steps ≤ total Brink–Howlett depth of the transported basis minus n | [new: likely] [Lean] | `Depth.depth_bound` (`DepthDescent.lean`), order form `TF.depth_order` | audited (`moonshots/audit` (iv)) |
| **Lower bound**: on the triangle (k+2, 2, k) every run of the descent that stops after t steps has k ≤ 2t+1; so move-by-move descent is not polynomial in log β | [new: likely] [Lean] | `lowerbound`, `lowerbound_solver` (`LowerBound.lean`) | audited (Theorem L, `moonshots/audit` (vi)) |
| **Termination in the Lorentzian case**: the practical descent halts whenever U + Uᵀ has signature (n−1, 1) | [new: likely] [Lean] | `lorentz` (`Lorentz.lean`) | — |
| **Finite/affine branch in 64(n+2)⁹(s+1) steps**, classification-free (one-vertex extension; soundness by a final acyclicity check) | [new proof] [Lean] | `decideUnitC_sound`, `decideUnitC_complete`, `cost_decideUnitC_le` (`UnitAlgo*.lean`) | finite type is classically decidable (FZ; BGZ criterion) and affine classes are known (FeST); the classification-free polynomial procedure is ours. Ingredients on [STRUCTURE.md](STRUCTURE.md) |
| **Mutation equivalence when one side is mutation-acyclic**, by relative certificates: a small certificate of B₁, a box search from B₂, and an acyclic quiver ≤ n² reflections away (slope references) | [new proof] [Lean] | `decideME_iff` (`RelCert.lean`) | Tang Thm 1.2 has priority; no Caldero–Keller used. (Polynomial reduction to GI: see SURVEY, `GIUp.meq_polyEquiv_GI`) |
| **Three further decidability proofs** of mutation-acyclicity: (1) box search |b_ij| ≤ max(β,2) + certificate with entries ≤ XN(n,β); (2) finitely many "acyclic models" tested at the first coherent Coxeter time; (3) root frames modulo the Coxeter shift, completeness trivial (seed frame at shift 0) | [new proof] [Lean] | (1) `decideSimpleC_iff` (`SimpleComputable.lean`), `decideMA_iff`; (2) `readableYesAll_iff` (`Readable/Decide.lean`); (3) `framesYesAll_iff` (`Frames/DecideAll.lean`), bounds `thm_finite`, `prop_window` (`Frames/Effective.lean`) | Tang Thm 1.1 has priority; writeups `simple-`, `readable-`, `frames-decidability.tex` |
| **Corank-1 strict sources**: the strict source of a class is unique, heights along the transported kernel vector are well defined (descent theorem), and greedy kernel descent decides mutation equivalence (also with frozen rows) | [new: likely] [Lean] | `KDesc.descent_theorem`, `strictSource_unique`, `kdDecide_iff`, `kdSource_unique`, `kdMemFr_iff` (`KDesc/`) | builds on Tang's normalization lemma (Lemma 4.1); no decidability result for this class found. Weak sources and flat orbits: SURVEY (`KDescWeak/`) |

## The adjacent-descent program (the user's own algorithm)

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **The uncapped program with all stopping rules halts on every input**, for every s > 0 and any eigen-data Sage can return (no genericity of the beacon) | [new: likely] [Lean] | `adjFull_halts` (`UserImpl/TermFinal.lean`) | our algorithm; proof uses wide subcategories (`Wide/`, Theorem W, `visited_lift`) |
| **Correctness**: every YES is correct; NO on every mutation-cyclic input; at the best order class (Sage's s) YES and never NO; answers agree with the original program | [new: likely] [Lean] | `adjFull_correct`, `adjFull_false_of_cyclic`, `adjFull_correct_best`, `adjFullRunsWith_sage_iff_adj` (`UserImpl/TermCorrect.lean`) | — |
| **Capped program**: always halts, YES sound, unconditional entry bound capE n β = (n(1+β))^⌈c(n)⌉ | [new: likely] [Lean] | `adj_capped_halts`, `adj_yes_capped`, `entryBoundOK_capE`, `adjRunsWithRules_sage_capE_true` (`UserImpl/`) | — |
| **Simple-basis search rule**: a constant-free stopping rule (surviving candidates (N, S)) that alone makes the program halt correctly | [new: likely] [Lean] | `adjS_correct`, `adjS_false_of_cyclic`, `adjS_correct_best`, `sRunsTo_halts`, `cand0_finite`, `cand_dies` (`UserImpl/Search*.lean`) | — |
| **Loop rules R1 (isotropic pair) and Tri (rank-one triple) are sound**; an obtuse end makes ψ generic with finitely many real roots of bounded height | [new: likely] [Lean] | `psiFinite_of_obtuse` (`UserImpl/RulesRoots.lean`) | — |

## Not included (not verified)
Prover-round claims that stay out: linear-in-X descent on four classes (R17–R20, [paper]); O(n⁶X) without assembly;
the Õ(n⁸L²) practical target; Conjecture MH (open; partial results on [STRUCTURE.md](STRUCTURE.md)); McMullen-based
ρ ≥ 1.1406 ("one step still to be verified"); the U_k any-move-rule lower bound ([paper], unaudited);
skew-symmetrizable extension and the canonical-companion theorem (`docs/skew-symmetrizable/PLAN.md`: plan only).
