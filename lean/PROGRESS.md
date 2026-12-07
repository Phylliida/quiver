# Progress: every result of the writeup

Status: **P** proved (from the axioms listed), **A** axiom (literature), **C** axiom (our claim, to be
removed), **S** stated only, **—** not started. Labels are the LaTeX labels of
`../writeup/acyclicity.tex`.

**Summary (2026-11-20, zero axioms).** The library uses no axioms beyond Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`): `speyerThomas` is a theorem (`ST/`), and axiom-removal route U0 (sections M-A1–M-A8 at the end of this file) reproved Theorem B, Lemma `tau-shift`, the selection theorems and Theorem `chain` at the level of classes, after which `fuKeller_gvec_mutation` and `clusterModel_exists` had no user and were taken out of the library. Their files and the cluster-category layer are archived, not built, in `lean/old/`. Every **P** below is now relative to no axiom; the older summaries are kept as history.

**Summary (2026-11-14, three axioms).** `calderoKeller` is removed (Corollary `class` is the Caldero–Keller theorem itself: cited, not formalized), and `hom_path` left the cluster axiom (Theorem M is formalized in its axiom-free arrow version `tu_arrow`; the Hom version is no longer a reported result). **Axioms: `speyerThomas`, `fuKeller_gvec_mutation`, `clusterModel_exists`.** Research note: removing the last two needs either a combinatorial re-rooting/d-vector sign theory (the Φ-shift route via Speyer–Thomas fails, see journal) or another published sign-coherence statement (Nakanishi–Zelevinsky's duality needs sign-coherence at all roots, e.g. Derksen–Weyman–Zelevinsky).

**Summary (2026-11-14, audit of `clusterModel_exists`).** The axiom now asserts much less. Theorem B is proved without a derived model (`TF.theoremB`; the cluster category enters only through Proposition `signstable`), Theorem M (Hom version) uses only `hom_path`, and selection/chain no longer use Kac or de la Peña–Takane: they use proved facts (`AxisFacts`) and `perron_regular_ct`, from the new theorem `dvec_isRealRoot` (the dual basis of the `c`-vectors consists of real roots, `DualRoots.lean`). Twelve derived-category fields moved to `DerivedModel.Extra` (not asserted by any axiom), `hom_self` and `tauC_surj` were deleted, `cls_inj` is a theorem from the new verbatim field `mod_rigid_inj` [Crawley-Boevey, Lectures §3 (3)], and `T_cls_inj`, `T_ne_sh` are proved redundant (`FieldRedundancy.lean`). `AXIOMS.md` has a per-field audit table (source, on hand or not, verbatim/redundant/standard).

**Summary (2026-11-14, Lemma D).** **Lemma D is a theorem.** The field `ClusterModel.lemmaD` (our own composite of Fu–Keller with a duality and numerically checked conventions) is replaced by index data `idx` whose fields are statements of Palu (Lemma 2.1(3)), Dehy–Keller (Thm 3.1, the index under mutation), BIRS (quiver mutation) and two consequences of definitions (`B(kQ) = -B⁰`, `ind_{kQ} = U₀ᵀ[-]`), and by the new literature axiom `fuKeller_gvec_mutation` = **Fu–Keller Thm 6.3(e)** stated about the concrete cluster algebra with principal coefficients (`ClusterAlg.lean`; `g`-vectors as in FZ IV Def 7.10). Proved: uniqueness of `g`-vectors at the initial seed (FZ IV Prop 7.8), the degree computation (`hasGVecAt_init_gmat`), the `-B⁰` pattern after the source round (`NegPattern.lean`), the backward chain (`backFrom_neg_round`), the round `kQ ↦ kQ[1]` and `lemmaD_of_index` (`ClusterIndex.lean`). Papers on hand in `docs/papers/`. **Literature axioms (4): `speyerThomas`, `fuKeller_gvec_mutation`, `clusterModel_exists`, `calderoKeller` (only Corollary `class`).** Still to audit line by line: the remaining `ClusterModel` and `DerivedModel` fields.

**Summary (2026-11-14, latest).** `calderoKeller` is no longer used by Theorem D. Theorem D's equivalence claim `decideME_iff` is proved from `speyerThomas` alone (`RelCert.lean`): `decideME` looks for a small certificate of `B₁`, a quiver `M` reachable from `B₂` inside the box, and a small certificate of `M` whose acyclic quiver is at most `n²` reflections from that of `B₁` (`relSeed`; wild components: a slope reference is reached in at most `m(m+1)` source steps, since consecutive values of `r = y⁻/y⁺` differ by less than `ρ²` (`ratY_gap`, `pot_lt`, `slopeRef_within`), and `wild_small_at` gives the certificate there; finite/affine components: the class lies in the box of size 2; disconnected: split). Corollary `class` is the Caldero–Keller statement itself: `cor_class'` uses the explicit axiom `calderoKeller` (no reported theorem takes an unproven hypothesis; see `Discharged.lean`). **Literature axioms left (3): `speyerThomas`, `clusterModel_exists`, `calderoKeller` (the last only for Corollary `class`).**

**Summary (2026-11-14, later).** The axiom `derivedModel_nonempty` is **removed**. PROOF.md §3–4 is formalized for every section (`GenSection.lean`, `GenPSet.lean`: mesh identity, reachability of sections, frames `SecFrame` = Lemma 3.2(a)–(c), Theorem 2 `axis_chamber`, slice-chamber data, `slice_pset'`, Corollary 2.3, `perron_regular'`), and the walk, the descent and Theorem B′ are ported to it (`WalkT.lean`, `DescentT.lean`, `TheoremBpT.lean`). Now `TF.theoremBp`, `TF.theoremBp_reject`, `corR2`, `exists_normPair'`, `decideMA_iff`, `decideMA'_iff` rest on `speyerThomas` alone and `gstar` on no axiom. Remaining literature axioms (3): `speyerThomas`, `calderoKeller` (only `decideME_iff`, `cor_class`), `clusterModel_exists` (sign-test path: `tauShift`, Theorem B, selection, `chain`). Theorems M and B still take a derived model as a hypothesis.

**Summary (2026-11-13).** Theorem `chain` is now formalized (`chain`, see §8). The axiom `neville_fn` is now a theorem (`SevenCycles.lean`: Seven's chordless-cycle argument with signs, from `speyerThomas` and `igusaSchiffler`), so §7 rests on those two axioms only. The axiom `igusaSchiffler` is now a theorem for `c`-vectors (`seedGram`, `IgusaSchiffler.lean`), so seed orders, Theorem P and §7 rest on `speyerThomas` alone. The axioms `spectralData_nonempty` and `preinj_limit` are now removed: (H5) including strict dominance is a theorem without axioms (`SpectralExists.lean`: Perron–Frobenius, Ringel's grips and cone, A'Campo's bipartite case). Remaining literature axioms (4): `speyerThomas`, `calderoKeller`, `derivedModel_nonempty`, `clusterModel_exists`. **Update (2026-11-14):** Theorem D (`decideMA_iff`, `decideMA'_iff`) no longer uses `derivedModel_nonempty`: it rests on `speyerThomas` alone (and `decideME_iff` on `speyerThomas` + `calderoKeller`), by the combinatorial proof of `docs/combinatorial-M/PROOF.md` (see the section *Combinatorial Theorem M* below). `derivedModel_nonempty` is still used by Theorem B, Theorem M itself, selection and the chain theorem.

**Earlier summary (2026-11-12).** Every numbered result of the original writeup is formalized except the
operation counts (`alg:bounded`, `thm:explicit`, which need a cost model) and the stopping rule of the
axis walk (`alg:walk`; the walk itself and Theorem B′ are formalized). No claim of the writeup
remains an axiom (`tauShift` is a theorem since the cluster-category layer, `TauShift.lean`); Theorems B, B′, D (`decideMA_iff`) and M
use literature axioms only (`AXIOMS.md`). Of the results added later by other sessions, `gset`,
`swap`, `fold`, `rays`, `depth`, `reject`, Theorem P, `cor:Lambda` (1)–(2), `anyclass`, `cor:R2` and
`prop:lowerbound` (without the seed-order claim; no axioms) are formalized (§7: [FN, Thm 2.14] is proved, `Wiggle.lean`; `neville_fn` was an axiom until 2026-11-13); `cor:6n4` is an operation count (out of
scope).

## §2 Background
| Label | Statement | Lean | Status |
|---|---|---|---|
| `lem:coxeter` (a) | `c_U` preserves `χ_U` | `coxeter_preserves` | P |
| `lem:coxeter` (b) | `s_{w_1}⋯s_{w_n} = c_U` | `mul_reflProd_simple` (standard basis), `reflProd_gram` (general basis) | P |
| `thm:ST` | Speyer–Thomas Thm 1.4 | `speyerThomas` | A |
| `thm:STrep` (a) | noncrossing exceptional sequence of a seed | not needed: Proposition `seedorder` is proved from `speyerThomas` alone (Igusa–Schiffler for `c`-vectors is the theorem `seedGram`) | — (not needed) |
| `thm:STrep` (b) | `B^t = C_tᵀB⁰C_t` | `exchange_eq_cT_mul_mul_c` | P |
| (H1)–(H4) | derived category facts | `DerivedModel` fields; the axiom `derivedModel_nonempty` is removed (2026-11-14), a model only enters through `clusterModel_exists` | A (fields, as hypotheses) |
| (H5) | spectral facts | `spectralData_nonempty`, `spectral_dominant` (theorems, `SpectralExists.lean`, no axioms) | P |
| `lem:perron` (a)–(e) | Perron functionals | (a) `ellP_coxeter`, (b) `pF_projClass`, (c) `ellP_yp_pos`, (d) `perron_limit_plus/minus` (via `dominant_limit`), (e) `perron_regular` | P (uses dominance claim) |
| `lem:tits` | Tits cone lemma | `tits`, `finite_posSys_le`, `simple_system_unique` | P  |
| `thm:dyer` | Deodhar–Dyer | `dyer_simple_system` (P, for bases, via `dyer_simple_aux`); the rank-two case is no longer used | P |

## §3–4 Algorithm and soundness
| Label | Statement | Lean | Status |
|---|---|---|---|
| `alg:decide`, `alg:sub` | Decide, Spectral, StOk, SignPatterns, Descent, Certify | `DStep`/`normPos` (Descent), `StOk` (TheoremA); others — | partial |
| `thm:soundness` | Theorem A (direct form) | `Certificate.Valid.mutationAcyclic` | P |
| `thm:soundness` | Theorem A (algorithmic form) | `theoremA` | P (ST) |
| `cor:class` | uniqueness of the acyclic class | `cor_class'` (+ `MutEquiv`, `ReflEquiv`) | P (axiom `calderoKeller`) |

## §5 Completeness
| Label | Statement | Lean | Status |
|---|---|---|---|
| `prop:seedorder` | seed orders | `seedOrder`, `transport_coxeter`, `coxeter_conj_of_gram`; (c) via `cvec_generate`, `cvec_mutate_mem` | P (ST, Igusa–Schiffler) |
| `lem:axis` | the Coxeter axis | `ev_phiU_tobj`, `ev_phiU_regular`, `phiU_generic`, `posSys_phiU`, `invSet_phiU_finite`, `ev_phiU_shift` | P |
| `lem:transport` | transport of the axis | (a) `DerivedModel.transport`, (b) `transport_axis`, (c) `DerivedModel.exists_generic_s` (+ `rho_zpow_ne_rat`) | P |
| `lem:levels` | levels | `DerivedModel.levels` | P |
| `lem:homclosure` | Hom-closure | `DerivedModel.homclosure` | P |
| `lem:kronecker` | Kronecker lemma | `DerivedModel.kronecker_lemma` | P |
| `thm:M` | Theorem M | arrow version `tu_arrow` (no axioms); Hom version `theoremM'` (model of `clusterModel_exists`; `DerivedModel.theoremM` for any model) | P (model + dominance claim) |
| `lem:section` | successor-closed sets are `T_{≥Σ}` | `isSection_of_succClosed` | P |
| `prop:slice` | slice hearts | `DerivedModel.slice` (field) | A |
| `cor:slicechamber` | axis chambers are slice chambers | `DerivedModel.slicechamber` | P |
| `cor:intermediate` | chambers between coinciding walls | (a) `homAll_eqU`, `bil_cartan_eqU`, `reflMat_comm_eqU` (via `euler_T`); (b) `intermediate_section` (via `exists_section_of_tail`, `slice_pset`); (c) `intermediate_cross` (via `simple_of_flip`, `wPos_mul_simple`, `pset_flip`), `intermediate_ends` | P |
| `lem:nostuck` | no stuck pairs | `nostuck` (case `α = 2`: bounded heights; case `α ≥ 3`: `posSys_inv_finite`, `invW_finite`) | P (no axioms) |
| `prop:descent` | descent at a seed order | `DerivedModel.prop_descent` (+ `descent_terminates`, `terminal_obtuse`, `descent_terminal`, `dstep_transport`, `dstep_lift`) | P |
| `lem:certexists` | certificates at sign-passing orders | `certexists_plus`, `certexists_minus` | P |
| `lem:tau-shift` | τ-shift of seeds | `tauShift` (`TauShift.lean`): theorem, via `DerivedModel.tauShift_of_cluster` | P (literature: `clusterModel_exists`) |
| `prop:signstable` | sign-stable seed order | `DerivedModel.signstable` | P (τ-shift) |
| `thm:completeness` | Theorem B (wild case; E3 form: some order succeeds) | `theoremB'` (model of `clusterModel_exists`; `DerivedModel.theoremB` for any model) | P (ST, `clusterModel_exists`) |
| `alg:walk` | the axis walk | `WalkStep` (+ `walkStep_map/lift/neg`), `WalkOK`, `WalkReaches`, `CertifyOK0`; the justification of the stopping rule (beyond the thresholds the verdict is constant) is `certify_stable_big`/`certify_stable_small`; the loop itself is not formalized as a computation | defined / P |
| `thm:walk` | Theorem B′ | `TF.theoremBp` (`TheoremBpT.lean`, via `TF.walk_conclusion`, `TF.walk_inc_step`/`walk_dec_step`, `TF.walk_inc_reaches`/`walk_dec_reaches`, `TF.standard_axis`, `TF.prop_descent_terminal`); no derived model | P (ST) |

## §6 Decidability
| Label | Statement | Lean | Status |
|---|---|---|---|
| `thm:decidable` | Theorem D | `decideMA_iff` (certificate-search form) via `smallSeed` (`SmallSeed.lean`); **exponential search form** `decideMA'_iff` (`DecideExp.lean`, as Algorithm 4′: BFS over the quivers reached inside the box `max(β,2)`, `card_reach_le`, then certificates bounded by `certBound' n β ≤ (n+β+2)^{5(n+3)⁴}` (`certBound'_le`; wild rows via the least window, `least_window`, and `wild_coords` for all shifts); `decideMA'_search_le`: at most `(n+β+2)^{12(n+3)⁶}` (quiver, certificate) pairs, no axioms; the cost of one check is single exponential but not formalized); equivalence part: `decideME_iff` (`RelCert.lean`: a small certificate for `B₁`, BFS from `B₂` inside the box, and a small certificate whose acyclic quiver is at most `n²` reflections from that of `B₁`; no Caldero–Keller). **Axioms: `decideMA_iff`, `decideMA'_iff`, `decideME_iff`: `speyerThomas` only** (no derived category, no Caldero–Keller, 2026-11-14) | P (literature: ST) |
| `lem:trace` | trace bound | `sum_sq_le_trace` | P |
| `lem:candidate` | candidate set | `candidate` (seed order ⇒ same Coxeter polynomial and trace bound) | P (ST, IS) |
| `lem:scale` | scale of the axis | `DerivedModel.scale` (`χ_U(z₊,z₋) = κ₊κ₋χ₀(y⁻,y⁺)`, `|η| = √(|κ|/u(s))`) | P |
| `lem:gstar` | `g_* > 0` | `gstar` (no derived model): for `δ`-good `u` every simple root of the axis chamber has `φ_u`-height `≥ √u min(δ,2) √(νlow(n,T) |ℓ⁺·y⁺|)`, `T = n + n(1+β)ⁿ` (via `TF.heights`, `nuF_transport`, `nu_lower_of` + `pq_ne_zero` for the slice quiver, trace bound) | P (no axioms) |
| `lem:goods` | good values of `s` | `goods` (log coordinates) | P (no axioms) |
| `lem:descentbound` | descent bound | `DerivedModel.descentbound` (with an explicit lower bound `h` for the simple-root heights in place of `√u g_*`), via `card_wpos_le`, `descent_steps_le` | P |
| `lem:window` | certificate window | `window` (+ `window_plus`, `window_minus` refactored out of `certexists`, `certifyAt_transfer`); existence of `m₀`, not its computability | P (dominance) |
| `alg:bounded` | BoundedDecide | not formalized as an algorithm (exact algebraic arithmetic); `decideMA` is the formal decision procedure | out of scope |
| `lem:sizes` | sizes | (a) `companionInv_abs_le`, `companionInv_rowsum_le`, `cox_abs_le`, `cox_rowsum_le`, `cox_eigenvalue_le`, `coxInv_abs_le`; (b) `norm_adjugate_le`, `norm_adjVal_le`; (c) weights of slice quivers via `sum_sq_le_trace` in `wild_small`; (d) not needed | P |
| `lem:liouville` | Liouville | `liouville`, `liouville_of_root` (root of any monic integer polynomial) | P (no axioms) |
| `lem:lower` | lower bounds | (a) `rho_sub_one_ge`; (b) not needed (window via Perron functionals, see `caps`); (c) replaced by `K_le`/`K_ge` (scale bound `K_ab` in the order frame); (d) `nu_lower` (normalization-free via the rank-one adjugate, `adjVal_lower`), invariance under slices `nuF_transport` | P |
| `lem:heights` | heights of simple roots | first part: `TF.heights` (`Gstar.lean`, no derived model; `DerivedModel.heights` also kept); second part at the midpoint of the standard chamber: `std_height` (with `nu_lower`) | P |
| `lem:caps` | uniform caps | **different route** (no descent, walk, `sep` or Cauchy estimate): `wild_small` (`SmallWild.lean`). The standard chamber of the slice quiver is wide (`std_width`, Liouville for `Ψ(W₁-W₂)/Ψ(W₂)`), coordinates of the shifted `c`-vectors are bounded by heights at its midpoint and `K_le` (`wild_coords`), and the window is `M` with `ρ^{2M}κ > ρ²`, `κ = Kg/Kc` (`window_real`, `K_ge`, Bernoulli) | P (literature, dominance) |
| `thm:explicit` | explicit runtime | operation count of Algorithm 4′: needs a cost model, out of scope; its search-size content is `decideMA'_search_le` (single exponential: `(n+β+2)^{12(n+3)⁶}` quiver–certificate pairs, with a different exponent from the writeup's `8n⁵` operations); the certificate-size consequence is the theorem `smallSeed` with the explicit computable bound `certBound` (much larger than the writeup's) | out of scope / P |

## Later additions to the writeup (by other sessions)
| Label | Statement | Lean | Status |
|---|---|---|---|
| `lem:gset` | which exponents certify | `gset` (+ `reachable_isRealRoot`, `dot_coxPow`, `pattern_smul`): for a basis reached by moves with triangular Gram matrix and `θλ₊+λ₋ > 0` on it, the rows of `C_m` have the sign of `θρ^{2m}λ₊(e_k)+λ₋(e_k)` and `Certify` succeeds at `m` iff `StOk` holds for that pattern up to sign. (The interval structure of `G(σ)` is not stated.) | P (`speyerThomas`-free; Kac) |
| `lem:fold` | depth increases under folding | `Depth.fold` (standard positive system; depth `dp` = least length of a word sending a root out of `Δ⁺`) | P (no axioms) |
| `lem:rays` | depth along rays | `Depth.rays` — proved **without Dyer's canonical roots**: root sequence `e₀ = x'`, `e₁ = y`, `e_{k+2} = αe_{k+1} - e_k`, sign lemmas for the recurrence (`rec_pos`, `rec_neg`) and finiteness of inversion sets (`invW_finite`) | P (no axioms) |
| `thm:depth` | depth bound for the greedy descent | `Depth.depth_step` (each greedy step `GStep` lowers `D = Σ dp_P(γ_i)`), `depth_bound` (at most `D(Γ₀) - n` steps), `dp_le_ht`; order-frame form `TF.depth_order` (no derived model, `PortsT.lean`) (greedy steps transported by `gstep_transport`): at a seed order, at most `Σ_a dp_P(L(±e_a)) - n` greedy steps | P (frame of `Q₀`: no axioms; order frame: literature) |
| `cor:6n4` | improved runtime exponent `T(B) ≤ (n(1+β))^{6n⁴}` | an operation count, like `thm:explicit` (no cost model); its mathematical ingredient, at most `Σ_a ht(w_a) - n` descent steps, is `DerivedModel.depth_order` with `dp_le_ht` | out of scope |
| `prop:lowerbound` | the descent on the triangle `(k+2, 2, k)` takes `≥ k/2` steps | `LowerBound.lean`: `triK`, `triK_mutationAcyclic` (even `k`; one mutation lowers `k` by two, `mutate_triK`); `triK_descent_long` (combinatorial core: with `x_j = e₁ - jδ`, while `2(t+1) ≤ k` the only admissible move is `x_t ↦ x_{t+2}`); `lowerbound` (eigenfunctionals `λ±` for `ρ = 3+2√2` with the algorithm's relative sign, `s² \|λ₊(e₀)\| > \|λ₋(e₀)\|`: every run that stops after `t` steps has `k ≤ 2t+1`; the eigenvectors are explicit in `ℚ(√2)`, `triK_eigen_form`); `lowerbound_solver` (with the solver's normalization by adjugate rows, `\|λ₊(e₀)\| = \|λ₋(e₀)\| = (ρ-1)²`, so the condition is the writeup's `s > 1`). Order: `triK_inLambda` (`(0,1,2) ∈ Λ(triK k)`, no axioms) and `triK_transport` (it has transport data to the acyclic `triK 0`, i.e. behaves like a seed order, Proposition `anyclass`); that it is literally a seed order (Proposition `seedorder`(a)–(c)) is not formalized | P (descent bound: no axioms) |
| `lem:swap` | exchanging adjacent unjoined labels of a seed order | `seedOrder_swap` (+ `SeedOrderProps`, `exists_seedOrderProps`, `swap_lt_iff`) | P (no axioms beyond `seedOrder`) |
| `thm:P` | Theorem P, corollary form: every order making `C_tᵀU₀C_t` unitriangular (in particular every seed order) lies in `Λ(B^t)` | `thmP` (+ `IsChordlessCycle`, `wind`, `InLambda`; `wind_congr`: winding numbers depend only on the relative order of joined vertices; `opos_lt_iff_companion` and `wind_eq_of_companion` = the proof of [Ne, Lemma 4.7]: for joined `v, w`, `v` precedes `w` iff `u_vw ≠ 0`). Total properness itself is not defined; the statement `σ ∈ Λ(B^t)` is what the algorithm uses | P (`speyerThomas` only; `neville_fn` is a theorem, `SevenCycles.lean`) |
| `cor:Lambda` (1), (2) | `Λ(B) ≠ ∅` for mutation-acyclic `B`; exchanging adjacent unjoined vertices preserves `Λ(B)` | `lambda_nonempty`, `InLambda.swap` (+ `InLambda.of_relabel`) | P (`swap`: no axioms) |
| `cor:Lambda` (3) | the algorithms may try one order per class | not restated (the algorithms over orders are not formalized as computations); its content is (1), (2), `seedOrder_swap` and, more strongly, `prop:anyclass` below | — |
| `lem:reject` | at most `n` bad values of `s` at a seed order | `TF.theoremBp_reject` (+ `TF.BpGood`, `TF.card_nongeneric_le`): for every finite set of positive rationals, at most `n` are bad (descent not terminating, or a terminal basis not walking to a certificate) | P (ST) |
| `prop:anyclass` | every order of `Λ(B)` behaves like a seed order | `isTransport_of_inLambda` / `isTransport_of_inLambda'`: every `o ∈ Λ(B')` (`B'` in the mutation class of an acyclic `B`) has transport data `IsTransport B (U(B', o)) L` (via `thmP`, the theorem `fn_wiggle` ([FN, Thm 2.14], proved in `Wiggle.lean` without axioms), and `transport_of_moves`: rotations act by `rot_gram` = [FN, Prop 4.4], exchanges by `IsTransport.swap`); `anyclass_lambda` (no derived model): the descent never runs forever for generic `u`; `descOK_of_transport`: it ends obtuse (`DescOK`). The earlier `anyclass` (orders reached from a seed order by `OrderMove`) is `TF.anyclass` (`PortsT.lean`) | P (ST) |
| `cor:R2` | one-class NO rule | `corR2`: for `o ∈ Λ(B')`, the Coxeter matrix of `U(B', o)` has the characteristic polynomial of `Φ_B`, and for normalized eigenfunctionals `λ±` at most `n` values in any finite set of positive rationals `s` have `¬ DescOK` at `sλ₊ + s⁻¹λ₋`. No Theorem M, no derived model (`TF.transport`, `TF.prop_descent`) | P (ST) |

## §8 Final remarks
| Label | Statement | Lean | Status |
|---|---|---|---|
| `prop:lorentz` | termination in the Lorentzian case | `lorentz` (+ `axis_timelike`, `lorentz_coercive`, `finite_norm2_le`); "Lorentzian" = `IsLorentzian` (negative vector exists, its orthogonal complement is positive definite; equivalent to signature `(n-1,1)` by Sylvester) | P (no axioms) |
| `conj:P` | proper orders suffice | — | open (not a theorem) |

## Selecting the class (writeup `sec:select`, added by another session, 2026-11-12)
| Label | Statement | Lean | Status |
|---|---|---|---|
| `lem:zflip` | Perron vectors under source-to-sink flips | `IsPerronVec.rotO` (`PerronFlip.lean`; `compV` = `X_O`, `IsPerronVec` = kernel of `X_O + μX_Oᵀ`); exchanges: `compV_congr`; along moves: `perronVec_of_pot` | P (no axioms) |
| `lem:perronrule` | at most one one-signed class; the Perron rule | `perron_rule`, `perron_unique` (the kernel being a line is a hypothesis, as in the writeup's "up to a common scalar") | P (no axioms) |
| `lem:dual` | Lemma D: dual basis of the `c`-vectors = minus classes of lifted cluster-tilting summands | `GMat.lean`: `G`-matrices by [NZ, Prop 1.3], **[NZ, Thm 1.2]** `G_tᵀC_t = I` proved, dual basis `D = U₀^{-T}G` with `DᵀU₀C = I`. `ClusterCat.lean`: the cluster category by lifts, mutation of cluster-tilting objects; **strong form** proved: `ClusterModel.lemmaD` (`ClusterIndex.lean`) from the index data of `clusterModel_exists` (Palu, Dehy–Keller Thm 3.1) and `fuKeller_gvec_mutation` (Fu–Keller Thm 6.3(e)) | P (literature) |
| `lem:seedframe`, `lem:deepsign` | frames give seeds iff `StOk`; signs of deep frames | `seed_of_frame` (⇐ of `seedframe`, via Speyer–Thomas), `frame_pow` (the translated frames `±Φ^m L e`); `deepsign`(a) in the form used, inside `select_pass` (signs of `Φ^m w` from the Perron limit). Sections `Σ_m = τ^{-m}Σ₀` have slice quiver `Q₀` again, so everything is phrased in the `Q₀`-pattern with `Φ^m`-coordinates | P (literature) / partial |
| `thm:select`, `cor:perronNO` | exactly one class passes the `λ±` test; Perron rule; new NO rules | (a) **existence**: `DerivedModel.select_exists` / `select_exists_lambda`, unconditional `select_exists'` (re-rooting by sink rounds: `stable_C_plus`, `signstable_plus`; the seed order of a `λ₊`-sign-stable seed passes); **uniqueness**: `select_unique'` (`select_unique` for a given model). (b) passing ⇒ one-signed: `select_pass'` (`DerivedModel.select_pass` for a given model). (c) and **`cor:perronNO`**: `perronNO` / unconditional `perronNO'` (at a mutation-acyclic wild input, the Perron vector of any `o₀ ∈ Λ` has no zero entry and the Perron rule from `o₀` gives a passing order of `Λ`). The Perron vectors at an order with a transport form a line: `perron_line` (axiom-free, from `SpectralData.simple` and conjugacy of `c_U` with `Φ`), so no extra hypothesis. **`λ₋` side** (`SelectMinus.lean`): `select_pass_minus` (deep `Φ^{-m}` frame; Lemma D objects with `q > 0`), `select_exists_minus` (seed order of a `q`-sign-stable seed, `signstable_of_cluster`), `perron_line_minus` (axiom-free: `(U + ρ⁻¹Uᵀ)z = 0` ⇔ `c_U z = ρ z`), `select_unique_minus`, `perronNO_minus`, unconditional `select_exists_minus'`, `perronNO_minus'`. No Theorem M | P (literature, incl. `clusterModel_exists`) |
| `thm:chain` | certifying classes form a chain (sketch, assumes Theorem M) | **`chain`** (`ChainFull.lean`): for a connected wild acyclic `Q₀`, `B'` in its class, `o⁺ ∈ Λ(B')` with positive `ρ`-Perron vector and a normalized Perron pair `(z⁺, z⁻)`, an order `o ∈ Λ(B')` has `G(o) ≠ ∅` (intrinsic `GNonI`, from any normalized Perron pair at `o`, writeup Lemma `gset`; class invariant `gnonI_congr`; pairs exist `exists_normPair'`) iff its orientation is `O⁺ ⊕ cut(J)` for an initial segment `J` of `(V_tr, r)`. Count `initSeg_card_le` (`≤ n+1`); `O⁻ = O⁺ ⊕ cut(V_tr)`: `DerivedModel.chain_minus`. Proof as in the sketch but rooted at a **slope reference** (`SlopeRef.lean`, `slopeRef_exists`: source steps at the vertex of least `u`, re-sorted by Theorem M, until the projectives lie in one `ρ²`-window; `u` transported along frames, `ratY_transport`). In that reference the slope sections are the partial-round roots `r_j` (`srcPrefix j`), where Lemma D is derived from Lemma D at `r_0` by the source left-end formula [NZ, Prop 1.4] (`LeftEnd.lean`, axiom-free; `PrefixRoot.lean`, `lemmaD_prefix`). Chamber identification `prefix_coord_nonneg`, frames `frame_of_seed_prefix` (`PrefixFrame.lean`); `V_tr`, `r` from the deep seed `deep_ratio`; (⊆) `chain_sub`, (⊇) `chain_sup` (`ChainCore.lean`); `GNon` (reference) ⇔ `GNonI` (intrinsic): `gnon_iff_gnonI` | P (literature, incl. `clusterModel_exists`; no new axiom) |
| `prop:windingorder` | one element of `Λ(B)` in polynomial time | `WindingOrder.lean`: step (3) — `windingorder_sound` (difference constraints on arrows + periods of `κ` equal to the targets on all chordless cycles ⇒ sorting by `Y mod N` gives an order of `Λ(B)`) and `windingorder_complete` (if `Λ(B) ≠ ∅`, such `Y` exist for `N = n+1`). Not formalized: step (2) (that `κ`, solved from a `GF(2)`-basis of chordless cycles, has the right periods on all chordless cycles) and the running time | P (no axioms) / partial |
| `alg:select`, `thm:selectdecide`, `prop:selectpoly` | SELECT and its correctness; polynomial selection | **superseded (2026-11-28/30)**: SELECT with cost bounds is part of the polynomial decider (`SelectCost.lean`, `SelectStage.lean`; end to end `mutationAcyclic_in_P` in `DecideFinal.lean` and `E2E/*Final.lean`) | P (no axioms) |
| `conj:UG`, `rem:ugstatus` | Conjecture UG (uniform growth in the height-bounded numbers game) and its status | **proved (2026-11-28)**: `ug_strategy` (`UGStrategy.lean`), classification-free `ug_strategy_uncond` (`UGPattern.lean`) | P (no axioms) |
| `lem:consecutive` | an episode directly followed by another one halves its top vector | `consecutive` (`AccelConcrete.lean`), from (F2) `thick_of_case2` and (F3) `f3`; the rank-two facts come from `AccelRoots.lean` (`heights_ne`, `f2_bound`: the two chains through a positive pair cannot both stay in `P`, by finiteness of inversion sets — no Dyer) | P (no axioms) |
| `thm:accelr` | accelerated descent: `≤ nX + (nX+1) Σ_{r<n} U_r(X)` macro-steps, given UG_r | `accelr` (`AccelConcrete.lean`): every run of ACCEL-R (`AccelCount.lean`: `Call`, abstract count `accel_count` via `cost ≤ t + Σ U_r (t + d + [s])` and the potential `t + d ≤ Ψ₀ - Ψ`) whose reductions modulo `r` vectors use `≤ U_r` macro-firings. `AccelRun.lean`: the steps preserve the invariant of the descent (`fire_valid`, `macro_valid`, incl. the `α = 2` division); with the macro-firings of Conjecture UG (single firings and `Ã₁`-runs, `RedR`), **`U₁ = 1`** (`red_one`) and **`U₂ ≤ 2X + 3`** (`red_two`, via the fired values `V_{t+2} = aV_{t+1} - V_t`, `seq_bound`); **termination and end** (`accel_run`: a complete run exists from every valid state, `accel_exists` by induction on `|I|` and a counting measure on heights; it ends at `Π_φ`, `accel_end`, by Dyer); **every run terminates** (`AccelSteps.lean`: a small-step semantics `AStep` on states with a call stack, covering every choice of thick move, top, firing and stopping T-position; `no_infinite_run`/`acc_of_good` by the lexicographic ranking `(meas, stack weight)`, with `no_fresh_finish` — an episode cannot end where it started — from (F2) and the top; `halts_at_pi`: a reachable configuration with no step has an empty stack and is `Π_φ`; macro-firings are nonempty compositions of firing steps, `macro_steps`); **the outer count holds for every run** (`run_call`: every complete run, counted by `Run`, is a `Call` run with each episode as one step, via a continuation invariant `Inv`; `run_count`: `≤ nX` thick steps and `≤ (n-1)(nX+1)` episodes, whatever the choices; firings inside reductions are bounded only with the UG plays); **finite bound on all steps** (`run_steps`: every run, complete or not, has `≤ nX + n(H₀-h_min)/h_min + 3(n-1)(nX+1) + 1` steps; `run_fire`: firings lower the total height by `h_min`; `run_len`: stack accounting; `run_extend`: every run extends to a complete one). The writeup's definition of macro-firings in §8.7 (any composition of firings) was corrected to that of Conjecture UG | P (no axioms) |
| `thm:rank4` | rank four is polynomial (modulo UG for `r = 3`) | **superseded**: polynomial time in every rank, `mutationAcyclic_in_P` and the `E2E/` variants | P (no axioms) |
| `lem:R1` | obtuse ends are slice chambers | without a derived model: `TF.generic_of_obtuse`, `TF.lemR1` (`PortsT.lean`, no axioms); originally `R1.lean`: `DerivedModel.generic_of_obtuse` (an obtuse end with positive heights forces `u` generic, for every `u > 0`: a nearby generic `u'` keeps the heights positive (`exists_generic_near`), Tits + Dyer at `u'` make `LΓ` a simple system `w e`, so every real root is `±ℕ LΓ` and `φ_u` vanishes on none); `DerivedModel.lemR1` (then Proposition `descent` gives the triangular Gram matrix and the mutation class) | P (no axioms) |
| `sec:tauproof` | proof of Lemma `tau-shift` from `lem:dual` | formalized: `ClusterMut.lean` (mutation of cluster-tilting objects, involutive, commutes with `τ_C`), `ClusterRound.lean` (source round = APR: `ctOf_srcRound`; `m` rounds act as `τ_C^m`: `ctOf_srcRep_append`), `ClusterStab.lean` (transjective lifts `cT`, classification `fd_cases`, `stable_dvec`, `stable_C`, `tauShift_of_cluster`) | P (literature: `clusterModel_exists`) |
| `rem:STconv`, `rem:impl`, `rem:exactimpl`, `rem:auto`, `rem:select` | remarks on conventions and implementations | not mathematical statements | n/a |

## Combinatorial Theorem M (`docs/combinatorial-M/PROOF.md`, 2026-11-14)

| PROOF.md | statement | Lean | status |
|---|---|---|---|
| Theorem 1 | arrow inequality `r_k < r_l < ρ² r_k` (`r = y⁻/y⁺`) | `arrow_ineq` (`ArrowIneq.lean`): flows `f(k,l) = c_k (ρN+Nᵀ)_{kl} a_l` form a circulation (`out_eq`, `in_eq`); at an edge of maximal ratio `T`, conservation at both ends (`side`, `pair`) gives `(1+T)²ρb² ≤ T(1+ρ)²`, so `T ≤ ρ`; `T = ρ` propagates (`extremal`, `no_extremal`) to all weighted degrees `2`, against `wild_deg3` | P (no axioms) |
| Corollary 1.1 | `χ(y⁻, y⁺) = ℓ⁺(y⁺) > 0` | `ellP_yp_pos_comb` | P (no axioms) |
| Corollary 1.2 | `u` decreases along arrows of `T` | used as `upper_of_sorted` (`SlopeRef.lean`) and in `phi_simple_ends` | P (no axioms) |
| Lemma 3.2(c), Theorem 2 | at the projective section: `e_k = p_k − Σ_{k→l} b p_l = −Φp_k + Σ_{i→k} b Φp_i`, `φ_t(e_k) ≥ 0` at both walls | `phi_wall_zero`, `phi_wall_one`, `phi_simple_ends`, `phi_simple_pos`, `std_sign` (`StdChamber.lean`, scalar form via the eigen-equations) | P (no axioms) |
| Corollary 2.3 | `p, q ≠ 0` on real roots | `std_nonvanishing`, for a quiver whose standard chamber is an axis chamber (enough for Theorem D) | P (no axioms) |
| Corollary 2.4 / Lemma heights | heights of simple roots | `std_height_simple` (sign cases of `q(e_k)`; the zero of `f_k` lies outside the walls, which are values of `u` on `T`), `std_height` with `nu_lower_of` | P (no axioms) |
| assembly for Theorem D | slope reference with axis standard chamber | `slopeRef_exists` (model-free), `axis_of_window`, `wild_small` (`WildSmall.lean`) | P (ST) |
| Lemma 3.1 | mesh identity | `mesh_proj`, `mesh`, `IsMove.mesh` (`GenSection.lean`) | P (no axioms) |
| reachability | any two sections are joined by moves `k ↦ k ± e_i` | `exists_move_toward`, `section_induction` | P (no axioms) |
| Lemma 3.2(a),(b) | every section has a frame: `w ∈ W` with `w e_b` the `χ`-dual basis of the section, Euler Gram matrix of the reflected quiver `secQ B k`; a move at `i` is `w ↦ w s_i` | `SecFrame`, `SecFrame.move`, `secFrame_exists`, `SecFrame.unique`; `SecFrame.sliceChamber` (triangular in the order `secKey`, `secQ B k` mutation equivalent to `B` by sink/source mutations: `IsMove.secQ_mutate`, `secQ_mutEquiv`) | P (no axioms) |
| Lemma 3.2(c) | `γ_a = x_a − Σ_{a→b} b x_b = −Φx_a + Σ_{b→a} b Φx_b` | `SecFrame.gamma_eq`, `SecFrame.gamma_eq'` | P (no axioms) |
| Corollary 1.2 | `u` decreases along every arrow of `T` | `tu_arrow` | P (no axioms) |
| Lemma 3.3 | successor-closed tails are sections | `isSection_of_succClosed`, `exists_section_of_tail` | P (no axioms) |
| Theorem 2 | for `u ∉ u(T)`: `φ_u > 0` on the frame of `{u(X) < u}`, so its chamber is that slice chamber | `SecFrame.ends`, `SecFrame.phi_pos`, `exists_section_of_u`, `axis_chamber`, `posSys_eq_wPos_of_pos` | P (no axioms) |
| Corollary 2.1 | genericity, finite inversion sets | `phiU_generic'`, `invSet_phiU_finite'` (`DescentT.lean`) | P (no axioms) |
| Corollary 2.2 | coinciding walls | the flip structure: `SecFrame.move_gamma` (the crossed root is `∓[x]`), `TF.level_slice`, `TF.pset_flip` | P (no axioms) |
| Corollary 2.3 | `p, q ≠ 0` on real roots | `pq_ne_zero` (general) | P (no axioms) |
| Proposition `slice` (model-free) | positive system of a slice chamber | `slice_pset'` (`PSetT`), via `SecFrame.tclass_mem` (anchored at an axis chamber) and `SecFrame.nonT_mem` (anchored at `Δ⁺`); `tclass_inj`; preprojective positivity `TF.tclass_nonneg'` | P (no axioms) |
| Lemma `perron`(e) / dlPT | `p < 0 < q` on positive real roots outside `±T` | `perron_regular'` (generic values of `u` are dense: `exists_generic_between`) | P (no axioms) |

## Former axioms now proved
* `finiteType_weights` (FZ/BR/FST weights `≤ 2`): `weights_le_two_of_psd` (2026-11-12), by Cauchy–Schwarz on the `c`-vectors at a
  seed order; replaced by the smaller literature axiom `isWild_of_not_psd` (Kac's trichotomy + Ringel/Howlett), itself now a theorem (`WildPSD.lean`, elementary sweep argument).
* `spectral_dominant` (our claim (H5) for quivers with cycles): first (2026-11-12) derived from the literature axiom
  `preinj_limit`; since 2026-11-13 a theorem without axioms (`SpectralExists.lean`).
* `spectralData_nonempty` and `preinj_limit` (2026-11-13): removed. Ringel, Math. Ann. 300 (1994), formalized:
  `PerronFrobenius.lean` (Perron–Frobenius for primitive matrices), `RingelCone.lean` (Props 2–3; primitivity via the
  cone order instead of Ringel's exact-time claims), `WildDeg.lean` (wild ⇒ vertex of degree `≥ 3`), `MakeSource.lean`
  (Lemma 1), `GripExists.lean` (Prop 1 via minimal partial grips), `FlipMoves.lean` (moves across predecessor-closed
  sets preserve the Coxeter polynomial and positive eigenvectors), `Arbor.lean` + `BipartiteSpec.lean` (A'Campo's
  bipartite case, `Φ + Φ⁻¹ + 2 = T²`), `SpectralExists.lean` (assembly; `y⁺` from the opposite quiver).
* `smallSeed` (our claim from Theorem D): `SmallSeed.lean` (2026-11-12). Wild case `wild_small`, finite/affine case
  `smallSeed_finite` (via `weights_le_two_of_psd`; case split by the theorem `isWild_of_not_psd`), disconnected case by gluing (`Glue.lean`).
* `realRoot_nonneg_or_nonpos` (Kac): `Kac.realRoot_sign` in `Kac.lean` — word length in the matrix group, parity via
  `det r_i = -1`, minimal factorization `w = v v_I` through a rank-two subgroup, and the rank-two computation with
  `d_{k+1} = c d_k - d_{k-1}` (braid relation for `c = 1`, commutation for `c = 0`).

* `dyer_simple_system` (Dyer, case `W' = W`, for bases): `dyer_simple_aux` in `Axioms/Dyer.lean` — with
  `P = (Γ_i)` and `S' = PᵀSP`, `s_{Γ_i}P = P s'_i`; Kac's theorem for `S'` and `Kac.eq_one_of_nonneg` show every
  `e_j` is some `Γ_i`.

* `dyer_rank2`: removed. In `nostuck` (case `α = (γ,γ') ≥ 3`) the roots `β_k = d_{2k+1}γ - d_{2k}γ' = (s_γ s_{γ'})^k γ`
  (`d = Kac.cheb α`) are positive and `s_{γ'}β_k` negative under the "stuck" inequalities, contradicting
  `posSys_inv_finite` (inversion sets of elements of `W` are finite).

* `bdsw_generate`: removed. `cvec_generate` (`SeedOrder.lean`): along a mutation at `k`, each `c`-vector `c_j`
  (`j ≠ k`) becomes `c_j` or `s_{c_k}(c_j)` (`cvec_mutate_mem`, from the order of `seedGram` and
  `B^t = C_tᵀB⁰C_t`), so the generated reflection group is unchanged.
* `igusaSchiffler`: removed (2026-11-13). For a nondegenerate Cartan form the conclusion is linear algebra
  (`igusaSchiffler_nondeg`); for corank `≥ 2` the linear algebra alone admits nonzero antisymmetric solutions, but
  only factorizations by `c`-vectors are used, and a seed of `B⁰` is a block of a seed of the nondegenerate
  enlargement `bigQ B⁰ w = [[B⁰, wI], [-wI, 0]]`, so `seedGram` follows from the nondegenerate case.

## Supporting results (not numbered in the writeup)
* `projClass_eq_projVec`, `tclass_isRealRoot`: `[P_i] = s_{n-1}⋯s_{i+1}e_i`, so classes of `T` are real roots.
* `DerivedModel.realRoot_cases`: every real root is `±[X]`, `X` transjective or regular .
* `DerivedModel.T_degrees`: maps between objects of `T` live in degrees 0 and 1.
* `DerivedModel.euler_T`: `χ₀([X],[Y]) = hom(X,Y) - hom(X,Y[1])` on `T`.
* `simple_of_flip`, `wPos_mul_simple`: positive systems differing in one root; crossing a simple wall.
* `standard_axis` (`Q1Axis.lean`): the standard chamber of a slice quiver is an axis chamber. The writeup uses the derived equivalence; the Lean proof only uses `P(Δ⁺_{Q₁}) ⊆ Δ⁺(φ_u)` and the signs of `φ_u ∘ P` on the preprojectives and preinjectives of `Q₁`.
* `IsLevel`, `WState`, `level_slice`, `pset_standard` (`Walk.lean`): the chambers met by the axis walk.
* `dominant_limit`: powers of a matrix with a simple strictly dominant eigenvalue.
* `isConnected_mutate`, `isConnected_of_mutateSeq_eq`: mutation preserves connectedness.

## Errata found by the formalization
* **E1** (`lem:tits`): "`Π_φ` consists of the indecomposable elements of `P_φ`" is false for real
  roots. Kronecker quiver (`b₁₂ = 2`): `(2,1)` is a positive real root, not simple, and not a sum of
  two positive real roots. What is true and suffices: `P_φ` determines `Π_φ` (if `uΔ⁺ = Δ⁺` then `u`
  permutes the simple roots, by heights).
* **E2** ((H4)): "the positive real roots are exactly the classes of exceptional modules" needs
  checking for wild quivers (real roots that are not Schur roots). The proofs only use Kac's
  theorem (every positive real root is the class of an indecomposable module) and Lemma
  `perron`(e) for all regular modules, so `Rg^exc` can be replaced by "regular indecomposables whose
  class is a real root".
* **E3** (`thm:completeness`): the idealized Algorithm 1 has no step bounds, and the uncapped
  descent need not terminate at orders that are not seed orders (writeup §8). So it may loop at an
  earlier order and never reach the certifying one. The proof shows the right statement: some order
  `σ` and value `s` exist at which every descent terminates and `Certify` succeeds (equivalently,
  run the orders in parallel).
* **E4** (`lem:nostuck`): the lemma needs `γ ≠ γ'` (for `γ = γ'`, `α = 2`, neither inequality
  holds). This is automatic for distinct vectors of a basis, which is how it is used.

## Axiom removal, route U0: M-A1 `Comb/Weyl.lean` (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §3.1 (γ); journal `docs/axiom-removal/M-A1-journal.md`.
467 lines; standard axioms only; import closure avoids the object layer (`ClusterCat`, …,
`Axioms.FuKeller`). Conventions: `Φ = coxeter B = s_0 ⋯ s_{n-1}`, `Φ⁻¹ = coxPow _ (-1) = s_{n-1} ⋯ s_0`,
`[P_i] = projClass B i = U₀^{-T} e_i`, new `[I_i] = injClass B i = U₀⁻¹ e_i`.
* `reflMat_simple_nonneg`: `s_i` permutes the positive real roots other than `e_i` (wrapper of
  `reflSimple_nonneg_of_ne`).
* `eq_of_word_not_nonneg` (split form `w = l₁ ++ i :: l₂`) and `eq_inv_of_word_neg` (blueprint form):
  the inversion vectors of a word `s_{i_1} ⋯ s_{i_r}` are `s_{i_r} ⋯ s_{i_{j+1}} e_{i_j}`.
* `prefix_refl_simple`: `s_0 ⋯ s_{m-1} e_m = [I_m]`; `suffix_refl_simple`: `s_{n-1} ⋯ s_{m+1} e_m = [P_m]`
  (both from `prefix_aux` / `suffix_aux`, valid for any upper unitriangular `V` and `V + Vᵀ`).
* `coxeter_mulVec_projClass`: `Φ[P_i] = -[I_i]`; `coxPow_neg_one_mulVec_injClass`: `Φ⁻¹[I_i] = -[P_i]`.
* **(γ)** `coxeter_inv_nonpos_iff`: a positive real root `β` has `Φ⁻¹β ≤ 0` iff `β = [I_i]`; mirror
  `coxeter_nonpos_iff`: `Φβ ≤ 0` iff `β = [P_i]`; dichotomy forms `coxeter_inv_nonneg_or_eq_injClass`,
  `coxeter_nonneg_or_eq_projClass`.
* Also: `injClass_nonneg`, `projClass_nonneg`, `injClass_isRealRoot`, `injClass_eq_simple_of_source`
  (`[I_k] = e_k` at a source), `projClass_eq_simple_of_sink`, `coxPow_neg_one_eq`,
  `coxPow_neg_one_mul_coxeter`.

## Axiom removal, route U0: M-A2 `Comb/DualSign.lean` (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §3.1 (Theorem F1); journal
`docs/axiom-removal/M-A2-journal.md`. 493 lines; standard axioms only (all 41 public constants);
import closure (`DualRoots`, `Comb.Weyl`) avoids the object layer and `GenSection`. **Gate G1:
Theorem F1 is fully proved**, with no hypotheses beyond `IsSkew B⁰`, `UpperLabelled B⁰` (and the
source condition `∀ i, B⁰ i k ≤ 0` where needed). M-A1 + M-A2 = 960 lines (stop rule: 2.3k).
Notation: `c_a = (seedOf B⁰ ks).cvec a`, `d_a = dvec B⁰ ks a`, `e_a = -(Φ *ᵥ d_a)`, `χ₀ = bil U₀`.
* `bil_dvec_cvec`: `χ₀(d_a, c_b) = δ_ab`; `eq_dvec_of_bil`: uniqueness of the right dual;
  `leftDual_neg_coxeter`: `χ₀(c_b, e_a) = δ_ab`.
* `unitri_block_inv_nonneg`: for upper unitriangular `G` and `G X = 1`, `X_ab ≥ 0` whenever
  `G_cd ≤ 0` on `a ≤ c < d ≤ b` (with `unitri_inv_lower`, `unitri_inv_diag`); replaces the Neumann
  series.
* `cgram B⁰ ks τ` (Gram matrix of the `c`-vectors in the order `τ`), `IsGramOrder` (the output of
  `seedGram`), `cgram_isUnitri`, `cgram_nonpos`; `dvec_eq_cmat_gram`: `D_τ = C_τ G^{-T}`,
  `E_τ = C_τ G⁻¹`.
* (α) `dvec_nonpos_of_cvec_nonpos` (refined `dvec_le_cvec_of_cvec_nonpos`: `d_a ≤ c_a ≤ 0`);
  (β) `neg_coxeter_dvec_nonneg` (refined `cvec_le_neg_coxeter_dvec`: `0 ≤ c_a ≤ e_a`).
* **(∗)** `dvec_sign`: `Nonpos d_a ∨ ∃ i, d_a = projClass B⁰ i`.
* **(∗∗)** `cvec_eq_simple_of_dvec_eq_projClass`: at a source `k`, `d_a = [P_k] → c_a = e_k`.
* Row `k` of `gmat` at a source: `gmat_apply_source` (`g_b(k) = d_b(k)`), `gmat_row_source_eq`
  (row `= e_aᵀ` if `d_a = [P_k]`), **`gmat_row_signCoherent_source`**, **`gmat_row_pos_iff_source`**.

## Axiom removal, route U0: M-A3 `Comb/RerootA.lean`, `Comb/Reroot.lean` (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §3.2 (Theorem F2); journal
`docs/axiom-removal/M-A3-journal.md`. 465 + 647 = 1112 lines; standard axioms only (all 113
constants of the two modules); import closure (`Comb.DualSign`, `LeftEnd`, `NegPattern`, `ClusterAlg`,
`Mathlib.Data.Fin.Tuple.Sort`; 51 QuiverMutation modules) avoids the object layer, `PrefixFrame` and
`GenSection`. **Gate G2: (TS+) and (TS) are proved**, with no hypotheses beyond `IsSkew B⁰`,
`UpperLabelled B⁰` (no connectivity or wildness). Cumulative M-A1–M-A3 = 2072 lines.
Notation: `R_j`, `Γ_j` = exchange and `C`-matrix of the root `r_j = seedOf B⁰ (srcPrefix n j)`.
* `RerootA`: primed copies of the model-free lemmas of `PrefixRoot` / `ClusterRound`
  (`seedOf_relabel'`, `cvec_signCoherent_of_relabel'`, `exchange_of_relabel'`, `srcPrefix_inv'`,
  `mutateSeq_srcRound'`, `dvec_srcRound'`, `upper_of_key'`, `rotKey'`, `upper_rot'`, `source_rot'`,
  `companion_eq_sub'`, `prefix_UΓ_col'`, `prefix_Γ_col'`, `prefix_R_row'`; M-A8 drops the primes);
  new `cmat_srcRound` (`Γ_n = Φ`), `gmat_transpose_mul_cmat_of_relabel`, `gmat_relabel`,
  `gmat_row_signCoherent_of_relabel`; **F1 at the roots in `B⁰` coordinates**:
  `gmat_root_transpose_mul_cmat`, `gmat_root_row_signCoherent` (row `j` of `gmat R_j ks`),
  `cvec_signCoherent_root`, `exchange_root`.
* `Reroot`: `liftD B⁰ j` (`[P_b] ↦ [I_b]` for `b < j`), `tauD` (`Φ`, except `-[P_i] ↦ [P_i]`),
  `tauInvD` (`Φ⁻¹`, except `[P_i] ↦ -[P_i]`).
  **`dual_at_prefix`** (class-level `lemmaD_prefix`): `(colMat (liftD j ∘ d(srcPrefix n j ++ ks)))ᵀ U₀
  (Γ_j C^{R_j}_{ks}) = 1`, by `leftEnd` with `G ks = gmat R_j (j :: ks)`; the left-end sign from (∗)
  (`liftD_dvec_apply`).
  **(TS+) `dvec_srcRound_append`**: `d_a(srcRound ++ ks) = tauD (d_a(ks))`;
  **(TS) `dvec_revRound_append`**: `d_a(srcRound.reverse ++ ks) = tauInvD (d_a(ks))`;
  iterated `dvec_srcRep_append`, `dvec_revRep_append` (`srcRep'`), `tauD_tauInvD_dvec`,
  `tauInvD_tauD_dvec`, `seedOf_revRep_append_B`. Left-end signs (check S9):
  `gmat_root_row_pos_iff` and `gmat_root_row_pos_iff_round` (positive row `j` at `r_j` for the seed
  `srcRound ++ ks` iff `-[P_j]` is a `d`-vector of `ks`). Also `seedOf_append_reverse_append`,
  `dvec_eq_of_seedOf_eq`, `dvec_injective`, `exists_eq_neg_projClass_of_coxeter_eq`.

## Axiom removal, route U0: M-A4 `Comb/TauShift.lean` + rewire (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §3.3 (F3); journal `docs/axiom-removal/M-A4-journal.md`.
`Comb/TauShift.lean` 507 lines (43 constants, standard axioms only; import closure `Comb.Reroot`,
`ProjRoots`: 53 QuiverMutation modules, none of the object layer, `PrefixFrame` or `GenSection`).
**First payoff: `tauShift`, `theoremB'`, `TF.theoremB`, `DerivedModel.signstable`, `TF.signstable`
(and `DerivedModel.theoremB`, `signstable_of_cluster`) now use only `propext`, `Classical.choice`,
`Quot.sound`.** Cumulative M-A1–M-A4 = 2579 new lines.
* The only wildness input is **`TclassSep B⁰`** (`∀ a b i j, tclass a i ≠ -tclass b j`). From it and
  the Weyl dichotomies: `tclass_nonneg_of_sep` (`m ≤ 0`), `tclass_nonpos_of_sep` (`m ≥ 1`),
  `tclass_inj_of_sep` (replacing `TF.tclass_nonneg'`, `TF.tclass_nonpos'`, `tclass_inj`, which sit
  behind `GenSection`: its closure contains the object layer and even `TauShift`/`SignStable`).
* `tcls` (minus the class of `cT y`), `IsRegClass`; **trichotomy** `dvec_tcls_or_regClass` (and the
  general `tcls_or_regClass`), `tcls_injective`, `tcls_not_regClass`.
* Dynamics: `tauInvD_tcls`, `tauD_tcls`, `iterate_tauInvD_tcls`, `iterate_tauD_tcls`,
  `tauInvD_regClass`, `tauD_regClass`, `regClass_revRound`, `regClass_srcRound`,
  `regClass_revRep`, `regClass_srcRep`.
* **Stabilization** `stable_dvec'`, `stable_C'` (`(srcRep' m).reverse ++ ks`, `Φ^m`), mirror
  `stable_dvec_plus'`, `stable_C_plus'` (`srcRep' m ++ ks`, `Φ^{-m}`, for M-A5);
  `stable_C_of_dvec'` (copy of `SelectExists.stable_C_of_dvec`); **`tauShift_of_tclassSep`**.
* Rewired (statements byte-identical): `TauShift.lean` (imports `Comb.TauShift`, `Perron`; new
  `tclassSep` from `spectralData_nonempty` + `pF_tclass_pos`; `tauShift := tauShift_of_tclassSep`);
  `SignStable.lean` (new model-free `signstable_of_tauShift`, the old body of
  `signstable_of_cluster`; `signstable_of_cluster` and `signstable` call it; explicit
  `import ClusterCat` for `ClusterModel` in a kept statement); `TheoremBT2.lean`
  (`TF.signstable` calls `signstable_of_tauShift`);
  `Discharged.lean` (docstrings only: `theoremB'` was already `TF.theoremB`).
* Side effects: `UserImpl.no`, `no_runsWith`, `no_of_eigenOK`, `no_core`, `no_best_class` are now
  axiom-free too; `select_exists_minus'` no longer uses `fuKeller_gvec_mutation` (still
  `clusterModel_exists`). Remaining axiom users: `select_*'`, `perronNO'` (M-A5), `select_*_minus'`,
  `perronNO_minus'` (M-A6), `chain` (M-A7), `UserImpl.selected_plus_*`, `no_plus_class`.
  Full `lake build` passes (8507 jobs).

## Axiom removal, route U0: M-A5 Select, the `λ₊` side (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §3.3 ("Signs of `p`, `q`"), §5 (M-A5); journal
`docs/axiom-removal/M-A5-journal.md`. New `Comb/PerronSign.lean` (126 lines; standard axioms only;
import closure `Comb.TauShift`, `AxisFacts`: 54 QuiverMutation modules, none of the object layer,
`PrefixFrame` or `GenSection`); consumers `SelectPass.lean` (+26 net), `SelectExists.lean` (+77 net),
`Discharged.lean` (bodies/docstrings). **`select_pass'`, `select_unique'`, `select_exists'`,
`perronNO'` (statements byte-identical) now use only `propext`, `Classical.choice`, `Quot.sound`**;
so do `UserImpl.selected_plus_exists`, `selected_plus_sameOr`, `no_plus_class`. Cumulative new Comb
lines M-A1–M-A5 = 2705 (M-A4 + M-A5 ≈ 0.75k, far below the G3 threshold 2.6k: no interface needed).
* `Comb/PerronSign.lean` (no wildness hypothesis except positivity of `p`/`q` on `tclass`, which is
  `pF_tclass_pos`/`qF_tclass_pos` and is passed in as `hpT`/`hqT`): `tclassSep_of_ev_pos`;
  **`perron_regClass`** (class-level `perron_regular_ct`: `p(-v) < 0 < q(-v)` on regular `v`),
  `pF_qF_regClass`; **`pF_dvec_pos_or`** (class-level `pF_cls_neg_ct`: `d = -[τ^a P_i]` with
  `a ≤ 0`, or `p(d) > 0`); mirror **`qF_dvec_neg_or`** (`d = [τ^a P_i]` with `a ≥ 0`, or `q(d) < 0`,
  for M-A6); **`exists_tclass_depth`** (finitely many vectors avoid `±[τ^a P_i]` for `|a| ≥ M`, both
  sides; replaces the `T_cls_inj` depth argument).
* `SelectPass.lean`: **`select_pass_cls`** (old body of `select_pass`; step (3) depth via
  `exists_tclass_depth`, step (6) via `pF_dvec_pos_or`; `TclassSep` from `tclassSep`),
  **`select_unique_cls`**. `DerivedModel.select_pass`, `select_unique` keep their statements and call
  them (unused `D`/`C` silenced).
* `SelectExists.lean`: model-free `ellP_ne_zero_of_realRoot_cls`, `eventual_sign_cls`,
  **`signstable_plus_cls`** (`stable_C_plus'` at `srcRep' m ++ ks`, `mutateSeq_srcRep'`),
  **`select_exists_cls`**, **`select_exists_lambda_cls`**, **`perronNO_cls`**; the `DerivedModel`
  versions and `perronNO` call them; `DerivedModel.stable_C_plus` (no `hconn`/`hwild` in its statement,
  so no `TclassSep`) keeps its old body and is now unused. `select_exists'`, `perronNO'` call the
  class-level theorems directly; in `Discharged.lean` `select_pass'`, `select_unique'` call
  `select_pass_cls`, `select_unique_cls` with `axisFacts`.
* Also axiom-free now: all `_cls` theorems and the `DerivedModel` wrappers `select_pass`,
  `select_unique`, `signstable_plus`, `select_exists`, `select_exists_lambda`, `perronNO` (they took a
  model as an argument and used `fuKeller_gvec_mutation` through `lemmaD`). Still on the axioms:
  `select_pass_minus'`, `select_unique_minus'`, `perronNO_minus'` (both axioms), `select_exists_minus'`
  (`clusterModel_exists`) — M-A6, `SelectMinus.lean`; `chain` — M-A7; `FK/Main` (Phase I, by design).
* No import re-pointing was needed (`CoxConj`, `FlipMoves`, `Arbor`, `SlopeRef` untouched).
* Full `lake build` passes (8508 jobs, no warnings in `Comb/`, `SelectPass`, `SelectExists`,
  `Discharged`); `UserImpl.No` built explicitly.

## Axiom removal, route U0: M-A6 Select, the `λ₋` side (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §5 (M-A6); journal `docs/axiom-removal/M-A6-journal.md`.
No new Comb file: `Comb/PerronSign.lean` (M-A5) already had the two class-level inputs,
`qF_dvec_neg_or` and `exists_tclass_depth`. Consumers `SelectMinus.lean` 663 -> 737 (+74),
`Discharged.lean` 149 -> 152 (bodies/docstrings). **`select_pass_minus'`, `select_unique_minus'`,
`select_exists_minus'`, `perronNO_minus'` (statements byte-identical) now use only `propext`,
`Classical.choice`, `Quot.sound`.** Cumulative new Comb lines M-A1–M-A6 = 2705 (unchanged).
* `SelectMinus.lean`, new model-free `section Cls`: `eventual_sign_minus_cls` (old body of
  `DerivedModel.eventual_sign_minus`); **`select_pass_minus_cls`** (`hF : AxisFacts sd`; old body of
  `select_pass_minus` with step (3) depth via `exists_tclass_depth … (Or.inr _)` (`M ≤ y₁`) instead of
  `D.T_cls_inj`, and step (6) via `qF_dvec_neg_or hF hskew hup (qF_tclass_pos hskew hup sd)`: a
  `d`-vector `[τ^b P_i]` with `b ≥ 0` gives `d_a = g'•[τ^{m+b} P_i]`, excluded by depth, otherwise
  `q(d) < 0`; this replaces `C.lemmaD`, `perron_regular_ct`, `D.qv_tobj_pos`, `D.sh_tobj_mod_pos`);
  **`select_exists_minus_cls`** (`signstable_of_tauShift` instead of `D.signstable_of_cluster C`; drops
  the unused `i0`); then **`select_unique_minus_cls`** (`hF`), **`perronNO_minus_cls`**.
* The `DerivedModel` versions `eventual_sign_minus`, `select_pass_minus`, `select_exists_minus` and
  `select_unique_minus`, `perronNO_minus` keep their statements and are one-line wrappers (unused
  `D`/`C`/`i0` silenced; `axisFacts` supplies `hF`). `select_exists_minus'` (unused `i0` silenced),
  `perronNO_minus'` call the class-level theorems directly; in `Discharged.lean`
  `select_pass_minus'`, `select_unique_minus'` call `select_pass_minus_cls`,
  `select_unique_minus_cls` with `axisFacts`. `DerivedModel.sh_tobj_mod_pos` is kept (now unused).
* Side effect: `ChainCore.chain_minus` (takes `C`, calls `perronNO_minus`) is now axiom-free too.
  Still on the axioms: `chain` via `ChainCore` (`deep_ratio`, `prefix_sign`, `sign_at_prefix`,
  `shift_ctOf`, `chain_sub`, `chain_sup`) and `ChainFull` — M-A7; `DerivedModel.stable_C_plus`
  (unused); `FK/Main` (Phase I, by design).
* Whole-library axiom scan (every constant of every `QuiverMutation.*` module, 4662 constants):
  non-standard axioms only in the object layer (`ClusterCat`, `ClusterIndex`, `ClusterRound`,
  `ClusterStab`, `PerronCT`, `PrefixRoot`, `FKChain`, `Axioms.FuKeller`), in `ChainCore` (the five
  lemmas above), `ChainFull.chain`, and `DerivedModel.stable_C_plus`. `FK/Main`'s conditional theorem
  and `UserImpl/*` use none.
* Full `lake build` passes (8508 jobs, EXIT 0; no warnings in `SelectMinus`, `Discharged`).

## Axiom removal, route U0: M-A7 Chain (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §5 (M-A7); journal `docs/axiom-removal/M-A7-journal.md`.
New `Comb/ChainSign.lean` (101 lines; standard axioms only; import closure `Comb.PerronSign`: 55
QuiverMutation modules, none of the object layer, `PrefixFrame` or `GenSection`); consumers
`ChainCore.lean` 1413 -> 1852 (+439; generated by `mk_chaincore.py`), `ChainFull.lean` 312 -> 348
(+36; `mk_chainfull.py`). **`chain` (statement byte-identical) now uses only `propext`,
`Classical.choice`, `Quot.sound`; so does every theorem of `ChainCore`/`ChainFull` except the three
object-level ones kept below.** With this, **no constant of the library uses `clusterModel_exists`
any more** (the axiom is its own only user). Cumulative new Comb lines M-A1–M-A7 = 2806.
* `Comb/ChainSign.lean`: **`pF_liftD`** (class-level `pF_liftP`: on a `d`-vector `d` (`tcls y` or
  regular), `p(liftD j d) ≠ 0`; for `d = tcls y`, `p(liftD j d) < 0` iff `y` lies below `Σ_j`; for
  regular `d`, `p(liftD j d) > 0`; the only class moved is `tcls (1, i) = [P_i] ↦ [I_i] = -[τP_i]`);
  **`dvec_shift`** (class-level `shift_ctOf`: `srcRep' a ++ (srcRep' b).reverse` moves `tcls y` to
  `tcls (y₁ + a - b, y₂)` and keeps regular `d`-vectors regular; from (TS+)/(TS)).
* `ChainCore.lean`, new model-free theorems (old proofs, with `ctOf … = D.cT y` replaced by
  `dvec … = tcls y`, `D.uT` by `tu`, `liftP` by `liftD`, `τ_C` by `tauD`): **`deep_ratio_cls`**
  (deep seed `srcRep' M ++ p`, `dvec_srcRep_append`, trichotomy, `pF_qF_regClass`; drops the unused
  `hzm0`), `window_index_cls`, `window_shift_cls`, **`prefix_coord_nonneg_cls`** (port of
  `PrefixFrame.DerivedModel.prefix_coord_nonneg`: its model entered only through the signs of the
  transjective classes, now `tclass_nonneg_of_sep`/`tclass_nonpos_of_sep`; `ev_phiU_tclass`),
  `prefix_sign_cls`, **`sign_at_prefix_cls`** (dual basis of the frame = `liftD j d`, by
  `dual_at_prefix`; `z_x < 0` iff `p(liftD j d) < 0`), **`chain_sub_cls`**, **`chain_sup_cls`**
  (`srcPrefix ++ srcPrefix.reverse` cancels: `seedOf_append_reverse_append`; both drop the unused
  `hzm0`), `chain_minus_cls` (`perronNO_minus_cls`). New bodies use the Comb copies
  `coxPow_mul_coxPow'`, `coxPow_mulVec_tclass'`, `srcRep'`, `mutateSeq_srcRep'`.
* Model versions, statements unchanged: `window_index`, `window_shift`, `prefix_sign`, `chain_sub`,
  `chain_sup`, `chain_minus` are wrappers (unused `C`/`i0` silenced; `D.uT = tu` by `uT_eq_tu`).
  `deep_ratio`, `sign_at_prefix`, `shift_ctOf` (statements about objects; still
  `fuKeller_gvec_mutation`) and `pF_liftP` keep their proofs and are not used any more.
* `ChainFull.lean`: `gnonI_iff_frame_cls`, `gnon_iff_gnonI_cls` (no `D`; drop the unused `i0`) carry
  the proofs, the `DerivedModel` versions call them; `chain` no longer calls `clusterModel_exists`:
  `tu_zero` replaces `D.uT_zero`, and it runs `chain_sub_cls`/`chain_sup_cls`/`gnon_iff_gnonI_cls`
  (its hypothesis `hzm0`, implied by `hnorm`, is now unused; linter silenced, statement kept).
* Statements of all 58 pre-existing declarations of `ChainCore`/`ChainFull` byte-identical
  (`stmtcmp7.py`).
* Whole-library axiom scan (every constant of all 186 modules, 4675 constants): non-standard axioms
  only in the object layer (`ClusterCat`: `clusterModel_exists` itself; `Axioms.FuKeller`:
  `fuKeller_gvec_mutation` itself; `ClusterIndex`, `ClusterRound`, `ClusterStab`, `PerronCT`,
  `PrefixRoot`, `FKChain`: 14 lemmas), in `ChainCore` (`DerivedModel.deep_ratio`, `shift_ctOf`,
  `sign_at_prefix`) and `SelectExists.DerivedModel.stable_C_plus`. All 18 users of
  `fuKeller_gvec_mutation` take a `ClusterModel` argument and none is used by a reported theorem.
* Full `lake build` passes (8509 jobs, EXIT 0; no new warnings in `ChainCore`, `ChainFull`, `Comb/`).

## Axiom removal, route U0: M-A8 removal and documentation (2026-11-20)
Blueprint `docs/axiom-removal/BLUEPRINT.md` §5 (M-A8); journal `docs/axiom-removal/M-A8-journal.md`.
**The library has no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.** By user decision
nothing was deleted: the object layer and the two axiom files were moved with `git mv` to `lean/old/`,
outside the lakefile glob, so they are no longer built.
* Re-pointed leftovers (surviving code used axiom-free lemmas of the object layer): `coxPow_mul_coxPow`
  -> `coxPow_mul_coxPow'` (PrefixFrame, SelectPass, SelectExists, SelectMinus); `coxPow_natCast_eq` ->
  new `coxPow_natCast_eq'` (`Comb/TauShift.lean`; SelectPass, SelectExists); `srcPrefix_inv` ->
  `srcPrefix_inv'` (PrefixFrame, CoxConj, SlopeRef, FlipMoves); `rotKey`, `rotKey_injective`,
  `upper_of_key`, `upper_rot`, `source_rot`, `seedOf_relabel`, `exchange_of_relabel`,
  `companion_eq_sub` -> the `Comb/RerootA.lean` primes (CoxConj, PrefixFrame, FlipMoves, Arbor,
  ChainCore); `CoxConj.rotPerm := Tuple.sort (rotKey' j)`.
* Extracted to `lean/old/ObjectLevel.lean` (838 lines; checked to compile against the library and
  the object layer before the move): the 21 declarations whose statements mention a cluster model
  or its objects, none used: `SignStable.DerivedModel.signstable_of_cluster`;
  `SelectPass.DerivedModel.select_pass`, `select_unique`; `SelectExists.DerivedModel.{stable_C_plus,
  signstable_plus, select_exists, select_exists_lambda}`, `perronNO`;
  `SelectMinus.DerivedModel.{select_pass_minus, select_exists_minus}`, `select_unique_minus`,
  `perronNO_minus`; `PrefixFrame.DerivedModel.prefix_coord_nonneg`; `ChainCore.DerivedModel.{deep_ratio,
  prefix_sign, pF_liftP, sign_at_prefix, chain_sub, shift_ctOf, chain_sup, chain_minus}`. Lines:
  SignStable 144 -> 130, SelectPass 671 -> 625, SelectExists 438 -> 363, SelectMinus 737 -> 657,
  PrefixFrame 345 -> 251, ChainCore 1852 -> 1439.
* Imports: CoxConj `PrefixRoot` -> `Comb.RerootA` + `Transjective` (keeps its non-object closure);
  SignStable drops `ClusterCat`; SelectPass drops `ClusterIndex`, `PerronCT`; SelectExists
  `ClusterStab` -> `Comb.TauShift`; SelectMinus, ChainCore drop `PerronCT`; `QuiverMutation.lean`
  drops the 9 object-layer imports.
* Moved (`git mv`, 1915 lines): `ClusterCat`, `ClusterMut`, `ClusterIndex`, `ClusterRound`,
  `ClusterStab`, `PerronCT`, `PrefixRoot`, `FKChain` -> `lean/old/`, `Axioms/FuKeller` ->
  `lean/old/Axioms/`. Kept: `Derived.lean` (`DerivedModel`, in statements of internal lemmas),
  `Transjective.lean`, `FuKeller.lean` (`dvec`), `FieldRedundancy.lean`, `FK/*` (Phase I record:
  `FK.fuKeller_gvec_mutation_of_SC`).
* `Tests/Axioms.lean`: moved names replaced by the class-level ones (`select_pass_cls`, …,
  `dual_at_prefix`, `deep_ratio_cls`, `chain_*_cls`, `dvec_sign`, `perron_regClass`); the
  object-only lines dropped; headline theorems added (`speyerThomas`, `decideSimpleC_iff`,
  `tauShift_of_tclassSep`, `UserImpl.yes`/`no`/`no_best_class`, `AdjDescent.adj_descent_correct`,
  `FK.fuKeller_gvec_mutation_of_SC`); imports cover all 177 modules; new checks `#check_no_axioms`
  (no `axiom` constant in a `QuiverMutation.*` module, and the union of `collectAxioms` over all
  7396 of its constants is the standard three) and a source scan (no line under `QuiverMutation/`
  starts with `axiom`). Result: all 137 `#print axioms` lines standard (136 the three axioms,
  `B33_mutationAcyclic'` only `propext`, `Quot.sound`).
* Docstrings: no line under `QuiverMutation/` starts with "axiom" (Literature.lean rewrapped);
  stale axiom claims fixed in `Axioms/Literature`, `UserImpl/No`, `Derived`, `FieldRedundancy`,
  `FuKeller`, `NegPattern`, `FK/{Defs,Main,Transition}`, `Discharged` (title) and the module docs of
  SelectPass, SelectExists, SelectMinus, ChainCore.
* Docs: `AXIOMS.md` (zero axioms; the `lean/old/` table), `README.md`, BLUEPRINT status note, writeup
  status rows (Lemmas `tau-shift`, `dual`, Theorems B, `select`, `chain`), "What decidability rests on",
  the final-remarks bullet; PDF rebuilt (50 pp, no overfull boxes, as before).
* Full `lake build` passes (8500 jobs = 8509 - 9 moved modules, EXIT 0; warnings only fewer).
