# Lean formalization of "Deciding mutation-acyclicity of quivers via the Coxeter axis"

Formalization of `../writeup/acyclicity.tex`. **Since 2026-11-20 the library uses no axioms beyond
Lean's standard ones** (`propext`, `Classical.choice`, `Quot.sound`; `AXIOMS.md`). The former axioms
were proved, or removed together with the files that used them; those files are archived, not built,
in `lean/old/`.

## Build

```
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin:$PATH
lake build                          # the library
lake env lean Tests/Axioms.lean     # axioms used by the main theorems; no `axiom` left in QuiverMutation/
lake env lean Tests/Sanity.lean     # numerical checks of the conventions behind the axioms
```
Lean v4.30.0-rc2 and Mathlib `2f9133a`. `.lake/packages` was copied from
`~/math/GraphIsomorphismLog2` so that Mathlib does not need to be rebuilt.

## Main results

**2026-11-20: no axioms left (axiom-removal milestone M-A8).** The last two axioms,
`fuKeller_gvec_mutation` (Fu–Keller, Thm 6.3(e)) and `clusterModel_exists` (a cluster-category
model), are gone. Theorem B, Lemma `tau-shift`, the selection theorems and the chain theorem were
reproved at the level of classes, with no derived or cluster category (route U0,
`docs/axiom-removal/BLUEPRINT.md`, milestones M-A1–M-A7):
* Lemma D in sign form (Theorem F1, `Comb/DualSign.lean`);
* re-rooting by source rounds (F2, `Comb/RerootA.lean`, `Comb/Reroot.lean`);
* the trichotomy and `tau-shift` (`Comb/TauShift.lean`);
* the signs of `p` and `q` (`Comb/PerronSign.lean`, `Comb/ChainSign.lean`).

The cluster-category layer and the two axiom files were moved with `git mv` to `lean/old/`, outside
the lakefile glob, and the 21 object-level declarations that still mentioned a cluster model were
extracted into `lean/old/ObjectLevel.lean` (see `AXIOMS.md` for the list). A scan of every constant
of every `QuiverMutation.*` module finds only Lean's standard axioms. Every entry of the table below
therefore uses no axiom beyond Lean's standard ones; where it says so, the last column also records
what an entry used before.

**2026-11-20 (earlier): `speyerThomas` is no longer an axiom.** Speyer–Thomas, Theorem 1.4 is proved in
`QuiverMutation/ST/` (`speyerThomas'`, `ST/Main.lean`; plan and journals in `docs/st-formalization/`),
and `Axioms/Literature.lean` now defines `speyerThomas` from it. In the table below, every entry that
used to list `speyerThomas` now uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). The only remaining axioms were then `clusterModel_exists` and `fuKeller_gvec_mutation`,
used by Theorem B, the selection theorems and the chain theorem — not by any decidability theorem
(both removed since, see above).


| Lean | Writeup | Axioms used |
|---|---|---|
| `exchange_eq_cT_mul_mul_c`, `cvec_signCoherent` | Theorem 2.2(b) (`B^t = C_tᵀB⁰C_t`), sign-coherence | none |
| `Certificate.Valid.mutationAcyclic`, `Certificate.Valid.exists_seed` | Theorem A (soundness), direct form | none |
| `Certificate.check`, `check_sound`, `check_complete` | exact certificate check, §4 | none |
| `cert33_check` | Example §3.3: the checker accepts, kernel-checked | none |
| `B33_mutationAcyclic` | Example §3.3: conclusion | none |
| `decideMA`, `decideMA_iff`, `decideMA'_iff` | Theorem D (decidability; `decideMA'` searches a single-exponential box) | none |
| `decideC_correct`, `decideC_cost` | Theorem D with a step count (`DecideCost.lean`): the procedure of `mutation_acyclic_bounded.py`, instrumented with a step counter (unit-cost integer RAM, tick method), is correct and stops within `(n+β+2)^{13(n+3)⁶}` steps | none |
| `small_cert_axis` | `writeup/simple-decidability.tex`, Proposition 5.8: at an axis quiver every quiver of the class has a certificate with rows bounded by `XQU` (the bound X(Q,U), adjugate form) (`SimpleCert.lean`) | none |
| `decideSimple`, `decideSimple_iff` | `simple-decidability.tex`, Theorem 1.1 (correctness): BFS in the box `max(β,2)` plus a certificate search with the bound `Xall n β` built from `XQU` (`SimpleDecide.lean`; noncomputable, computability of the bound not formalized) | none |
| `decideSimpleC`, `decideSimpleC_iff`, `XQU_le`, `closed_le_XN` | the same procedure with a closed-form natural-number bound `XNall n β` (`SimpleComputable.lean`): `X(Q,U) ≤ 2ρK_c/(δ√(νK_g)) ≤ XN n β` at the axis point of `std_chamber`, using `std_height`, `K_le`, `K_ge`; `decideSimpleC` is computable | none |
| `mul_reflProd_simple`, `coxeter_preserves` | Lemma `coxeter` (b), (a) | none |
| `companion_mul_coxeter` | `Φ = s_1⋯s_n = -U₀⁻¹U₀ᵀ` (§2.2) | none |
| `sum_sq_le_trace` | Lemma `trace` (§6.1) | none |
| `Kac.realRoot_sign`, `realRoot_nonneg_or_nonpos` | Kac's theorem: real roots are positive or negative (was an axiom) | none |
| `theoremA` | Theorem A, algorithmic form | none |
| `tu_arrow` | Theorem M (arrow version, which is all the algorithms use) | none |
| `DerivedModel.slicechamber`, `intermediate_section`, `intermediate_cross` | Corollaries `slicechamber`, `intermediate` | model fields only |
| `DerivedModel.prop_descent`, `prop_descent_terminal` | Proposition `descent` | none (no Dyer, no Kac) |
| `theoremB'` | Theorem B (erratum E3 form) | none (until 2026-11-20: `clusterModel_exists`, through `tauShift`) |
| `TF.theoremBp` | Theorem B′ (axis walk; stopping rule not formalized), without a derived model (`TheoremBpT.lean`) | none |
| `arrow_ineq` | `docs/combinatorial-M/PROOF.md` Theorem 1: `r_k < r_l < ρ² r_k` on every arrow (`ArrowIneq.lean`) | none |
| `secFrame_exists`, `SecFrame.sliceChamber` | PROOF.md Lemma 3.2: every section has a frame `w ∈ W` (dual basis), with the Euler matrix of a reflected quiver mutation equivalent to `Q₀` (`GenSection.lean`) | none |
| `axis_chamber` | PROOF.md Theorem 2: for generic `u`, the chamber of `φ_u` is the slice chamber of `{u(X) < u}` | none |
| `slice_pset'`, `posSys_phiU'`, `pq_ne_zero`, `perron_regular'` | Proposition `slice` / Lemma `axis`(b) without Kac's theorem; Corollary 2.3; `p < 0 < q` off `±T` (replaces de la Peña–Takane) (`GenPSet.lean`) | none |
| `tauShift` | Lemma `tau-shift` (proved; formerly a claim axiom), by re-rooting at source rounds (`tauShift_of_tclassSep`, `Comb/TauShift.lean`) | none (until 2026-11-20: `clusterModel_exists`) |
| `decideME`, `decideME_iff` | Theorem D, equivalence: mutation equivalence is decidable when one quiver is mutation-acyclic, without Caldero–Keller (`RelCert.lean`: `relSeed`, `slopeRef_within`) | none |
| `smallSeed`, `wild_small`, `smallSeed_finite` | Theorem D's certificate bound (Lemma `caps` by a different route; was an axiom) | none (wild case via the combinatorial standard chamber, `StdChamber.lean`; finite type via `weights_le_two_of_psd`; the case split uses the theorem `isWild_of_not_psd`, `WildPSD.lean`) |
| `spectralData_nonempty`, `spectral_dominant` | (H5): simple, strictly dominant `ρ > 1` with positive eigenvectors (were axioms; Ringel 1994 + A'Campo, `SpectralExists.lean`) | none |
| `perron_frobenius` | Perron–Frobenius for primitive nonnegative real matrices | none |
| `Grip.primitive`, `Grip.nonneg_M` | Ringel's Propositions 2–3: `Φ⁻¹` is nonnegative and primitive in the grip basis | none |
| `exists_grip`, `makeSource`, `wild_deg3` | Ringel's Lemma 1 / Proposition 1 (grips after changes of orientation) | none |
| `specOut_bipartite` | A'Campo: the bipartite case | none |
| `gstar` | Lemma `gstar` (explicit), without a derived model | none |
| `gset` | Lemma `gset` (which exponents certify) | none |
| `seedOrder_swap` | Lemma `swap` | none |
| `Depth.fold`, `Depth.rays`, `Depth.depth_bound`, `Depth.dp_le_ht` | Lemmas `fold`, `rays`, Theorem `depth` | none |
| `TF.theoremBp_reject` | Lemma `reject` | none |
| `TF.anyclass` | Proposition `anyclass`, relative to a seed order, without a derived model (`PortsT.lean`) | none |
| `thmP`, `neville_fn` | Theorem P (corollary form: seed orders lie in `Λ(B^t)`); `neville_fn` proved by Seven's chordless-cycle argument with signs (`cntA_chordless`) | none |
| `lambda_nonempty`, `InLambda.swap` | Corollary `Lambda` (1), (2) | none |
| `isTransport_of_inLambda'`, `DerivedModel.anyclass_lambda` | Proposition `anyclass` for every order of `Λ(B)` | none (formerly `speyerThomas`) |
| `corR2` | Corollary `R2` (one-class NO rule, without Theorem M) | none (formerly `speyerThomas`) |
| `lowerbound`, `lowerbound_solver`, `triK_mutationAcyclic` | Proposition `lowerbound`: on the triangle `(k+2, 2, k)` the descent takes at least `k/2` steps | none |
| `perron_rule`, `perron_unique`, `IsPerronVec.rotO` | Lemmas `zflip`, `perronrule` (§8) | none |
| `windingorder_sound`, `windingorder_complete` | Proposition `windingorder`, step (3) | none |
| `TF.lemR1`, `TF.generic_of_obtuse`, `TF.depth_order` | Lemma `R1` (obtuse ends are slice chambers), the depth order, without a derived model (`PortsT.lean`) | none |
| `gmat_transpose_mul_cmat`, `dualBasis_spec` | [NZ, Thm 1.2] `G_tᵀC_t = I`; the `χ₀`-dual basis of the `c`-vectors | none |
| `select_pass'`, `select_unique'`, `select_pass_minus'`, `select_unique_minus'` | Theorem `select`: a passing class has a one-signed Perron vector; at most one class passes | none (until 2026-11-20: `fuKeller_gvec_mutation`, `clusterModel_exists`, through Lemma D) |
| `select_exists'`, `perronNO'` | Theorem `select` (existence) and Corollary `perronNO` (the Perron-rule NO rules are sound) | none, no Theorem M (until 2026-11-20: `clusterModel_exists`) |
| `chain`, `initSeg_card_le`, `chain_minus_cls` | Theorem `chain`: the classes with `G(o) ≠ ∅` are `O⁺ ⊕ cut(J)` for the initial segments `J` of `(V_tr, r)`; at most `n + 1`; `O⁻ = O⁺ ⊕ cut(V_tr)` | none (until 2026-11-20: `clusterModel_exists`, `fuKeller_gvec_mutation`) |
| `slopeRef_exists` | every connected wild acyclic quiver is mutation equivalent to a slope reference (`u(P_a)` sorted, in one `ρ²`-window) | none |
| `leftEnd`, `dual_at_prefix` | [NZ, Prop 1.4] at a source (`C`-matrices under a change of initial seed); Lemma D (sign form) at the partial-round roots `srcPrefix j`, class level (`Comb/Reroot.lean`; replaces `DerivedModel.lemmaD_prefix`, archived) | none |

`PROGRESS.md` lists every numbered result of the writeup with its Lean name and status.

## Files

* `Basic.lean`: exchange matrices, mutation (an involution), relabelling, acyclic, mutation-acyclic.
* `Seeds.lean`: extended exchange matrices `(B; C)`, `seedOf B⁰ ks`, `c`-vectors.
* `Roots.lean`: companions `U(B, σ)`, `cartan`, reflections, real roots (`IsRealRoot`), `coxeter`.
* `Axioms/Literature.lean`, `Axioms/FiniteType.lean`, `Derived.lean`, `Spectral.lean`, `Dominance.lean`, `ProperOrders.lean`, `ReflClass.lean`: where the former axioms were stated (see `AXIOMS.md`); they now hold theorems or definitions only.
* `NZ.lean`: sign-coherence and `B^t = C_tᵀ B⁰ C_t` (Nakanishi–Zelevinsky induction).
* `Certificate.lean`: certificates and Theorem A (direct form).
* `Checker.lean`: the Boolean checker, root descent, soundness and completeness.
* `Decide.lean`: the decision procedure (bounded certificate search) and Theorem D.
* `Examples.lean`: the §3.3 certificate.
* `Coxeter.lean`: Lemma `coxeter`.
* `Trace.lean`: Lemma `trace`.
* `LowerBound.lean`: Proposition `lowerbound` (explicit eigenvectors in `ℚ(√2)`, combinatorial descent analysis).
* `GMat.lean`: `G`-matrices (NZ recursion), [NZ, Thm 1.2], the dual basis of the `c`-vectors.
* `FuKeller.lean`: `g`-vectors and the dual basis of the `c`-vectors.
* `TauShift.lean`: Lemma `tau-shift` (`tauShift`, from the class-level `tauShift_of_tclassSep`).
* `Comb/`: the class-level theory of axiom-removal route U0: `Weyl.lean` (inversion sets of `Φ^{±1}`), `DualSign.lean` (Lemma D in sign form, Theorem F1), `RerootA.lean`, `Reroot.lean` (re-rooting by source rounds, F2; `dual_at_prefix`), `TauShift.lean` (trichotomy, dynamics, stabilization, `tau-shift`), `PerronSign.lean`, `ChainSign.lean` (signs of `p`, `q` on `d`-vectors).
* `DualRoots.lean` (the dual basis of the `c`-vectors consists of real roots), `AxisFacts.lean`/`AxisFactsProof.lean` (proved facts passed to earlier files), `TheoremBT2.lean` (Theorem B without a derived model), `FieldRedundancy.lean` (two `DerivedModel` fields follow from the others).
* `ClusterAlg.lean`, `ClusterDegree.lean`: the concrete cluster algebra with principal coefficients, `g`-vectors [FZ IV, Def 7.10], their uniqueness at the initial seed, and the degree computation (`g`-vectors along sign-coherent paths are the columns of `gmat`). `NegPattern.lean`: the pattern of `-B⁰`. `FK/`: Fu–Keller Thm 6.3(e) from sign-coherence (`FK.fuKeller_gvec_mutation_of_SC`, conditional on `SCBoth B⁰`).
* `SelectExists.lean`: Theorem `select` (existence, via re-rooting by sink rounds) and Corollary `perronNO`.
* `SelectPass.lean`: Lemma `seedframe` (⇐), Theorem `select` (passing ⇒ one-signed, uniqueness).
* `PerronFlip.lean`: Lemmas `zflip` and `perronrule` (Perron vectors under flips, the Perron rule).
* `WindingOrder.lean`: Proposition `windingorder`, step (3).
* `R1.lean`: Lemma `R1` (obtuse ends force genericity and are slice chambers).
* `Wiggle.lean`: chordless cycles, winding numbers, `Λ(B)`; [FN, Thm 2.14] (`fn_wiggle`: equal winding numbers ⇒ related by rotations and unjoined exchanges), proved.
* `IgusaSchiffler.lean`: Igusa–Schiffler for a nondegenerate Cartan matrix (linear algebra) and the nondegenerate enlargement `bigQ`; with `SeedOrder.lean` (`seedGram`) this replaces the former axiom `igusaSchiffler`.
* `SevenCycles.lean`: `neville_fn` (formerly an axiom): seed orders lie in `Λ(B^t)`, by Seven's argument on chordless cycles.
* `ProperOrders.lean`: §7 — Theorem P, Corollary `Lambda`, Proposition `anyclass` for all of `Λ(B)`, Corollary `R2`.
* `SelectMinus.lean`: Theorem `select` and Corollary `perronNO` for `λ₋`.
* `WildPSD.lean`: an indefinite Cartan form gives a Coxeter eigenvalue `> 1` (`isWild_of_not_psd`).
* `LeftEnd.lean`: [NZ, Prop 1.4] at a source: `C^{μ_k B}_{ks} = (J_k + [−εB]_+^{k•}) C^B_{k::ks}`.
* `PrefixFrame.lean`: Gram matrices, frames and chambers of the prefix slices.
* `ChainCore.lean`: Theorem `chain` relative to a slope reference (`chain_sub_cls`, `chain_sup_cls`, `deep_ratio_cls`, `chain_minus_cls`, `initSeg_card_le`).
* `SlopeRef.lean`: slope references exist (`slopeRef_exists`).
* `ChainFull.lean`: intrinsic `G(o) ≠ ∅` and Theorem `chain` (`chain`).

**Archived, not built (`lean/old/`, 2026-11-20).** Moved there with `git mv`: the cluster-category
layer and the last two axioms, `ClusterCat.lean` (cluster category, `IndexData`, `ClusterModel`,
`clusterModel_exists`), `ClusterMut.lean`, `ClusterIndex.lean` (Lemma D in object form),
`ClusterRound.lean`, `ClusterStab.lean`, `PerronCT.lean`, `PrefixRoot.lean` (`lemmaD_prefix`),
`FKChain.lean`, `Axioms/FuKeller.lean` (`fuKeller_gvec_mutation`). New there: `ObjectLevel.lean` (the 21
declarations with a cluster model taken out of `SignStable`, `SelectPass`, `SelectExists`,
`SelectMinus`, `PrefixFrame` and `ChainCore`). None had a user left; `AXIOMS.md` says what replaced
each file.

## Representation

Everything is concrete: `Mat n = Matrix (Fin n) (Fin n) ℤ`. A quiver is a skew-symmetric `B` with
`B i j > 0` arrows `i → j`. The positive part is `pos x = max x 0`. A seed is the pair `(B, C)`
reached from `(B⁰, I)` by mutating the extended matrix. Real roots of `B⁰` form the smallest set
that contains the `e_i` and is closed under the simple reflections `s_i(x) = x - (e_i, x) e_i` of
`cartan B⁰` (`2` on the diagonal, `-|b_ij|` off it).

A *certificate* for `B` is `(B⁰, r, σ)`: an upper labelled acyclic `B⁰` and vectors `r 0, …, r (n-1)`,
listed positives first, with `r a` attached to vertex `σ a` of `B`. It is valid if the `r a`
satisfy the Speyer–Thomas conditions for `B⁰` and `B(σ a, σ b) = r aᵀ B⁰ r b`. The writeup's
`(σ, Γ, m, C)` converts to this form: `B⁰` is `Q_Γ` relabelled topologically, and the `r a` are the
rows of `C` in that labelling, with the global sign chosen so that positive rows come first (see
`Examples.lean`).

## Opt-in heavy library

`lean/QuiverMutationHeavy/` holds very expensive kernel-checked certificates (Fomin–Neville Prop 16.12 for the
elliptic types E₆, E₇, E₈^(1,1); about 10 CPU-hours). It is a separate, non-default `lean_lib`, so `lake build` does
not build it. Build it explicitly with `lake build QuiverMutationHeavy` (axiom check: `QuiverMutationHeavy/CheckAxioms.lean`).
