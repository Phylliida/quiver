# Axioms

**Since 2026-11-20 the library has no axioms beyond Lean's three standard ones** (`propext`,
`Classical.choice`, `Quot.sound`). `lean/QuiverMutation/` contains no `axiom` declaration, and a scan
of every constant of every `QuiverMutation.*` module finds no other axiom (milestone M-A8,
`docs/axiom-removal/M-A8-journal.md`). `#print axioms` on any theorem lists the axioms it uses; see
`Tests/Axioms.lean`, which also checks that no `axiom` declaration is left.

The last two axioms were `fuKeller_gvec_mutation` (Fu–Keller, Thm 6.3(e)) and `clusterModel_exists`
(a model of the cluster category). Axiom-removal route U0 (`docs/axiom-removal/BLUEPRINT.md`,
milestones M-A1–M-A8) removed them. Every theorem that used them was reproved at the level of
classes, with no derived or cluster category:
* Lemma D in sign form (Theorem F1, `Comb/DualSign.lean`), from Speyer–Thomas;
* re-rooting by source rounds (Theorem F2, `Comb/RerootA.lean`, `Comb/Reroot.lean`);
* the trichotomy transjective/regular and Lemma `tau-shift` (`Comb/TauShift.lean`);
* the signs of `p` and `q` (`Comb/PerronSign.lean`, `Comb/ChainSign.lean`);
* the `*_cls` versions in `SelectPass`, `SelectExists`, `SelectMinus` and `ChainCore`.

**Archive `lean/old/`.** The files of the two axioms and the object layer above them were not
deleted. By user decision they were moved there with `git mv`, outside the lakefile glob
`.andSubmodules QuiverMutation`, so they are no longer built:

| File in `lean/old/` | Content | Replaced by |
|---|---|---|
| `Axioms/FuKeller.lean` | `axiom fuKeller_gvec_mutation`, `gMut` | not needed. The conditional theorem `FK.fuKeller_gvec_mutation_of_SC` (`FK/Main.lean`, same statement under sign-coherence `SCBoth B⁰`) stays as the record of Phase I |
| `ClusterCat.lean` | the cluster category (lifts, `Ext¹_C`, cluster-tilting objects), `IndexData`, `ClusterModel`, `axiom clusterModel_exists` | not needed |
| `ClusterMut.lean` | mutation of cluster-tilting objects (`mutCT`), `τ_C` on them | `d`-vectors `dvec` and their dynamics (`Comb/TauShift.lean`) |
| `FKChain.lean` | the backward `g`-vector chain `backFrom_neg_round` (FK axiom), input of Lemma D in object form | not needed (Lemma D in sign form is proved directly) |
| `ClusterIndex.lean` | Lemma D in object form (`ClusterModel.lemmaD`, `lemmaD_of_index`; FK axiom) | Theorem F1, `dvec_sign` (`Comb/DualSign.lean`) |
| `ClusterRound.lean` | the source round on cluster-tilting objects (`ctOf_srcRound`: `H[1] ↦ τH[1]`), `srcPrefix_inv` | `dvec_srcRound_append` (`Comb/Reroot.lean`), `srcPrefix_inv'` (`Comb/RerootA.lean`) |
| `ClusterStab.lean` | stabilization of `Φ^m C`, `tauShift_of_cluster` | `stable_C'`, `tauShift_of_tclassSep` (`Comb/TauShift.lean`) |
| `PerronCT.lean` | `p < 0 < q` on regular cluster-tilting summands | `perron_regClass`, `pF_dvec_pos_or` (`Comb/PerronSign.lean`) |
| `PrefixRoot.lean` | Lemma D at the partial-round roots (`lemmaD_prefix`, `liftP`, `Dmat`), rotation keys | `dual_at_prefix`, `liftD` (`Comb/Reroot.lean`); `rotKey'`, `upper_rot'`, … (`Comb/RerootA.lean`) |
| `ObjectLevel.lean` (new file, not a move) | the 21 declarations whose statements mention a cluster model, taken out of `SignStable`, `SelectPass`, `SelectExists`, `SelectMinus`, `PrefixFrame`, `ChainCore` (e.g. `DerivedModel.select_pass`, `perronNO`, `deep_ratio`, `chain_sub`) | the `*_cls` theorems, `pF_liftD`, `dvec_shift` |

None of these had a user left in the library. `Derived.lean` (`DerivedModel`, which appears in
internal lemmas), `Transjective.lean`, `FuKeller.lean` (`dvec`), `FieldRedundancy.lean` and `FK/*`
stay in the library. To rebuild the archive, move its files back into `lean/QuiverMutation/`.

The rest of this file is the history of the former axioms, kept for reference. Each was a statement
about concrete integer matrices (no opaque types) and is compared with its source below.

## Literature (`QuiverMutation/Axioms/Literature.lean`)

| Axiom | Source | Used by |
|---|---|---|
| ~~`speyerThomas`~~ (**now a theorem**, 2026-11-20: `speyerThomas'` in `ST/Main.lean`, standard axioms only) | Speyer–Thomas, *Acyclic cluster algebras revisited*, Thm 1.4 (arXiv:1203.0277, theorem `characterize`), as an iff | soundness (`if` half), sign-coherence and completeness (`only if` half) |
| ~~`igusaSchiffler`~~ | Igusa–Schiffler, *Exceptional sequences and clusters*, Thm 4.1: reflection factorizations of the Coxeter element come from exceptional sequences | **now a theorem for `c`-vectors** (2026-11-13), which is the only case used: `seedGram` (`SeedOrder.lean`). For a nondegenerate Cartan matrix, `igusaSchiffler_nondeg` (`IgusaSchiffler.lean`, no axioms): with `V = (v_1 ⋯ v_n)` and `G = VᵀSV`, `Φ V = V c_G`; `W = VᵀU₀V` and the upper part `T` of `G` both satisfy `X c_G = -Xᵀ`, so the skew `W - T` is killed by `c_G - 1 = -T⁻¹G`, which is invertible since `Φ - 1 = VK` and `det(Φ - 1) = ±det S`. In general a seed of `B⁰` is a block of a seed of `bigQ B⁰ w = [[B⁰, wI], [-wI, 0]]` (mutate at old vertices only; `bigQ_seed`), whose Cartan matrix is nondegenerate for `w > 4Σ\|S_ab\|` (`cartan_bigQ_det_ne`), and the order is induced |
| ~~`bdsw_generate`~~ | Baumeister–Dyer–Stump–Wegener (Hurwitz transitivity) | **removed**: only its consequence for `c`-vectors is used, now the theorem `cvec_generate` (induction along mutations: each new `c`-vector is `c_j`, `s_{c_k}(c_j)` or `-c_k`) |
| ~~`dyer_rank2`~~ | Dyer, rank-two reflection subgroups | **no longer needed**: `nostuck` (case `(γ,γ') ≥ 3`) now uses the finiteness of inversion sets (`posSys_inv_finite`) and the roots `(s_γ s_γ')^k γ` |
| ~~`dyer_simple_system`~~ | Dyer Thm 4.4 (case `W' = W`) | **now a theorem** (for bases, which is the case used): Kac's theorem applied to the Gram matrix `PᵀSP` of `Γ` |
| ~~`calderoKeller`~~ | Caldero–Keller, *From triangulated categories to cluster algebras II*, Thm 4: mutation-equivalent acyclic quivers are reflection equivalent | **removed** (2026-11-14), and **now a theorem** (2026-12-07): `CK.calderoKeller : ∀ n, CalderoKeller n` (`CK/Full.lean`, from `CKFin.calderoKeller_psd` and `CKWild.calderoKeller_wild`, standard axioms only); `CK.cor_class'` is Corollary `class` without hypothesis. Theorem D (`decideME_iff`) never needed it |
| ~~`realRoot_nonneg_or_nonpos`~~ | Kac; Humphreys §5.4 | **now a theorem** (`Kac.lean`, Humphreys's length argument in the matrix group) |
| ~~`fuKeller_gvec_mutation`~~ (**removed** 2026-11-20; **now an unconditional theorem** 2026-12-08: `SignCoh.fuKeller_gvec_mutation` (`SignCoh/Conseq.lean`), from sign-coherence for all skew B0, `SignCoh.rootSC_of_isSkew`; file archived as `lean/old/Axioms/FuKeller.lean`) | Fu–Keller, *On cluster algebras with coefficients and 2-Calabi–Yau categories*, Trans. AMS 362 (2010), arXiv:0710.3152, **Thm 6.3(e)**, valid for the cluster algebra with principal coefficients of every acyclic `B` by their §6.6 (source: `docs/papers/fu-keller-0710.3152/FuKellerClusterCoeff.tex`, theorem `thm3`, l. 2166–2236, and l. 2640–2690): if `g`, `g'` are the `g`-vectors of one cluster variable w.r.t. clusters `t`, `t' = μ_l t`, then `g'_l = -g_l`, `g'_j = g_j + [b_jl]_+ g_l - b_jl min(g_l, 0)` (`b` the exchange matrix at `t`). Stated about the concrete cluster algebra of `ClusterAlg.lean` (ambient field `ℚ(x, y)`, exchange relation of [FK, §2.1], `g`-vectors by [FZ IV, Def. 7.10] verbatim: `z = R(ŷ_t) ∏ x_{i;t}^{a_i}`, `R` a ratio of polynomials not divisible by any variable). Since `g_t(z)` is well defined for every cluster variable and every `t` [FZ IV, §7, Prop. 7.8], the equation `g_{t'}(z) = φ(g_t(z))` is stated as: if `g` is a `g`-vector of `z` w.r.t. `t`, then `φ(g)` is one w.r.t. `t'` | formerly Lemma D in object form (`ClusterModel.lemmaD`, via `backFrom_neg_round`); no user left after M-A7, since Lemma D in sign form is a theorem (`Comb/DualSign.lean`) |

## Derived category and spectral data (`Derived.lean`, `Spectral.lean`)

| Axiom | Source | Used by |
|---|---|---|
| ~~`derivedModel_nonempty`~~ | (H1)–(H4): `D^b(mod kQ₀)` for an upper labelled connected wild acyclic `Q₀` (Happel, Ringel, Bondal, Crawley-Boevey, Kac, de la Peña–Takane, slice hearts) | **removed** (2026-11-14). Every theorem that used it is now proved from `speyerThomas` alone (or without axioms) by the combinatorial argument of `docs/combinatorial-M/PROOF.md`: the arrow inequality (`ArrowIneq.lean`), frames of all sections and Theorem 2 (`GenSection.lean`: mesh identity, moves, `secFrame_exists`, `axis_chamber`, `SecFrame.sliceChamber`), positive systems of slice chambers (`GenPSet.lean`: `slice_pset'`, `posSys_phiU'`, Corollary 2.3 `pq_ne_zero`, and `perron_regular'`, which replaces de la Peña–Takane), and ports of the walk, the descent and Theorem B′ (`WalkT.lean`, `DescentT.lean`, `TheoremBpT.lean`). `DerivedModel` itself remained as part of `ClusterModel` (`clusterModel_exists`, removed 2026-11-20); it is still the type of the internal lemmas stated for an arbitrary model |
| ~~`spectralData_nonempty`~~ | (H5): `ρ > 1` is a simple root of the Coxeter polynomial of maximal modulus, with positive eigenvectors | **now a theorem** (`SpectralExists.lean`, 2026-11-13), no axioms beyond Lean's: Ringel, *The spectral radius of the Coxeter transformations for a generalized Cartan matrix*, Math. Ann. 300 (1994), and A'Campo's bipartite argument. Perron–Frobenius for primitive matrices (`PerronFrobenius.lean`); Ringel's cone and primitivity for a grip (`RingelCone.lean`); grips exist after admissible changes of orientation, starting from a vertex of degree `≥ 3` (`WildDeg.lean`, `MakeSource.lean`, `GripExists.lean`); otherwise the quiver is an arborescence, hence bipartite after moves, and `Φ + Φ⁻¹ + 2 = T²` (`Arbor.lean`, `BipartiteSpec.lean`); moves preserve the Coxeter polynomial and positive eigenvectors (`FlipMoves.lean`); `y⁺` from the opposite quiver |

## Limits of preinjective classes (`Dominance.lean`)

| Axiom | Source | Used by |
|---|---|---|
| ~~`preinj_limit`~~ | limits `ρ^{-k} Φ^k [I_i] → c y⁺` of preinjective classes (Lenzing–de la Peña survey, citing Dlab–Ringel and de la Peña–Takane) | **removed** (2026-11-13): strict dominance (`spectral_dominant`) is now part of the Perron–Frobenius output of the proof of `spectralData_nonempty` |

## Indefinite Cartan forms are wild (`Axioms/FiniteType.lean`, now axiom-free)

| Axiom | Source | Used by |
|---|---|---|
| ~~`isWild_of_not_psd`~~ | indefinite Cartan form ⇒ Coxeter eigenvalue of modulus `> 1` (Ringel, Math. Ann. 300 (1994) / Howlett, Bull. LMS 14 (1982)) | **now a theorem** (`WildPSD.lean`, 2026-11-12), elementary: `t ↦ tU + Uᵀ` is a `Z`-matrix; it is not positive just above `t = 1` (a minimizer of the Cartan form on the simplex is a certificate) and positive for large `t`; at the supremum of the non-positive set it is singular (monotonicity of positive `Z`-matrices). Connectivity is not needed. Used in `smallSeed_connected` |
| ~~`finiteType_weights`~~ | FZ, BR, FST classification (weights `≤ 2` in finite-type and affine mutation classes) | **now the theorem `weights_le_two_of_psd`**: at a seed order `|b^t_xy| = |(c_x, c_y)|` with `c`-vectors real roots, and `(c_x ± c_y, c_x ± c_y) = 4 ± 2(c_x, c_y) ≥ 0` for a semidefinite form |

## Proper cyclic orders (`ProperOrders.lean`, `Wiggle.lean`)

The statement (formerly an axiom) uses the project's own definitions: `IsChordlessCycle` (a cycle `w : Fin ℓ → Fin n`,
`ℓ ≥ 3`, injective, consecutive vertices joined, no other pair joined), `wind` (winding number of the
closure of a linear order, `#{forward arrows going down} - #{backward arrows going up}`, as in
writeup §7 and [FN, §2]) and `InLambda` (every chordless cycle winds `1` if oriented along its
traversal, `-1` if oriented against it, `0` otherwise).

| Axiom | Source | Used by |
|---|---|---|
| ~~`neville_fn`~~ | for a seed `t` of an upper labelled acyclic `Q₀`, some linear order `o` makes `(χ₀(c^t_{o(a)}, c^t_{o(b)}))_{a,b}` unitriangular (= `U(B^t, o)`) and lies in `Λ(B^t)` (Neville, arXiv:2409.17832, Thm 1.1 with Fomin–Neville, arXiv:2406.03604, Cor 14.10) | **now a theorem** (`SevenCycles.lean`, 2026-11-13), from `seedOrder` only (`speyerThomas`, `igusaSchiffler`). In a seed order, `a_vw = c_vᵀ A₀ c_w` (Seven's companion) is `-b_vw` if `v` precedes `w` and `b_vw` otherwise, so the winding number of a chordless cycle is the signed count of its edges with `a > 0`. Seven's argument (*Cluster algebras and symmetric matrices*, Proc. AMS 143 (2015), arXiv:1201.4270, Lemmas 3.2–3.3), with signs kept: mutating at a vertex with an arrow in and an arrow out along the cycle shortens it and keeps the count (`reduce_core`, `reduce_last`); mutating at a source keeps it (`source_core`, `source_last`); triangles via the red/green rule (from `StOk`) and `|a'| = |b'|` after one mutation (`triangle_core`, `cnt_triangle`). Neville's total properness and [FN, Cor 14.10] are not needed |
| ~~`fn_wiggle`~~ | [FN, Thm 2.14] with chordless cycles generating `H₁` | **now a theorem** (`Wiggle.lean`, no axioms): the winding cochains of the two orders differ by a coboundary (`closed_walk_zero` splits closed walks at repeated vertices and chords, `exists_potential` integrates along paths); rotating a first vertex of maximal potential lowers the total potential (`moves_of_pot`); bubble sort finishes (`swaps_of_sameOr`) |

## Cluster categories (`ClusterCat.lean`, archived in `lean/old/`): audit of the former axiom `clusterModel_exists`

**Removed 2026-11-20** (milestone M-A8): it had no user left after M-A7. The audit below is kept as a
record.

`clusterModel_exists` asserts, for an upper labelled connected wild acyclic `Q₀`, a model `D` of
`D^b(mod kQ₀)` (`DerivedModel`) with a `ClusterModel D`; the claim is about the actual derived and
cluster categories. Objects of the cluster category `C = D^b/τ⁻¹[1]` are lifts to `mod H ∨ H[1]`
(`IsFD`; [BMRRT, Prop 1.6]); `Ext¹_C` is `extC X Y = dim Hom(X, Y[1]) + dim Hom(Y, X[1])` on lifts
([BMRRT, Prop 1.7]: (c) for modules; for `P[1]` from the definition `Ext¹_C = ⊕ Ext¹_D(F^i X, Y)` and
Prop 1.5); cluster-tilting objects are `IsCT` (`n` pairwise `Ext¹_C`-orthogonal indecomposables,
[BMRRT, Thm 3.3]). Papers on hand: `docs/papers/` (git-ignored; `README.md` + `fetch.sh`):
[BMRRT] arXiv:math/0402054 (numbering of the arXiv source), [CB92] W. Crawley-Boevey, *Lectures on
representations of quivers* (Oxford 1992), [FK], [DK], [Palu], [FZ IV].

**What the reported theorems use** (computed from the proof terms, scratchpad `fields.lean`): the
fields below. Thirteen former
fields (`kac`, `dlPT_±`, `kronecker`, `cone`, `slice`, `arrow_hom`, `mod_decomp`, `hom_tau`,
`hom_path`, `hom_preinj_preproj`, `hom_reg_preproj`, `hom_preinj_reg`) are no longer part of the axiom: they
form the class `DerivedModel.Extra`, assumed only by internal lemmas of the older derived-category
proofs. `hom_self` and `ClusterModel.tauC_surj` are deleted, `ClusterModel.cls_inj` and Lemma D are
theorems.

| Field | Statement | Source | Status |
|---|---|---|---|
| `cls_sh` | `[X[1]] = -[X]` in `K₀(D) = ℤⁿ` | definition of `K₀` of a triangulated category (triangle `X → 0 → X[1] → X[1]`); `K₀(D^b(H)) = K₀(H)` [Happel, LMS LN 119, III.1.2] | standard; source not on hand |
| `cls_tau` | `[τX] = Φ[X]` | [CB92, §6 "Coxeter transformation" (1), (2)]: `c(dim P(i)) = -dim I(i)`, `dim τX = c(dim X)` for `X` indecomposable non-projective; `τP = I[-1]` in `D^b(H)` [BMRRT, §1]; `Φ = c` (`companion_mul_coxeter`, proved); shifts by `sh_tau`, `cls_sh` | on hand (composite of quoted statements) |
| `cls_P` | `[P_i] = projClass i` (`χ([P_i], x) = x_i`) | [CB92, §6 "Indecomposable projectives" (3)]: `⟨dim P(i), α⟩ = α_i` | on hand, verbatim |
| `sh_tau` | `τ(X[1]) = (τX)[1]` | `τ = ν[-1]` is a triangle functor [Happel, LMS LN 119, I.4.6] | standard; source not on hand |
| `hom_sh` | `dim Hom(X[1], Y[1]) = dim Hom(X, Y)` | `[1]` is an automorphism | definitional |
| `serre` | `dim Hom(X, Y[1]) = dim Hom(Y, τX)` | "`D Ext¹_D(A, B) ≅ Hom_D(B, τA)`, valid in `D^b(H)`" [BMRRT, §1, before Prop 1.4] | on hand, verbatim |
| `mod_unique` | `M[r] ≅ N[s]` for modules ⇒ `r = s` | a stalk complex has cohomology in one degree | definitional |
| `hom_mod_vanish` | `Hom(M, N[r]) = 0` for modules, `r ∉ {0, 1}` | `Hom_D(M, N[r]) = Ext^r_H(M, N)`, zero for `r < 0` and, `H` hereditary, for `r ≥ 2` | standard; source not on hand |
| `euler` | `χ₀(dim M, dim N) = dim Hom(M, N) - dim Ext¹(M, N)` | [CB92, §1, Definitions (2), (3)] (Euler form `Σ α_iβ_i - Σ_{arrows} α_s β_t`; our `companion B⁰` with `b⁰_ab` arrows `a → b`) | on hand, verbatim |
| `P_mod`, `cls_mod_nonneg` | projectives are modules; dimension vectors are `≥ 0` | — | definitional |
| `mod_rigid_inj` | modules without self-extensions are determined by their class | "There is at most one module without self-extensions of dimension `α` (up to isomorphism)" [CB92, §3, Consequence (3)] | on hand, verbatim (new 2026-11-14; replaces the composite field `cls_inj`) |
| `T_mod`, `T_shmod` | `τ^m P_i` is a module for `m ≤ 0`; `(τ^m P_i)[1]` is a module for `m ≥ 1` | for `Q₀` connected and not Dynkin the preprojective and preinjective modules `τ^{-m}P_i`, `τ^m I_i` are nonzero for all `m ≥ 0` [Ringel, LNM 1099, 2.4], and `τP_i = I_i[-1]` [BMRRT, §1]. (In [CB92, §6–7]: the bijection of `τ⁻` between non-injective and non-projective indecomposables, Lemma 3; nonvanishing proved there for Euclidean `Q₀` only) | standard; general (wild) source not on hand |
| `T_cls_inj` | distinct `τ^x P_i` have distinct classes | **redundant**: follows from `cls_tau`, `cls_P` and `tclass_inj` (`T_cls_inj_of_classes`, `FieldRedundancy.lean`, no axioms) | proved redundant |
| `T_ne_sh` | `τ^x P_i ≠ (τ^y P_j)[1]` | **redundant**: `p > 0` on all `Φ^m[P_i]` (`T_ne_sh_of_classes`) | proved redundant |
| ~~`hom_path`~~ | `Hom(τ^x P_i, τ^y P_j) ≠ 0` ⇒ path `x ⇝ y` in `ℤQ₀ᵒᵖ` | [Happel, LMS LN 119, I.5.5], [Ringel, LNM 1099, 2.4] | **moved to `Extra`** (2026-11-14): only the Hom version of Theorem M used it; Theorem M is formalized in its arrow version `tu_arrow` (no axioms), which is all the algorithms use |
| `complement` | an almost complete cluster-tilting object has exactly two complements | [BMRRT, Thm 5.1] ("can be completed to a basic tilting object in `C` in exactly two different ways"); `IsCT` = basic tilting objects by [BMRRT, Thm 3.3] | on hand, verbatim |
| `tauC_fd`, `tauC_ext` | `τ` maps lifts to lifts (`τP_i = P_i[1]`) and preserves `Ext¹_C` | `τ` induces the AR translation of `C` [BMRRT, Prop 1.3], an autoequivalence; `τP_i = I_i[-1] ≅ P_i[1]` in `C` [BMRRT, §1] | on hand |
| `idx.*` | indices, quivers of cluster-tilting objects | see the rows below | — |

### Index data (`IndexData`) and Lemma D

| Field | Source | Used by |
|---|---|---|
| `idx.ind`, `idx.ind_self` | `ind_T X`, the index of `X` with respect to a cluster-tilting object `T` (Palu, *Cluster characters for 2-Calabi–Yau triangulated categories*, Ann. Inst. Fourier 58 (2008), §2.1; `docs/papers/palu-math0703540`), in coordinates w.r.t. the summands of `T`; `ind_T T_i = [T_i]` is [Palu, Lemma 2.1(3)] | Lemma D |
| `idx.quiv`, `idx.quiv_mut` | `B(T)`, the antisymmetric matrix of the quiver of `add T` ([FK, §2.3]); `Q(μ_k T) = μ_k Q(T)` is axiom (4) of a cluster structure (Buan–Iyama–Reiten–Scott, Compos. Math. 145 (2009), §II.1), which holds for cluster categories of acyclic quivers ([FK, §2.3], citing [BIRS] p. 11) | Lemma D |
| `idx.quiv_proj` | `B(kQ) = -B⁰`. **Derived, not a verbatim statement**: `Hom_C(P_i, P_j) = Hom_{kQ}(P_i, P_j)` [BMRRT, Prop 1.7(d)]; our modules are representations of the quiver of `B⁰` (Euler form `companion B⁰`), where an arrow `a → b` gives the irreducible map `P_b → P_a`. Consistent with the convention of [FK, §6.2, Example] (there `B(kQ)` is the matrix of `Q` with `kQ`-modules the representations of `Q^op`) | Lemma D |
| `idx.ind_mut` | **Dehy–Keller, *On the combinatorics of rigid objects in 2-Calabi–Yau categories*, IMRN 2008, Thm 3.1** (`docs/papers/dehy-keller-0709.0882`, `thm:index-transform`): for `T' = μ_k T` and `X` rigid, `ind_{T'} X = φ_±(ind_T X)` by the sign of `[ind_T X : T_k]`, with `φ_+(T_k) = [E] - [T_k^*]`, `φ_-(T_k) = [E'] - [T_k^*]` for the exchange triangles; the multiplicities of `T_j` in `E`, `E'` are the numbers of arrows `T_j → T_k`, `T_k → T_j` of `Q(T)` ([DK, §4, cluster structure (3)]; [FK, Lemma 2.2(b)]). In coordinates: `dkPhi`, the formula displayed in [DK, §3] | Lemma D |
| `idx.ind_proj` | `ind_{kQ} X = U₀ᵀ[X]` on `mod H ∨ H[1]`. **Derived from the definition**: for a module, the projective resolution gives a triangle `P^1 → P^0 → M → ΣP^1` with terms in `add kQ`, so `ind = [P^0] - [P^1]` by [Palu, §2.1] (the index does not depend on the triangle, [Palu, Lemma 2.1(1)]); `ind ΣP_i = -[P_i]` is [Palu, Lemma 2.1(3)] | Lemma D |
| ~~`lemmaD`~~ | Lemma D, strong form | **now a theorem** (`ClusterIndex.lean`, 2026-11-14: `lemmaD_of_index`, `ClusterModel.lemmaD`), from `idx` and `fuKeller_gvec_mutation`. Proof: `ctOf ks` is reached from `kQ` along `srcRound n ++ ks` (the round takes `kQ` to `kQ[1]`, `foldl_srcRound_P`); by [DK, Thm 3.1] the index of its `k`-th summand w.r.t. `kQ` is `backFrom dkPhi (-B⁰) (srcRound n ++ ks) e_k` (`ind_backFrom`); by [FK, Thm 6.3(e)] applied backwards along the path, uniqueness of `g`-vectors at the initial seed [FZ IV, Prop 7.8] (proved, `hasGVecAt_init_unique`) and the degree computation (proved, `hasGVecAt_init_gmat`: along a sign-coherent path the `g`-vector of `x_{l;t}` w.r.t. the initial seed is the `l`-th column of `gmat`), this is `-gmat B⁰ ks e_k` (`backFrom_neg_round`; the pattern of `-B⁰` after the round is the negative of that of `B⁰`, `NegPattern.lean`). The former field (2026-11-12 to 2026-11-14) was our own composite of [FK, Thm 6.3(a),(b), Prop 6.2], a duality `Ψ` and conventions checked only numerically; it is gone |
| ~~`lemmaD (old)`~~ | **Lemma D, strong form** (old field): the right `χ₀`-dual basis of the `c`-vectors of `seedOf B⁰ ks` is minus the classes of `ctOf ks`. Fu–Keller, *On cluster algebras with coefficients and 2-Calabi–Yau categories*, Trans. AMS 362 (2010), arXiv:0710.3152, Thm 6.3(a),(b) and Prop 6.2, applied in §6.6 (cluster category of `H' = kQ^op`, `T = H'`): the bijection between seeds and reachable cluster-tilting objects is compatible with mutation and `g^t_k = ind_T M_{t,k}`. Translation (writeup, proof of Lemma `dual`): `ind = U₀[−]` on `mod H' ∨ H'[1]` (`ind(P'_i[1]) = -e_i`), [NZ, Thm 1.2] (proved: `gmat_transpose_mul_cmat`), and the anti-equivalence `Ψ = τ⁻¹D : C_{H'} → C_H`, which maps `mod H' ∨ H'[1]` onto `mod H ∨ H[1]` and `H'` to `H[1]`, preserving cluster-tilting objects and mutation. [NZ, Prop 1.3] identifies the `g`-vectors with `gmat`. Sign checked numerically (`docs/moonshots/audit2`; the form `g = -e_i` or `U₀[N]` on 9546 `g`-vectors, transposed convention fails on 40%) | **removed** 2026-11-14 (replaced by `idx` and the theorem above) |
| ~~`fuKeller`~~ | the weak form (`g = -e_i` or `U₀[N]`) | **removed** (superseded by `ClusterModel.lemmaD`) |

## Claims of the writeup

| Axiom | Source | Status |
|---|---|---|
| ~~`spectral_dominant`~~ | (H5) strict dominance of `ρ` | **now a theorem without axioms** (`SpectralExists.lean`, 2026-11-13; from 2026-11-12 to 2026-11-13 it was derived from the literature axiom `preinj_limit`, now removed) |
| ~~`tauShift`~~ | writeup Lemma `tau-shift` | **now a theorem** (`TauShift.lean`, 2026-11-12), proved as in writeup Section `sec:tauproof`: re-rooting by source rounds is `τ_C` on cluster-tilting objects (`ClusterRound.lean`, from `complement`, `tauC_*`, `cls_inj`, `lemmaD`), and the classes `Φ^m C` stabilize (`ClusterStab.lean`). Used the literature axiom `clusterModel_exists` until 2026-11-20; since M-A4 it is proved at the level of classes (`tauShift_of_tclassSep`, `Comb/TauShift.lean`: re-rooting by source rounds acts on `d`-vectors as `τ_C`, Theorem F2) with standard axioms only |
| ~~`smallSeed`~~ | writeup Theorem D + Lemma `caps` + Theorem A | **now a theorem** (`SmallSeed.lean`, 2026-11-12): wild case `wild_small` (`SmallWild.lean`), finite/affine case `smallSeed_finite` (`SmallFinite.lean`, via the theorem `weights_le_two_of_psd`; case split by `isWild_of_not_psd`, now a theorem), disconnected case by gluing blocks (`Glue.lean`); the bound `certBound` is an explicit computable natural number |

`decideMA_iff`, `decideMA'_iff`, `decideME_iff`, `TF.theoremBp`, `TF.theoremBp_reject` and `corR2` use no axioms beyond Lean's standard ones since 2026-11-20 (they used only `speyerThomas`, now a theorem); `gstar` uses no axiom. Since 2026-11-20 (M-A4–M-A7) `tauShift`, `theoremB'`, `TF.theoremB`, `select_*'`, `perronNO'`, `perronNO_minus'` and `chain` use no axioms beyond Lean's standard ones too, and **no axiom is left** (M-A8).

**Audit status of `clusterModel_exists`** (2026-11-14; moot since its removal on 2026-11-20). The `idx` fields above were written with the
papers on hand (`docs/papers/`). Still to be audited line by line against their sources, with theorem
numbers and conventions: `complement` [BMRRT, Thm 5.1], `tauC_*` [BMRRT, Prop 1.3], `cls_inj`, and the
`DerivedModel` fields (`Derived.lean`: Happel, Ringel, Bondal, Crawley-Boevey, Kac, de la Peña–Takane,
slices).

**No reported theorem takes an unproven hypothesis.** Lemmas stated for an arbitrary `DerivedModel`, `ClusterModel` or under `CalderoKeller n` are internal; every reported result avoids them (the `TF` ports, `GenSection.lean`, `GenPSet.lean`, the class-level `*_cls` theorems), and `#print axioms` lists only Lean's standard axioms.
**No claim of the writeup remains an axiom**: `tauShift` and Theorem B are theorems with standard axioms
only (until 2026-11-20 they used `clusterModel_exists`, and Theorem B formerly `speyerThomas`). Since 2026-11-13 the spectral facts (H5),
including strict dominance, are theorems without axioms (`SpectralExists.lean`). Every soundness result
(`Certificate.Valid.mutationAcyclic`, `mutationAcyclic_of_decideMA`, the example
`B33_mutationAcyclic`) uses only Lean's standard axioms (formerly `speyerThomas`, a theorem since 2026-11-20).
