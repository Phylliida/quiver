# Axioms

`#print axioms` on any theorem lists the axioms it uses (see `Tests/Axioms.lean`). Besides Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) the project has the following.
All of them are statements about concrete integer matrices (no opaque types). Each one is compared
with its source below.

## Literature (`QuiverMutation/Axioms/Literature.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `speyerThomas` | Speyer–Thomas, *Acyclic cluster algebras revisited*, Thm 1.4 (arXiv:1203.0277, theorem `characterize`), as an iff | soundness (`if` half), sign-coherence and completeness (`only if` half) |
| ~~`igusaSchiffler`~~ | Igusa–Schiffler, *Exceptional sequences and clusters*, Thm 4.1: reflection factorizations of the Coxeter element come from exceptional sequences | **now a theorem for `c`-vectors** (2026-11-13), which is the only case used: `seedGram` (`SeedOrder.lean`). For a nondegenerate Cartan matrix, `igusaSchiffler_nondeg` (`IgusaSchiffler.lean`, no axioms): with `V = (v_1 ⋯ v_n)` and `G = VᵀSV`, `Φ V = V c_G`; `W = VᵀU₀V` and the upper part `T` of `G` both satisfy `X c_G = -Xᵀ`, so the skew `W - T` is killed by `c_G - 1 = -T⁻¹G`, which is invertible since `Φ - 1 = VK` and `det(Φ - 1) = ±det S`. In general a seed of `B⁰` is a block of a seed of `bigQ B⁰ w = [[B⁰, wI], [-wI, 0]]` (mutate at old vertices only; `bigQ_seed`), whose Cartan matrix is nondegenerate for `w > 4Σ\|S_ab\|` (`cartan_bigQ_det_ne`), and the order is induced |
| ~~`bdsw_generate`~~ | Baumeister–Dyer–Stump–Wegener (Hurwitz transitivity) | **removed**: only its consequence for `c`-vectors is used, now the theorem `cvec_generate` (induction along mutations: each new `c`-vector is `c_j`, `s_{c_k}(c_j)` or `-c_k`) |
| ~~`dyer_rank2`~~ | Dyer, rank-two reflection subgroups | **no longer needed**: `nostuck` (case `(γ,γ') ≥ 3`) now uses the finiteness of inversion sets (`posSys_inv_finite`) and the roots `(s_γ s_γ')^k γ` |
| ~~`dyer_simple_system`~~ | Dyer Thm 4.4 (case `W' = W`) | **now a theorem** (for bases, which is the case used): Kac's theorem applied to the Gram matrix `PᵀSP` of `Γ` |
| `calderoKeller` (`Discharged.lean`) | Caldero–Keller, *From triangulated categories to cluster algebras II*, Thm 4: mutation-equivalent acyclic quivers are reflection equivalent | only `cor_class'` (Corollary `class`, whose content is this statement). Theorem D's equivalence claim `decideME_iff` no longer uses it (2026-11-14, `RelCert.lean`) |
| ~~`realRoot_nonneg_or_nonpos`~~ | Kac; Humphreys §5.4 | **now a theorem** (`Kac.lean`, Humphreys's length argument in the matrix group) |

## Derived category and spectral data (`Derived.lean`, `Spectral.lean`)

| Axiom | Source | Used by |
|---|---|---|
| ~~`derivedModel_nonempty`~~ | (H1)–(H4): `D^b(mod kQ₀)` for an upper labelled connected wild acyclic `Q₀` (Happel, Ringel, Bondal, Crawley-Boevey, Kac, de la Peña–Takane, slice hearts) | **removed** (2026-11-14). Every theorem that used it is now proved from `speyerThomas` alone (or without axioms) by the combinatorial argument of `docs/combinatorial-M/PROOF.md`: the arrow inequality (`ArrowIneq.lean`), frames of all sections and Theorem 2 (`GenSection.lean`: mesh identity, moves, `secFrame_exists`, `axis_chamber`, `SecFrame.sliceChamber`), positive systems of slice chambers (`GenPSet.lean`: `slice_pset'`, `posSys_phiU'`, Corollary 2.3 `pq_ne_zero`, and `perron_regular'`, which replaces de la Peña–Takane), and ports of the walk, the descent and Theorem B′ (`WalkT.lean`, `DescentT.lean`, `TheoremBpT.lean`). `DerivedModel` itself remains as part of `ClusterModel` (`clusterModel_exists`) |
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

## Cluster categories (`ClusterCat.lean`)

`clusterModel_exists` asserts, for an upper labelled connected wild acyclic `Q₀`, a derived-category
model `D` together with a `ClusterModel D` (so the cluster facts are claimed for the actual
`D^b(mod kQ₀)`, not for every structure satisfying the `DerivedModel` fields). Objects of the cluster
category are represented by lifts to `mod H ∨ H[1]` (`IsFD`), `Ext¹_C` by `extC` (the formula of
[BMRRT, Prop 1.7(b)]), cluster-tilting objects by `IsCT`. The fields:

| Field | Source | Used by |
|---|---|---|
| `complement` | an almost complete cluster-tilting object has exactly two complements: Buan–Marsh–Reineke–Reiten–Todorov, *Tilting theory and cluster combinatorics*, Adv. Math. 204 (2006), Thm 5.1. Defines mutation `mutCT` and `ctOf ks` | everything below |
| `tauC_fd`, `tauC_surj`, `tauC_ext` | `τ` is an autoequivalence of the cluster category [BMRRT, Prop 1.3]; on lifts `τ_C(P_i) = P_i[1]`, otherwise `τ` (`tauC`) | τ-equivariance of mutation |
| `cls_inj` | rigid objects of `mod H ∨ H[1]` are determined by their classes (exceptional modules are determined by their dimension vectors: Ringel; Happel–Ringel; the `P_i[1]` have nonpositive classes) | identifying cluster-tilting summands from Lemma D |
| `lemmaD` | **Lemma D, strong form**: the right `χ₀`-dual basis of the `c`-vectors of `seedOf B⁰ ks` is minus the classes of `ctOf ks`. Fu–Keller, *On cluster algebras with coefficients and 2-Calabi–Yau categories*, Trans. AMS 362 (2010), arXiv:0710.3152, Thm 6.3(a),(b) and Prop 6.2, applied in §6.6 (cluster category of `H' = kQ^op`, `T = H'`): the bijection between seeds and reachable cluster-tilting objects is compatible with mutation and `g^t_k = ind_T M_{t,k}`. Translation (writeup, proof of Lemma `dual`): `ind = U₀[−]` on `mod H' ∨ H'[1]` (`ind(P'_i[1]) = -e_i`), [NZ, Thm 1.2] (proved: `gmat_transpose_mul_cmat`), and the anti-equivalence `Ψ = τ⁻¹D : C_{H'} → C_H`, which maps `mod H' ∨ H'[1]` onto `mod H ∨ H[1]` and `H'` to `H[1]`, preserving cluster-tilting objects and mutation. [NZ, Prop 1.3] identifies the `g`-vectors with `gmat`. Sign checked numerically (`docs/moonshots/audit2`; the form `g = -e_i` or `U₀[N]` on 9546 `g`-vectors, transposed convention fails on 40%) | `select_pass`, `tauShift` (via `ctOf_srcRound`, `stable_C`) |
| ~~`fuKeller`~~ | the weak form (`g = -e_i` or `U₀[N]`) | **removed** (superseded by `ClusterModel.lemmaD`) |

## Claims of the writeup

| Axiom | Source | Status |
|---|---|---|
| ~~`spectral_dominant`~~ | (H5) strict dominance of `ρ` | **now a theorem without axioms** (`SpectralExists.lean`, 2026-11-13; from 2026-11-12 to 2026-11-13 it was derived from the literature axiom `preinj_limit`, now removed) |
| ~~`tauShift`~~ | writeup Lemma `tau-shift` | **now a theorem** (`TauShift.lean`, 2026-11-12), proved as in writeup Section `sec:tauproof`: re-rooting by source rounds is `τ_C` on cluster-tilting objects (`ClusterRound.lean`, from `complement`, `tauC_*`, `cls_inj`, `lemmaD`), and the classes `Φ^m C` stabilize (`ClusterStab.lean`). Uses the literature axiom `clusterModel_exists` |
| ~~`smallSeed`~~ | writeup Theorem D + Lemma `caps` + Theorem A | **now a theorem** (`SmallSeed.lean`, 2026-11-12): wild case `wild_small` (`SmallWild.lean`), finite/affine case `smallSeed_finite` (`SmallFinite.lean`, via the theorem `weights_le_two_of_psd`; case split by `isWild_of_not_psd`, now a theorem), disconnected case by gluing blocks (`Glue.lean`); the bound `certBound` is an explicit computable natural number |

`decideMA_iff`, `decideMA'_iff`, `decideME_iff`, `TF.theoremBp`, `TF.theoremBp_reject` and `corR2` use only `speyerThomas`; `gstar` uses no axiom. The literature axioms left are `speyerThomas`, `clusterModel_exists` (the sign-test path: `tauShift`, `theoremB'`, `select_*'`, `chain`, and the Hom version `theoremM'` of Theorem M) and `calderoKeller` (only `cor_class'`).

**No reported theorem takes an unproven hypothesis.** Lemmas stated for an arbitrary `DerivedModel`, `ClusterModel` or under `CalderoKeller n` are internal; every reported result either avoids them (the `TF` ports, `GenSection.lean`, `GenPSet.lean`) or obtains the model from an explicit axiom (`Discharged.lean`), so `#print axioms` lists every unproven input.
**No claim of the writeup remains an axiom**: `tauShift` is a theorem from `clusterModel_exists`;
Theorem B uses `clusterModel_exists` and `speyerThomas`. Since 2026-11-13 the spectral facts (H5),
including strict dominance, are theorems without axioms (`SpectralExists.lean`). Every soundness result
(`Certificate.Valid.mutationAcyclic`, `mutationAcyclic_of_decideMA`, the example
`B33_mutationAcyclic`) uses only `speyerThomas`.
