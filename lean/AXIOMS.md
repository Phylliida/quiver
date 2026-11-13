# Axioms

`#print axioms` on any theorem lists the axioms it uses (see `Tests/Axioms.lean`). Besides Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) the project has the following.
All of them are statements about concrete integer matrices (no opaque types). Each one is compared
with its source below.

## Literature (`QuiverMutation/Axioms/Literature.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `speyerThomas` | Speyer–Thomas, *Acyclic cluster algebras revisited*, Thm 1.4 (arXiv:1203.0277, theorem `characterize`), as an iff | soundness (`if` half), sign-coherence and completeness (`only if` half) |
| `igusaSchiffler` | Igusa–Schiffler, *Exceptional sequences and clusters*, Thm 4.1: reflection factorizations of the Coxeter element come from exceptional sequences | seed orders (triangular Gram) |
| ~~`bdsw_generate`~~ | Baumeister–Dyer–Stump–Wegener (Hurwitz transitivity) | **removed**: only its consequence for `c`-vectors is used, now the theorem `cvec_generate` (induction along mutations: each new `c`-vector is `c_j`, `s_{c_k}(c_j)` or `-c_k`) |
| ~~`dyer_rank2`~~ | Dyer, rank-two reflection subgroups | **no longer needed**: `nostuck` (case `(γ,γ') ≥ 3`) now uses the finiteness of inversion sets (`posSys_inv_finite`) and the roots `(s_γ s_γ')^k γ` |
| ~~`dyer_simple_system`~~ | Dyer Thm 4.4 (case `W' = W`) | **now a theorem** (for bases, which is the case used): Kac's theorem applied to the Gram matrix `PᵀSP` of `Γ` |
| `calderoKeller` (`ReflClass.lean`) | Caldero–Keller, *From triangulated categories to cluster algebras II*, Thm 4: mutation-equivalent acyclic quivers are reflection equivalent | `cor_class` |
| ~~`realRoot_nonneg_or_nonpos`~~ | Kac; Humphreys §5.4 | **now a theorem** (`Kac.lean`, Humphreys's length argument in the matrix group) |

## Derived category and spectral data (`Derived.lean`, `Spectral.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `derivedModel_nonempty` | (H1)–(H4): `D^b(mod kQ₀)` for an upper labelled connected wild acyclic `Q₀`. The fields of `DerivedModel` are standard facts: Happel (Serre duality, AR translation, transjective component `ℤQ₀ᵒᵖ`), Ringel, Bondal (Kronecker), Crawley-Boevey, Kac (real roots are classes of indecomposables), de la Peña–Takane (limits of regular classes, `dlPT_plus`/`dlPT_minus`; **same caveat as `preinj_limit`**: the review of [dlPT90] states it for bipartite `Δ`, the general statement is in the Lenzing–de la Peña survey; used only for `p(R) < 0 < q(R)` on regular modules, `perron_regular`), slice hearts (`slice`) | Theorem M and everything after it in §5. Theorems B and B′ take a model of `Q₀` as a parameter; Theorem B′ also uses this axiom for the slice quiver `Q₁` |
| `spectralData_nonempty` | (H5): `ρ > 1` is a simple root of the Coxeter polynomial of maximal modulus, with positive eigenvectors (Perron–Frobenius for the Coxeter transformation: de la Peña, Takane; Ringel) | all of §5 |

## Limits of preinjective classes (`Dominance.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `preinj_limit` | for a connected wild hereditary `kQ₀` and an indecomposable injective `I_i` (class `U₀⁻¹ e_i`), `ρ^{-k} Φ^k [I_i] → c y⁺` with `c > 0`. **Support:** stated for every connected wild `k[Δ]` (preinjective and regular modules) by Lenzing–de la Peña, *Spectral analysis of finite dimensional algebras and singularities*, arXiv:0805.1018, §1 (ii)(e), who attribute it to Dlab–Ringel (Proc. AMS 83, 1981) and de la Peña–Takane (Arch. Math. 55, 1990). The zbMATH review of de la Peña–Takane (MaRDI Q1262929) states their theorem for a **bipartite** `Δ` (neither Dynkin nor Euclidean). So for quivers whose underlying graph is not bipartite we rely on the survey's general statement; Dlab–Ringel was not checked. | proof of `spectral_dominant` (the injective classes form a basis, so an eigenvalue `μ ≠ ρ` with `|μ| = ρ` would make `(μ/ρ)^k` converge) |

## Indefinite Cartan forms are wild (`Axioms/FiniteType.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `isWild_of_not_psd` | a connected acyclic quiver whose Cartan form `cartan Q` is not positive semidefinite has a Coxeter eigenvalue of modulus `> 1`: Kac's trichotomy (finite type ⇒ positive definite, affine ⇒ positive semidefinite) and Ringel, Math. Ann. 300 (1994) / Howlett, Bull. LMS 14 (1982) / A'Campo (1976, bipartite) | `smallSeed_connected` (sends the non-semidefinite case to the wild branch) |
| ~~`finiteType_weights`~~ | FZ, BR, FST classification (weights `≤ 2` in finite-type and affine mutation classes) | **now the theorem `weights_le_two_of_psd`**: at a seed order `|b^t_xy| = |(c_x, c_y)|` with `c`-vectors real roots, and `(c_x ± c_y, c_x ± c_y) = 4 ± 2(c_x, c_y) ≥ 0` for a semidefinite form |

## Proper cyclic orders (`ProperOrders.lean`, `Wiggle.lean`)

The axiom is stated with the project's own definitions: `IsChordlessCycle` (a cycle `w : Fin ℓ → Fin n`,
`ℓ ≥ 3`, injective, consecutive vertices joined, no other pair joined), `wind` (winding number of the
closure of a linear order, `#{forward arrows going down} - #{backward arrows going up}`, as in
writeup §7 and [FN, §2]) and `InLambda` (every chordless cycle winds `1` if oriented along its
traversal, `-1` if oriented against it, `0` otherwise).

| Axiom | Source | Used by |
|---|---|---|
| `neville_fn` | for a seed `t` of an upper labelled acyclic `Q₀`, some linear order `o` makes `(χ₀(c^t_{o(a)}, c^t_{o(b)}))_{a,b}` unitriangular (= `U(B^t, o)`) and lies in `Λ(B^t)`. **Source:** Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832: his `U_t = (A_t - B_t)/2` with `A_t = C_tᵀ(U₀+U₀ᵀ)C_t` (Def 2.24, Def 5.1) equals `C_tᵀU₀C_t` (writeup, proof of Theorem P, using `exchange_eq_cT_mul_mul_c`); Lemma 5.8 gives an order in which it is unitriangular, and the proof of Thm 1.1 (with Lemma 5.11) shows its closure is totally proper; Fomin–Neville, *Cyclically ordered quivers*, arXiv:2406.03604, Cor 14.10: chordless cycles of a totally proper cyclic ordering wind `1` (oriented, traversed along its arrows) or `0` (not oriented). The `-1` for backward traversal is the same statement for the reversed traversal | `thmP` and everything in §7 |
| ~~`fn_wiggle`~~ | [FN, Thm 2.14] with chordless cycles generating `H₁` | **now a theorem** (`Wiggle.lean`, no axioms): the winding cochains of the two orders differ by a coboundary (`closed_walk_zero` splits closed walks at repeated vertices and chords, `exists_potential` integrates along paths); rotating a first vertex of maximal potential lowers the total potential (`moves_of_pot`); bubble sort finishes (`swaps_of_sameOr`) |

## Cluster categories: Fu–Keller (`FuKeller.lean`)

| Axiom | Source | Used by |
|---|---|---|
| `fuKeller` | every `g`-vector of the principal-coefficient pattern of an acyclic `Q` (`gmat`, the recursion of [NZ, Prop 1.3]) is `-e_i` or `U₀ [N]` for an indecomposable rigid `kQ`-module `N`. **Source:** Fu–Keller, *On cluster algebras with coefficients and 2-Calabi–Yau categories*, Trans. AMS 362 (2010), arXiv:0710.3152, Thm 6.3(b) and Prop 6.2, applied in their §6.6 to acyclic quivers with principal coefficients: in the cluster category of `H' = kQ^op` (right `kQ`-modules) with `T = H'`, `g^t_k = ind_T(M_{t,k})` for cluster-tilting objects `M_t` in the fundamental domain `mod H' ∨ H'[1]`. Translation (standard, recorded in the axiom docstring, not formalized): `ind(P'_i[1]) = -e_i`, `ind(M) = U₀[M]` on modules (the Euler matrix of `Q^op` is `U₀ᵀ`), and `k`-duality `mod H' → mod H` preserves dimension vectors, indecomposability and rigidity; [NZ, Prop 1.3] identifies Fomin–Zelevinsky's `g`-vectors with `gmat` under sign-coherence (proved here). The form and the sign convention were checked numerically on 9546 `g`-vectors (the transposed convention fails on 40%) | `lemmaD_weak` (Lemma D, weak form: `d^t_k = -[P_i]` or `-[τ⁻¹N]`) |

## Claims of the writeup

| Axiom | Source | Status |
|---|---|---|
| ~~`spectral_dominant`~~ | (H5) strict dominance of `ρ` | **now a theorem** (`Dominance.lean`, 2026-11-12) from the literature axiom `preinj_limit` below |
| `tauShift` (`Axioms/TauShift.lean`) | writeup Lemma `tau-shift` | **only sketched in the writeup**; used only by Theorem B (not by Theorem B′, checked by `#print axioms`) |
| ~~`smallSeed`~~ | writeup Theorem D + Lemma `caps` + Theorem A | **now a theorem** (`SmallSeed.lean`, 2026-11-12): wild case `wild_small` (`SmallWild.lean`), finite/affine case `smallSeed_finite` (`SmallFinite.lean`, via the theorem `weights_le_two_of_psd`; case split by the axiom `isWild_of_not_psd`), disconnected case by gluing blocks (`Glue.lean`); the bound `certBound` is an explicit computable natural number |

`decideMA_iff` now uses only literature axioms (with the caveat on `preinj_limit` above): `derivedModel_nonempty`,
`igusaSchiffler`, `isWild_of_not_psd`, `preinj_limit`, `spectralData_nonempty` and `speyerThomas`. The only remaining
claim of the writeup is `tauShift`, used only by Theorem B. Every soundness result
(`Certificate.Valid.mutationAcyclic`, `mutationAcyclic_of_decideMA`, the example
`B33_mutationAcyclic`) uses only `speyerThomas`.
