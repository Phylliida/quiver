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
| `derivedModel_nonempty` | (H1)–(H4): `D^b(mod kQ₀)` for an upper labelled connected wild acyclic `Q₀`. The fields of `DerivedModel` are standard facts: Happel (Serre duality, AR translation, transjective component `ℤQ₀ᵒᵖ`), Ringel, Bondal (Kronecker), Crawley-Boevey, Kac (real roots are classes of indecomposables), de la Peña–Takane (limits of regular classes), slice hearts (`slice`) | Theorem M and everything after it in §5. Theorems B and B′ take a model of `Q₀` as a parameter; Theorem B′ also uses this axiom for the slice quiver `Q₁` |
| `spectralData_nonempty` | (H5): `ρ > 1` is a simple root of the Coxeter polynomial of maximal modulus, with positive eigenvectors (Perron–Frobenius for the Coxeter transformation: de la Peña, Takane; Ringel) | all of §5 |

Erratum E2 (`PROGRESS.md`): the writeup's (H4) mentions exceptional modules; only Kac's theorem is
needed and modelled.

The exchange-matrix formula `B^t = C_tᵀ B⁰ C_t` (writeup Theorem 2.2(b); [ST, Thm 7.2];
Nakanishi–Zelevinsky) was an axiom at first. It is now the theorem `exchange_eq_cT_mul_mul_c` in
`NZ.lean`, proved from these two axioms by the Nakanishi–Zelevinsky induction.

How they were checked:
* `speyerThomas`: the statement was compared word by word with the LaTeX source of [ST] §1.3. The
  conventions were compared too: the category `S` (§2.1: `Ext¹(S_i,S_j)` of dimension `b⁰_ij` for
  `i < j`), the mutation rule (§3; `[a]₋[b]₋ = [-a]₊[-b]₊`) and Example 3.1, which matches
  `Seed.mutate`.
* Both were tested numerically (`Tests/Sanity.lean`), together with the NZ formula: the `only if`
  half of `speyerThomas` and sign-coherence of the `c`-vectors held on 1750 random seeds of 9 initial quivers of
  ranks 2–5 (Dynkin, affine, wild). The array code in that test is cross-checked against the Lean
  definitions (`crossCheck`).

## Claims of the writeup

| Axiom | Source | Status |
|---|---|---|
| `spectral_dominant` (`Spectral.lean`) | (H5) strict dominance of `ρ`: A'Campo for trees | **no reference for quivers with cycles**; checked numerically |
| `tauShift` (`Axioms/TauShift.lean`) | writeup Lemma `tau-shift` | **only sketched in the writeup**; used only by Theorem B (not by Theorem B′, checked by `#print axioms`) |
| `smallSeed` (`Axioms/Claims.lean`) | writeup Theorem D + Lemma `caps` + Theorem A (derivation in the file's docstring) | **ours, unrefereed**; to be replaced by the formalized §6 |

`smallSeed` is only used for the completeness of the decision procedure (`decideMA_iff`, `⇐`).
Every soundness result (`Certificate.Valid.mutationAcyclic`, `mutationAcyclic_of_decideMA`, the
example `B33_mutationAcyclic`) is independent of it.
