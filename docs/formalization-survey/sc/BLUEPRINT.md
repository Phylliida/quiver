# SC blueprint: sign-coherence of `c`-vectors for every skew-symmetric `B` (agent SC, 2026-12-07)

## 0. Target (Lean)

* **Headline** `rootSC_of_isSkew : IsSkew B0 → FK.RootSC B0` (every `c`-vector of `seedOf B0 ks` is
  sign-coherent; FZ IV Conj 5.4 ⇔ Prop 5.6; proved for skew `B` in DWZ II Thm 1.7, and for skew-symmetrizable `B`
  in GHKK Cor 5.5). `cvec_signCoherent` (NZ.lean) is the acyclic case.
* Consequences (all small once the headline holds):
  - `SCBoth B0` for every skew `B0` (`mutateSeq`, `neg` keep `IsSkew`), so `FK.fuKeller_gvec_mutation_of_SC` and
    `FK.hasGVecAt_clusterVar_iff` become unconditional ([FK Thm 6.3(e)] = FZ IV Conj 7.12; `g`-vectors with respect
    to every seed: closes the LAU2 gap);
  - NZ duality `Gᵀ C = I`, `C·Gᵀ = I` (`FK.gmat_transpose_mul_cmat'`, `cmat_mul_gmat_transpose'`), row
    sign-coherence of `G` (FZ IV Conj 6.13 = `FK.gmat_row_sign`) and `B_t = C_tᵀ B⁰ C_t`, all for every skew `B0`;
  - FZ IV Conj 5.4: `Fpoly B0 ks l` has constant term 1 (induction with `Fpoly_append_self`, Laurent/FPoly.lean),
    and Conj 5.5 (unique maximal monomial, coefficient 1) via the `-B` / reciprocal-polynomial argument of FZ IV §5.

## 1. Route A: DWZ II (decorated representations)

Steps: (A1) representations of the complete Jacobian algebra `P(Q,S)`, decorated reps; (A2) mutation of decorated
reps (DWZ I §10: maps `α, β, γ`, choices of splittings, well-definedness up to right-equivalence, involutivity,
compatibility with reduction, transport along right-equivalences); (A3) nondegenerate potentials (DWZ I Cor 7.4:
needs that the degenerate locus of each mutation sequence is in a hypersurface of a truncated coefficient space,
i.e. a version of the splitting theorem polynomial in the coefficients; uncountable field, or for one fixed sequence
an infinite field); (A4) `g`-vectors `g_M` and `F`-polynomials `F_M = Σ_e χ(Gr_e(M)) y^e`; (A5) DWZ II Thm 5.1:
`F_{ℓ;t} = F_M`, `g_{ℓ;t} = g_M`, via the mutation rule of `F_M` (DWZ II §5, strata `Z_{e';r,s}(M)` with fibres
Grassmannians `Gr_{e_k-r}(ℂ^{s-r})`, `χ = binomial`); (A6) E-invariant (§7–8) for Conjs 6.13, 7.10, 7.12.

**Where Euler characteristics enter.** Thm 1.7 for Conj 5.4 is "constant term `χ(Gr_0 M) = 1`" (DWZ II Prop 3.?
`pr:F-ct-ht`), which is empty without (A5). (A5) is χ throughout: additivity over constructible stratifications,
multiplicativity in Zariski-locally trivial fibrations, `χ(Gr_r(ℂ^s)) = binom(s,r)`, `χ(X) = χ(X^T)` for direct
sums. Even the `g`-vector part of (A5) needs `h_k` = tropical evaluation of `F_M` (DWZ II `pr:h-ker-beta`), again via
χ. Observation: sign-coherence only needs a **nonzero** constant term (if `c_{k;t}` has mixed signs then
`F_{k;t'}F_{k;t} = y^{[c]_+}∏F^{[b]_+} + y^{[-c]_+}∏F^{[-b]_+}` has constant term 0), but no χ-free invariant of `M`
satisfying the classical recursion with nonzero constant term is known. Point counts over `F_q` satisfy the
`q`-deformed (quantum `F`-polynomial) recursion (fibres `q^d`, `q`-binomials), not the classical one; recovering
`q = 1` needs polynomial-count theorems. Mathlib has no Euler characteristic of complex varieties (constructible
functions, o-minimal or `ℓ`-adic χ). **Size**: QP-reps + rep mutation + nondegeneracy ≥ 15k lines on top of QP/,
plus χ foundations (open-ended). **Rejected.** DWZ I statements it would need: Prop 4.5 (Jacobian algebra unchanged by
a trivial summand), Cor 7.4, Props 10.x/Thm 10.13. Route B needs none of them (Prop 4.5 = queue item QP3 stays a
separate small task).

## 2. Route C candidates

* Plamondon 1004.0830 (Hom-infinite cluster categories of Ginzburg dg algebras), Nagao (DT theory): strictly
  heavier than A.
* Fu 1404.4260 (τ-tilting): only Jacobi-finite QPs; existence of a Jacobi-finite nondegenerate potential for every
  quiver is open.
* Reading's mutation fans: definitional restatement; their "normals in `±N⁺`" property is proved via GHKK.
* Li–Pan arXiv:2201.01440 (Newton polytopes, TSSS case, Cor "unique maximal and minimal term"): combinatorial but
  **unpublished** (v4 May 2025), ~300 KB, uses GHKK in rank 2. Not acceptable under COMMON rule 4.

## 3. Route B: GHKK, in an algebraic, curve-free form (chosen)

Sources: GHKK arXiv:1411.1394 (§1.1–1.3, App. C); Nakanishi, *Cluster algebras and scattering diagrams* Parts II–III
(arXiv 2103.16309, 2111.00800; `docs/papers/nakanishi-csd{2,3}-*/src/part{2,3}.tex`). Key input (Nakanishi II §3.2,
Thm 2thm:SCprove1): sign-coherence needs only **supports**: walls have normals in `N⁺`, `e_i^⊥ ⊂ Supp`, and the
mutation map carries `Supp(D_{s})` to `Supp(D_{μ_k s})`; then induction on `d(t0,t)` together with the NZ dualities.
We replace walls/curves/path-ordered products/consistency by the group element and its factorizations (consistency
is then automatic), which removes all topology.

### 3.1 Algebra (F)
`N = ℤⁿ`, skew form `ω` (`ω(e_i,e_j) = b_ij` at the initial seed). A *cone* `P ⊆ N` is a pointed submonoid with finite
antidiagonals (e.g. `N⁺_s ∪ 0` for a seed `s`, intersections of such, half-space pieces).
* `R_P` = formal sums `Σ_{a∈P} y^a q_a(x)`, `q_a ∈ ℚ[x^{±1}]` (commutative ring by convolution). Poisson bracket
  `{y^a x^m, y^b x^{m'}} = (ω(a,b) + a·m' − b·m) y^{a+b}x^{m+m'}` (principal extension: nondegenerate, so the action
  below is faithful). Hamiltonian `h = Σ_{a∈P∖0} h_a y^a`, `D_h = {h,·}`, `[D_h,D_k] = D_{{h,k}}`.
* `G_Σ` (`Σ ⊆ P∖0` additively closed) := continuous ℚ-algebra automorphisms `φ` of `R_P`, Poisson, with
  `φ(y^a x^m) = y^a x^m U(y)`, `U ∈ 1 + ℚ[[y]]_Σ` (pure `y`, support in `Σ∪0`). Closed under `∘`, inverse:
  **no BCH needed.**
* Leading parts: for `φ ∈ G_{Σ∩{deg≥d}}` the degree-`d` part of `φ−1` is a homogeneous Poisson derivation preserving
  `x`-weights, hence `= D_{h_d}` for a unique `h_d` (*Hamiltonian lemma*: `ε_c(a,m) ω'(c,(b,m')) =
  ε_c(b,m') ω'(c,(a,m))` forces `ε_c = h_c ω'(c,·)`; linear algebra). `κ_d : G^{≥d} → ℚ^{Σ_d}` is a homomorphism with
  kernel `G^{≥d+1}`, `[G, G^{≥d}] ⊆ G^{≥d+1}`, `κ_d(exp D_h) = h` for `h` homogeneous (`IsNilpotent.exp`,
  `exp_mul_of_derivation` on truncations).
* exp-bijection `h ↦ exp(D_h)` onto `G_Σ` (order by order; "BCH-lite": `exp(A+B) ≡ exp A·exp B` modulo degree
  `≥ d+1` when `B` raises degree by `≥ d`). Same for any additive grading `f ≥ 1` on `Σ` (needed for the *level*
  `deḡ = Σ_{i≠k} a_i`, whose graded pieces are infinite).
* Decomposition at a functional `z : N → Γ` (`Γ` linearly ordered abelian group): `G_Σ = G_{Σ⁺}·G_{Σ⁰}·G_{Σ⁻}`
  uniquely (order by order).
* Parallel part: for `n ∈ Σ` primitive, `G_0^{(n)} := G_{Σ⁰}` at `z = ω(·,n)`. `G^∥_n := G_{Σ∩ℕn}` is central in it
  (`φ(y^{jn}) = y^{jn}`). `Σ⁰∖ℚn` is **not** additively closed, so `G^⊥` is defined as the kernel of the
  homomorphism `∥(φ) := (log U_m)|_{ℚn}` (`U_m := φ(x^m)/x^m`); homomorphism because `φ(F)|_{ℚn} = F|_{ℚn}` for
  `F ∈ ℚ[[y]]_{Σ⁰}` (in `D_h^r(y^a)` the outermost factor is `ω(c₁, jn − c₁) = 0`). `ψ_n(g) := ∥`-part of `g_0`.
* `ψ : G_Σ → ∏_{n primitive} G^∥_n` is a bijection (Nakanishi Thm 3thm:bij2 = GHKK Prop 1.20; order by order:
  `ψ_n(g c) = ψ_n(g)·c|_{ℕn}` for central `c`).

### 3.2 The cluster element and walls (D)
* `Ψ[n]` (`n ∈ N⁺`): `y^a x^m ↦ y^a x^m (1+y^n)^{ω'(n,(a,m))}` (∈ `G^∥_n`, defined directly, no `exp`).
* **`g_s := ψ^{-1}(h)`**, `h_{e_i} = Ψ[e_i]`, `h_n = 1` otherwise (the CSD of GHKK Thm 1.21, Nakanishi Thm 3thm:exist1).
* Wall element `W_s(z) := (g_s)_0^z`. **(CT)** `I_k = ⊕_{n∉ℕe_k}` is an ideal, so `π_k : G_s → G^∥_{e_k}` is a
  homomorphism; for `z` with `z(e_k)=0`, `π_k(g_s) = π_k(W_s(z))`, and `π_k(g_s) = ψ_{e_k}(g_s) = Ψ[e_k]`. Hence
  `W_s(z) = Ψ[e_k] ≠ 1` when `z` is general in `e_k^⊥` (`z(n)=0 ⇒ n∈ℚe_k`).

### 3.3 Mutation invariance (MI) — algebraic proof
`s' = μ_k s`: `e'_k = −e_k`, `e'_i = e_i + [ω(e_k,e_i)]_+ e_k` (then `B_{s'} = μ_k B_s`, checked). `Ψ := Ψ[e_k]`,
`Ψ' := Ψ[e'_k]`, `S(n) := n + ω(e_k,n) e_k` (ω-preserving; `Ŝ : y^n ↦ y^{Sn}`), `α(n) := ω(e_k,n)`.
1. `A := Ψ⁻¹g_s`, `A_s := g_sΨ⁻¹ = ΨAΨ⁻¹` lie in `G_s^{(k)} := G_{N⁺_s∖ℕe_k}`. Decomposing `g_s` at `ω(·,n)`:
   `ψ_n(A) = ψ_n(g_s)` if `α(n) ≥ 0`, `ψ_n(A_s) = ψ_n(g_s)` if `α(n) ≤ 0` (`Ψ` sits in the `+`, `0` or `−` factor).
2. **Finiteness**: `log A`, `log A_s` have finitely many terms in each level. Level induction in log coordinates:
   level-`d` part of `ψ_n(exp x)` is `x_d|_{ℕn}` + a finite expression in `x_{<d}`; `Ad_Ψ` acts levelwise by
   `y^n ↦ y^n(1+y^{e_k})^{α(n)}`; classes `α ≥ 0` are fixed by step 1 for `A`, classes `α < 0` by step 1 for `A_s`
   (`x_d = P·(1+u)^{|α|}`, `u = y^{e_k}`). (Replaces the joint/rank-2 argument of Nakanishi Lemma 3lem:es1.)
3. Same for `s'` (with `u⁻¹`): `Y := Ψ'⁻¹g_{s'}`, `Y' := g_{s'}Ψ'⁻¹`.
4. **(U)** `log A_s = log Y`: levelwise; on classes `α ≤ 0` from `ψ_n(A_s) = ψ_n(g_s) = ψ'_n(g_{s'}) = ψ_n(Y)`
   (`e_i = e'_i` there); on classes `α > 0` from `ψ_n(Ŝ A) = ψ'_n(g_{s'}) = ψ_n(Y')` (`S e_i = e'_i` there) and
   `log ŜA = Φ(log A_s)`, `log Y' = Φ'(log Y)`, where `Φ, Φ'` multiply a class by `u^α(1+u)^{-α}`, expanded in `u`
   resp. `u⁻¹`; finite = finite gives equal Laurent polynomials. Lower-level terms are compared in the common
   subgroup `G_{N⁺_s ∩ N⁺_{s'}}` (finite per level), which embeds compatibly in `G_s` and `G_{s'}`.
5. Consequence: `g_{s'} = Ψ' g_s Ψ⁻¹` (in log form) and **W-transport**: `W_{s'}(z) = W_s(z)` if `z(e_k) < 0`;
   `W_{s'}(z∘S⁻¹) = Ŝ W_s(z)` if `z(e_k) > 0`. So `T_k(z) := z` (`z(e_k) ≤ 0`), `z∘S⁻¹` (`z(e_k) ≥ 0`) satisfies
   `W_{s'}(T_k z) ≠ 1 ⇔ W_s(z) ≠ 1`, and preserves genericity (lattice isomorphism on each side).

### 3.4 Facet induction (Nakanishi II Thm 2thm:SCprove1, simplified)
`Q(R, q)`: for every `i`, `z_i := Σ_{j≠i} γ_j g_j` (`g_j` = columns of `G^{R}_{q}`, `γ_j ∈ Γ := Lex(Fin n → ℤ)`
independent and positive) is general in `c_i^⊥` and `W_R(z_i) ≠ 1`. Then `W_R(z_i) ∈ G_{Σ⁰}` with
`Σ⁰ ⊆ ℚc_i ∩ N⁺`, so `c_i ∈ ±N⁺` (sign-coherent). Base `q = []`: `G = I`, CT. Step `Q(R,q) ⇒ Q(μ_k R, k::q)`:
`T_k z_i = Σ_{j≠i} γ_j g'_j` because row `k` of `G^R_q` is sign-coherent and `G^{μ_kR}_{k::q} = L_ε G^R_q`
(initial-seed mutation of `G`); dualities `Gᵀ C = I` at length `d+1`. The cluster-side facts (NZ (1.12), (1.13),
(1.16), FZ IV 6.13) are in FK/Duality.lean, FK/Transition.lean, FK/RootNZ.lean but under global `SCBoth`; they are
re-proved with the inductive hypothesis `H(d)` := "sign-coherence for all skew roots and all paths of length ≤ d"
(the NZ induction `nz_duality_len` is already by length; local copies in SignCoh/, no upstream edits).

## 4. Modules and size (Lean, `lean/QuiverMutation/SignCoh/`)

| Module | Content | Lines |
|---|---|---|
| `Ring`, `Poisson` | cones, `R_P`, bracket, `D_h`, degree filtration, truncation | 1500 |
| `Group`, `Lead`, `ExpBij` | `G_Σ`, inverse, leading parts, Hamiltonian lemma, `κ_d`, exp-bijection, level filtration | 2500 |
| `Decomp`, `Par`, `PsiBij` | decomposition at `z : N → Γ`, `∥`/`⊥`, `ψ`-bijection | 2000 |
| `Dilog`, `CSD`, `CT` | `Ψ[n]`, `g_s`, `W_s`, constancy | 800 |
| `MutSeed`, `Finite`, `MI` | seed mutation, `S`, common subgroups, finiteness, (U), W-transport | 3000 |
| `Cluster`, `Facet`, `Main` | local NZ dualities under `H(d)`, `G`-mutation, facet induction, headline | 2500 |
| `Conseq` | SCBoth, FK unconditional, `F`-polynomial constant/maximal term, NZ duality for all skew | 700 |

Total ≈ 13k lines (range 10–16k). Order: F → D → MI → facets → consequences; each stage builds and is axiom-checked.

## 5. Conventions to pin down first (small checks)
Signs `ω(e_i,e_j) = b_ij` vs `b_ji`; `Seed.mutate` uses `C' = C + [C]_+[B]_+ − [−C]_+[−B]_+` (column `k` rule); `T_k`
must equal the coordinate form of `FK.gMut` / `gmat` initial mutation (verify on rank 2, 3 examples by `decide`/`#eval`
before formalizing 3.4). Since the theorem is for all skew `B`, a global `B ↦ −B` or transpose mismatch is harmless if
applied consistently.

## 6. Risks
* 3.3 steps 2 and 4 are a reformulation (not verbatim GHKK/Nakanishi); written proofs go in `sc/MI.md` before Lean.
* Infinite-dimensional level pieces (power series in `y^{e_k}`) in the finiteness step; handled inside `G_s` with the
  level filtration, never in an extended group.
* Heavy but standard formal-power-series bookkeeping (continuity, convergence of `exp`, `log(1+𝔪)` for `∥`).
