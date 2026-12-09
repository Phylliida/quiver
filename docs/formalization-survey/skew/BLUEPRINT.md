# SKEW blueprint: mutation-acyclicity of skew-symmetrizable matrices is in P (Lean)

Agent SKEW, 2026-12-08. Journal: `docs/formalization-survey/agents/SKEW.md`. Lean: `lean/QuiverMutation/Skew/`.
Scratch tools: `scripts/closure.py` (module closure), `scripts/DepScan.lean` (declaration-level closure: run from
`lean/` with `lake env lean ../docs/formalization-survey/skew/scripts/DepScan.lean`), `scripts/categorize.py`.
Raw outputs: `scripts/depscan.out`, `scripts/closure_titles.txt`.

## 0. Verdict

* **There is no shortcut.**
  * Unfolding to a skew-symmetric matrix costs `Σ d_i`, which can be `2^{n-1}` with all entries of size 2: take
    `b_{i,i+1} = 1`, `b_{i+1,i} = -2`.
  * `DB` is not mutation-compatible: the correction term picks up a factor `d_k`.
  * `D^{1/2}BD^{-1/2}` is compatible with mutation but has irrational entries.
  * So the correctness chain has to be re-proved with a symmetrizer. Every ingredient generalizes. No step is
    known to fail.
* **Port the exponent-272 chain** (`mutationAcyclic_in_P`, `DecideFinal.lean`), not N6X: it is 15% smaller, and
  any polynomial exponent meets the goal. The declaration-level scan gives:

  | chain | decls | lines used | modules |
  |---|---|---|---|
  | `mutationAcyclic_in_P` (272) | 4,323 | 47.3k | 229 |
  | `mutationAcyclic_in_P_N6X` (65) | 5,323 | 55.8k | 290 |

  The module-level closures are much larger: 80k / 114k lines.
* **Estimated size of the port: 55–65k new Lean lines.** That is a program for several agents over weeks, not
  one session. It splits into milestones that each end in a complete, unconditional theorem (§5).
* **The two biggest risks.**
  * **(L) Speyer–Thomas Thm 1.4 for skew-symmetrizable `B⁰`.**
    * It is published: [ST] treats valued quivers (species) throughout.
    * Our Lean proof `ST/` uses quiver representations over a field. It must be re-done for K-species, about
      10–13k lines. This is engineering and needs no new mathematics. The Mathlib gaps are finite subfields and
      tensor products over subfields.
    * The folding alternative needs Demonet's persistence of admissibility under orbit mutations. Its only known
      proof is categorical, so it counts as (N), research-level as a combinatorial statement. Not recommended.
  * **(N) The norm-2 / even-lattice arguments of the polynomial descent.** These are the pattern lemma, the PD/PSD
    play bounds, the affine macro and the real-root test.
    * Roots of a symmetrizable system have norms `2d(β)`, and pairings reach `±2, ±3` already in finite type.
    * In twisted affine type, norm plus coroot-integrality does not characterize real roots. In
      `A_{2l}^{(2)}`, `α + (2r+1)δ` with `α` long passes both tests but is not a root.
    * These are classical facts, but each needs a new classification-free proof. None looks research-level. The
      pattern lemma's constant changes; it still looks bounded independently of `d` (§4.3).
* **Things that make it cheaper than feared.**
  * Sign-coherence for skew-symmetrizable `B` is proved: `SignCohSym.rootSC_of_isSymz`.
  * The NZ formula `D B_t = C_tᵀ (D B⁰) C_t` is essentially there: `SignCohSym.exchange_ofS`, a few-line corollary.
  * `cartan B` (`2`, `−|b_ij|`) is already the right GCM `A`.
  * `reflMat (cartan B) (simple i)` is already the right simple reflection `x ↦ x − (Ax)_i e_i` for non-symmetric
    `A`, so `IsRealRoot (cartan B)` is the right set of real roots.
  * The arithmetic, linear algebra, Perron–Frobenius and cost layers are generic (about 4.4k lines). They can be
    reused without copying.
  * We have our own proof of Theorem P / `neville_fn` (Seven's chordless cycles plus `seedOrder`). It generalizes,
    so we never cite Neville–Thomas's unpublished paper.

## 1. Target statement and conventions

```lean
-- lean/QuiverMutation/Skew/DecideFinalS.lean
theorem mutationAcyclic_in_P_S {n : ℕ} (d : Fin n → ℤ) (B : Mat n) (hB : SignCohSym.IsSymz d B) :
    ((decidePolyS B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyS B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ K
```
* `IsSymz d B := (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)` comes from `SignCohSym/Sym.lean`. Mutation
  invariance (`IsSymz.mutate`, `.mutateSeq`) is already there.
* The decider reads only `B` and computes its own symmetrizer. On each component, `d` is fixed by a spanning tree:
  `d_j = d_i |b_ij| / |b_ji|`. Clearing denominators gives `size d ≤ n·(size β + 1)`, where `β = maxAbs B`. So the
  cost is polynomial in the bit size of `B` alone, which is stronger than polynomial in `size B + size d`.
* `Basic.lean` is reused unchanged: `mutate` is the Fomin–Zelevinsky formula, and `IsAcyclic`, `MutationAcyclic`
  and `relabel` make no skewness assumption.
* **Root-datum conventions** (new; prefix or suffix `S`):
  * `A = cartan B`, which is non-symmetric now.
  * `DA := symz d B = diagonal d * cartan B`, which is symmetric with `(DA)_ii = 2d_i` and `d_i ∣ (DA)_ij`.
  * The form is `(x,y) := bil (symz d B) x y`.
  * For a real root `β`: `d(β) := (β,β)/2 ∈ {d_i}`, the coroot functional is `⟨β^∨,x⟩ := (β,x)/d(β) ∈ ℤ`, and
    `s_β x = x − ⟨β^∨,x⟩ β`.
  * Design choice: state the generic layers for a "symmetrizable form" `S` (symmetric, `S_ii = 2d_i`,
    `d_i ∣ S_ij`). The skew-symmetric library is then the case `d ≡ 1`.
* **Companion** (Neville–Thomas's `U_B`, here defined and proved by us): `companionS d B` has `d` on the diagonal,
  `−d_a b_ab` above it and `0` below. Then `Uᵀ − U = DB` and `U + Uᵀ = DA` (upper-labelled case). `U` is the Euler
  form of the species.
* **Coxeter element.** `Φ_U = −U⁻¹Uᵀ = s_1⋯s_n` is **integral**: `d_i ∣ (U+Uᵀ)_ij`, so each `s_i` is integral. The
  characteristic polynomial, the Liouville bounds and the exact oracle are therefore reused verbatim.

## 2. What the skew-symmetric chain uses (declaration level, `mutationAcyclic_in_P`)

| group | used lines | modules (largest) |
|---|---|---|
| I: ACCEL-R, UG, root test, affine macro | 13,548 | `Affine/` 5.6k, `UGPattern` 1.3k, `RootTest*` 1.2k, `Accel*` 3.4k, `UG*` 1.2k, `CapsClosed` 0.5k |
| C: Speyer–Thomas + certificate | 6,610 | `ST/` 6.5k |
| E: Theorem P / SELECT | 6,193 | `SevenCycles` 0.9k, `SelectCost` 0.8k, `SelectLambda` 0.7k, `Wiggle` 0.65k, `SelectPass` 0.5k, `ArrowIneq` 0.45k, `FlipMoves`, `SeedOrder`, `LeftEnd`, `AnyClass`, `PerronFlip` |
| G: chambers, descent, caps theory | 4,667 | `Comb/` 1.9k, `GenSection` 1.0k, `GenPSet`, `PsiLink`, `Gstar`, `KBound`, `NuBound` |
| A: core, components, exact arithmetic, linear algebra, PF (generic) | 4,408 | `LinAlg/` 0.9k, `Exact*` 0.9k, `PerronFrobenius`, `DominantLimit`, `Liouville*`, `DecideComp` |
| D: UNIT branch (finite/affine) | 3,483 | `Unit*` 2.9k, `GripExists`, `MakeSource`, `Arbor` |
| F: spectral data, Perron, wildness | 3,077 | `RingelCone` 1.2k, `BipartiteSpec` 0.66k, `WildPSD`, `WildDeg`, `Perron*`, `Spectral*` |
| B: roots, Weyl, Kac, NZ, G-matrices | 1,971 | `Kac` 0.54k, `IgusaSchiffler` 0.29k, `CoxConj`, `DualRoots`, `Weyl`, `GMat`, `NZ` |
| J: wild decider assembly + cost | 1,772 | `DecideWild*` |
| H: certificate stage | 1,529 | `DecideWildCert` 0.66k, `CertStage` 0.58k, `TheoremA`, `Checker` |

666 of the 4,323 declarations have `IsSkew` in their type. The rest are generic in form (they use `bil S`,
`reflMat S`, `S i i = 2`, …). Most of those still assume norm 2, so they are not reusable as they stand.

## 3. Ingredient audit

Classes: **G** holds verbatim, `d` is only bookkeeping (reuse, or a thin wrapper); **S** symmetrized restatement,
same proof in substance (copy with suffix `S`); **N** new mathematics; **L** literature input. The last column is
the estimated number of new Lean lines.

| # | ingredient | Lean (skew-sym) | class | what changes | new lines |
|---|---|---|---|---|---|
| 1 | mutation, relabel, acyclicity, `MutationAcyclic` | `Basic` | G | nothing (already general) | 0 |
| 2 | `IsSymz` invariance, symmetrizer computation, `size d` bound | `SignCohSym/Sym` + new | G | compute `d` per component; bit bound | 400 |
| 3 | components, closure, recursion, `compRec` | `DecideComp`, `DecideP`, `DecideTop`, `DecideConn` | G | components of `B` = components of the symmetric support | 500 |
| 4 | exact arithmetic, Berkowitz, Liouville, dominant root, adjugate | `LinAlg/`, `Exact*`, `Liouville*`, `Adj*`, `ListPoly` | G | reuse as is (integer matrices) | 0 |
| 5 | Perron–Frobenius for primitive matrices, dominant limits | `PerronFrobenius`, `DominantLimit` | G | reuse | 0 |
| 6 | real roots, Weyl group, reflections in real roots, coroots | `Roots`, `Reflections`, `Weyl` | S | coroot functional, `d(β)`, `s_β` with division; `IsRealRoot (cartan B)` reused | 600 |
| 7 | real roots are positive or negative | `Kac` | S | Kac's argument for a symmetrizable GCM (the proof uses only simple reflections and positivity) | 700 |
| 8 | NZ formula `D B_t = C_tᵀ D B⁰ C_t`, sign-coherence | `NZ`, `GMat`, `SignCohSym` | G (done) | corollary of `exchange_ofS` + `rootSC_of_isSymz`; G-matrix duality `D⁻¹GᵀD C = I` | 300 |
| 9 | **Speyer–Thomas Thm 1.4** (`speyerThomas`, both directions) | `ST/` (6.5k used) | **L** | species representations; §4.1 | 10–13k |
| 10 | Theorem A certificate soundness, checker | `Certificate`, `TheoremA`, `Checker`, `CheckRoot` | S | Gram triangular with diagonal `d`; exchange check `DB = CᵀDB⁰C` | 900 |
| 11 | Coxeter element, conjugacy, inverse, powers, dual basis | `Coxeter`, `CoxConj`, `CoxInv`, `CoxeterPow`, `DualRoots`, `FuKeller`, `ProjRoots` | S | `Φ = −U⁻¹Uᵀ` with diagonal `d` (integral); dual basis = coroots | 800 |
| 12 | Igusa–Schiffler / Hurwitz transitivity | `IgusaSchiffler`, `ST/Hurwitz*` (rep-free) | S | reflections with coroots; the proofs are Coxeter-theoretic | 1,200 |
| 13 | seed orders (`seedOrder`), proper orders, winding, wiggles, flips, **Theorem P / `neville_fn`** | `SeedOrder`, `ProperOrders`, `SevenCycles`, `Wiggle`, `FlipMoves`, `AnyClass`, `WindingOrder`, `Swap`, `LeftEnd`, `NegPattern`, `ArrowIneq` | S (from 9) | Seven's chordless-cycle argument with signs. Seven's companions were defined for skew-symmetrizable matrices; the parity/winding arguments only see signs. The NT main theorem is **not** cited (§4.2) | 4,000 |
| 14 | SELECT: `Λ(B)` element, λ₊ test, Perron sign rule, costed stage | `Select*`, `PerronFlip` | S | Perron vectors of the integral `Φ`; LP/difference constraints unchanged | 2,800 |
| 15 | UNIT branch: admissible quasi-Cartan companions, Seven uniqueness up to signs, isotropic invariant, one-vertex extension | `Unit*`, `MakeSource`, `GripExists`, `Arbor`, `SmallSeed` | S (L in the literature: Seven 2011, BGZ 2006; we prove our own) | companions `A'` with `\|a'_ij\| = \|b_ij\|`, `DA'` symmetric PSD. The guard becomes `\|b_ij b_ji\| ≤ 4` (entries ≤ 4: `A₂^{(2)}` has `(1,4)`). The game bounds keep their structure | 4,000 |
| 16 | wild ⇔ not PSD, degree-3 vertex, wild Perron data | `WildPSD`, `WildDeg`, `Axioms/FiniteType`, `BipartiteSpec` | S | PSD of `DA`. A'Campo's bipartite argument for symmetrizable (`D^{1/2}`-similar to a symmetric real matrix) | 1,400 |
| 17 | spectral data exist, Ringel's cone, `ρ > 1` simple, `v±` | `SpectralExists`, `RingelCone`, `RingelSpec`, `Spectral`, `Perron*`, `SpectralAdj` | S (L: Ringel 1994 is for GCMs) | the cone argument with the `DA` form | 2,200 |
| 18 | functionals, Tits cone, sections and slice chambers, positive systems, standard chamber, `nostuck`, transport, genericity | `Functional`, `GenSection`, `GenPSet`, `Slices`, `Q1Axis`, `StdChamber`, `Intermediate`, `NoStuck`, `Transport`, `Genericity`, `Descent*`, `Moves`, `Transjective` | S | norms `2d(β)`; reflections with coroots | 3,000 |
| 19 | class-level dynamics, tau-shift, re-rooting, inversion sets of `Φ^{±1}` | `Comb/` | S | same | 2,200 |
| 20 | caps and beacon: `ψ`-link, `K`-bound, `ν`-bound, `gstar`, `gset`, sizes | `PsiLink`, `PsiBound`, `KBound`, `NuBound`, `NuTransport`, `Gstar`, `Gset`, `Sizes`, `Bounds`, `CapsClosed`, `AccelCaps`, `AccelEntry` | S | `d`-ratios `≤ β^{n−1}` enter the bounds polynomially in bit size (logarithms only) | 2,200 |
| 21 | **pattern lemma** (non-PSD ⇒ witness on ≤ 10 nodes, entries ≤ 231) and gap lemma | `UGPattern`, `UGCharge` | **N** | §4.3 | 2,500 |
| 22 | **PD plays are short; affine root classes, shears, the affine macro** | `UGFinitePlay`, `Affine/` | **N** (classification-free reproofs) | §4.4 | 7,500 |
| 23 | UG strategy and count, ACCEL-R validity, reductions, termination, computable ACCEL-R | `UGStrategy`, `UGRel`, `Accel*` | S | numbers game on a symmetrizable GCM (Mozes); `p_i h_i` heights | 4,500 |
| 24 | **real-root test** (gap lemma, terminal acceptance, progress) | `RootTest*` | **N** | §4.5 | 1,800 |
| 25 | certificate stage, doubling search, Neumann inverse | `CertStage`, `DecideWildCert`, `Gset` | S | `U` has diagonal `d`: the triangular solve is over `ℚ` with denominators `∏ d_i`, or use the integral dual basis | 1,500 |
| 26 | wild decider assembly, costs, closed-form bounds, final theorem | `DecideWild*`, `SelectCost`, `DecideFinal` | G/S | bookkeeping; the exponent stays similar (an extra `n·size β` from `size d`) | 2,500 |
| | **total** | | | | **≈ 55–65k** |

Notes on the expected table of `docs/skew-symmetrizable/PLAN.md` §3.1:
* "blocking cycles, `RadAt`, pivot companion, `DForm`: S" is confirmed (row 15).
* "order selection Λ / Theorem P: L" is downgraded to **S**, because our own Lean proof generalizes (§4.2).
* "certificates: L" splits in two. The certificate algebra is S (row 10). Its correctness rests on Speyer–Thomas
  for species, which is L and published (row 9).
* "spectral: S" is confirmed. Perron–Frobenius for species is covered by our Ringel-cone proof (row 17).
* "pattern lemma: N" is confirmed. The constant stays independent of `d` (§4.3).
* "ACCEL-R: S/N" refines to: UG and ACCEL-R are S (row 23); the PD plays and affine macro are N (row 22).
* "root test: N" is confirmed, with the twisted-affine caveat (§4.5).

## 4. Routes for the (L) and (N) items

### 4.1 Speyer–Thomas for species (row 9; L; the single largest block)

* **Statement** (`speyerThomasS`): for `IsSymz d B⁰`, upper labelled, and `v : Fin n → Vec n`, the two sides below
  are equivalent.
  * Left: `∃ ks ℓ, ∀ a, (seedOf B⁰ ks).cvec (ℓ a) = v a`.
  * Right, the three conditions:
    1. every `v a` is a real root, `IsRealRoot (cartan B⁰)`;
    2. same-sign pairs have `(v a, v b) ≤ 0` in the `DA` form;
    3. there is an order `τ`, positives first, with `reflProdS (v ∘ τ) = coxeterS B⁰`.
  * This is [ST, Thm 1.4] for valued quivers (§3 of arXiv:1203.0277 is written for species throughout).
* **Lean route.** Copy `ST/` with K-species replacing quivers. Everything above the representation layer is
  unchanged in structure: noncrossing families, mutation of exceptional pairs, the "only if" induction, braid
  lifting, the descent lemma (`docs/st-formalization/descent.md`).
  1. *Species over a finite field.*
     * `k = 𝔽_p`, `K = GaloisField p L` with `L = ∏ d_i` (or the lcm). The size is irrelevant: this is only an
       existence proof.
     * `F_i = {x : x^{p^{d_i}} = x}`, of degree `d_i`.
     * `E_ij = {x : x^{p^{lcm(d_i,d_j)}} = x}`, which contains `F_i` and `F_j`.
     * `M_ij = E_ij^{c_ij}` with `c_ij = d_i|b_ij| / lcm(d_i,d_j) ∈ ℕ`. The divisibility holds because
       `d_i|b_ij| = d_j|b_ji|` is divisible by both `d_i` and `d_j`.
     * Then `dim_{F_i} M = |b_ij|` and `dim_{F_j} M = |b_ji|`.
  2. *Representations.*
     * The data are F_i-spaces `X_i` and F_j-linear maps `E_ij ⊗_{F_i} X_i → X_j`; equivalently, by adjunction,
       F_i-linear maps `X_i → Hom_{F_j}(E_ij, X_j)`, so no tensor product over a non-central ring is needed.
     * `Hom` and `Ext¹` are the kernel and cokernel of Ringel's map, as in `ST/Rep.lean`, and are k-spaces.
     * Rank–nullity gives the Euler form `⟨x,y⟩ = Σ d_i x_i y_i − Σ_{i<j} d_i b_ij x_i y_j = xᵀ (companionS d B⁰) y`.
  3. *Exceptional objects.*
     * `End(X)` is a division ring of k-dimension `d(dim X)`. This replaces `hom(X,X) = 1`.
     * `Hom(X,Y)` is a free `End(X)`-module, so the universal maps in `lmut`/`rmut` use `X^{p}` with
       `p = dim_{End X} Hom(X,Y) = ⟨(dim X)^∨, dim Y⟩`. This is the only place where the class formula changes.
  4. Port `SubRep`, `LES`, `Ext1`: snake lemma, Happel–Ringel mono-or-epi, Riedtmann–Schofield, [ST, L 4.1]. The
     arguments are category-theoretic, with k-dimensions in place of counts.
* **Mathlib needs.**
  * Subfields of `GaloisField`: their cardinality via roots of `X^{p^d} − X`.
  * Modules over intermediate fields, with `IsScalarTower`.
  * Freeness over division rings, which is available (`Module.Free` over a `DivisionRing`).
* **Size and risk.** 6.5k → about 10–13k lines. There is no mathematical risk. The engineering risk is
  medium-high (heavier typeclass terrain). A dedicated agent should do it.
* **Rejected alternative: folding.**
  * Every acyclic `B⁰` with integer `d` is the folding of an acyclic quiver `Q̃` with a `ℤ/L` action. The orbits are
    `O_i ≅ ℤ/d_i`, and there are `c_ij` copies of one pair-orbit between `O_i` and `O_j`.
  * Orbit mutation folds to mutation, provided "admissibility" holds before each step: for `v ∈ O_i`, all `b̃_vw`
    with `w ∈ O_j` have the same sign. This is checked: it implies that there are no arrows inside an orbit
    afterwards. The frozen/coefficient part is automatic from sign-coherence of `Q̃`.
  * The mutable part is exactly Demonet's theorem (ART 2011), whose proof is categorical (G-equivariant cluster
    categories). A combinatorial proof would be new (N), and it is not obviously easier than the species port.

### 4.2 Theorem P (rows 13–14; S, not L)
* Our Lean `neville_fn` (`SevenCycles.lean`, `ProperOrders.lean`) is proved without categorification. It uses three
  ingredients:
  * Seven's chordless-cycle sign argument;
  * the seed order from Speyer–Thomas "only if" (`seedOrder`);
  * the c-vector companion (`UnitAdmissible`).
* All three have symmetrizable versions:
  * the c-vector companion is `S = Cᵀ(DA)C`, admissible with `|S_ij| = d_i|b_ij|`;
  * the cycle conditions only involve signs and parities;
  * the seed order comes from row 9.
* This is our own proof of Neville–Thomas's main theorem in the skew-symmetrizable case. Their paper is
  unpublished, so it is used for orientation only, never as an input.
* Risk: low–medium. The chordless-cycle combinatorics in `ArrowIneq` / `Wiggle` uses `|b_ij|` as multiplicities. It
  must be checked to use only signs, or `d_i|b_ij|`.

### 4.3 Pattern lemma and gap (row 21; N)
* **Statement.** If `DA` is not PSD on `P`, there are `K ⊆ P` with `|K| ≤ 10` and `w ∈ ℤ^K` with `wᵀ(DA)w < 0`
  and `‖w‖∞ ≤ c₀`, where `c₀` is an absolute constant.
* **Why `c₀` does not depend on `d`.**
  * If some edge has `|a_ij a_ji| ≥ 5`, there is a 2-node witness with entries `≤ 2`. Checked: in the form
    `b x² − ab xy + a y²`, take `(1,1)` when `a,b ≥ 2`, and `(1,2)` or `(2,1)` when one of them is 1.
  * Otherwise every edge has product `≤ 4`, so every edge ratio `d_j/d_i` lies in `{1/4,…,4}`. On a connected
    10-node set the minimal integer symmetrizer is then `≤ 4⁹`, and the problem reduces to finitely many weighted
    patterns.
* **Route.** Redo the classification-free minimal-non-PSD argument of `UGPattern` (17 patterns, positive vector
  `u` with `Au ≥ 0` otherwise) with weighted edges of type `(1,1), (1,2), (1,3), (1,4), (2,2)`. Expect 30–50
  patterns.
* Only the ratio `|wᵀ(DA)w| / d_min(K)` enters UG/charging, so the new constant only changes the polynomial's
  degree or constant.
* **Not research-level.** The finite-type and affine diagrams of symmetrizable GCMs are classical (Kac, Ch. 4). The
  work is a new Lean-checkable case analysis.

### 4.4 PD plays and the affine macro (row 22; N)
* **What breaks.**
  * `UGFinitePlay.Q_pair`: distinct nonnegative norm-2 vectors pair in `{−1,0,1}`.
  * `Affine.card_classes_le`: the cubics `L³ − L`.
  * `Affine.shear`: `s_u s_{u+kδ} x = x − k(u,x)δ` for `(u,u)=2`.
* **Symmetrizable replacements.**
  * Positive roots in PD type pair (coroot-normalized) in `{−3,…,3}`. Replace `L³ − L` by
    `L(L²−1)(L²−4)(L²−9)`: the counts stay polynomial, with a higher degree.
  * Shear: `s_u s_{u+kδ'} x = x − k⟨u^∨,x⟩ δ'`, where `δ'` is the null root scaled by `d(u)`-dependent factors.
  * In twisted affine type the root strings `u + ℤδ` are `u + m_u ℤ δ` with `m_u ∈ {1,2,3}`. The macro must use
    the right period. Computing `m_u` by a bounded check is our proposal; the step is not classical.
* `AffData.of_connected` (connected PSD singular ⇒ positive null vector) is S: Perron–Frobenius on `DA`.
* Risk: medium. Twisted types (`A_{2l}^{(2)}` especially) need a careful classification-free proof.

### 4.5 Real-root test (row 24; N)
* The gap lemma and progress go through as S, with the constant from §4.3.
* **Terminal acceptance changes.** On a connected PSD support, "nonnegative with norm `2d_i`" no longer implies a
  real root. New criterion: norm `2d_i`, plus coroot integrality, plus (affine supports) the residue condition
  `x ≡ α (mod m_α δ)`. Decide it by reduction modulo `δ` to the finite subsystem of a node with `δ`-coefficient 1;
  such a node exists in every affine type, a classical fact that we must prove.
* **Possible simplification, to examine in Phase 2.**
  * The checker may not need a root test. In the certificate stage the vectors arise from the final simple roots by
    reflections in basis vectors, so they are real roots by construction.
  * Soundness only needs the final certificate, though. Carrying a trace would make the certificate longer.
  * Keep the root test unless the reflection-trace argument fits Theorem A cleanly.

### 4.6 Seven / BGZ (row 15)
* The published results (Seven, TAMS 2011, "semipositive symmetrizable"; BGZ, J. LMS 2006) are not inputs.
* The library proves its own versions from the c-vector companion. They generalize once row 9 holds.
* The guard bound changes from 2 to 4.

### 4.7 Spectral (rows 16–17)
* Ringel's cone argument is linear algebra on the Coxeter transformation and the symmetric form. It is S with `DA`.
* A'Campo (bipartite) uses that `Φ` is `D^{1/2}`-similar to a symmetric real situation. Do this either over `ℝ`, or
  directly with the `DA` form.

## 5. Milestones

Each milestone ends in an unconditional, standard-axiom theorem.

| M | content (rows) | headline theorem | new lines | depends |
|---|---|---|---|---|
| M0 | 2, 6, 7, 8, 11 (part): symmetrizable roots, coroots, Kac positivity, NZ corollary, companion `U` with diagonal `d`, integral Coxeter | `realRootS_nonneg_or_nonpos`, `exchange_eq_cT_mul_mul_cS`, `coxeterS_eq` | 2.5k | — |
| M1 | 9, 12: Speyer–Thomas for species | `speyerThomasS` | 11–14k | M0 |
| M2 | 10: certificates | `CertificateS.Valid.mutationAcyclic` | 1k | M1 |
| M3 | 13–20: Theorem P, SELECT, UNIT, spectral, chambers, caps | `thmP_S`, `decideUnitCS_iff` (finite/affine part of the decider, already polynomial), `spectralDataS_nonempty` | 22k | M0, M1 |
| M4 | 21–24: pattern lemma, UG, ACCEL-R, affine macro, root test | `ug_relS`, `accelPolyS`, `rootTestCS_iff` | 17–20k | M0 (math), M3 (assembly) |
| M5 | 25–26: certificate stage, wild decider, cost, final | **`mutationAcyclic_in_P_S`** | 4k | all |

* **Parallelism.**
  * M1 (species), the M4 combinatorics (§4.3–4.5) and the M3 Theorem-P port only meet through `speyerThomasS` and
    the root-datum API of M0. Three agents can work at once after M0.
  * Before M1 lands, M3 lemmas may take ST's two directions as hypotheses inside internal lemmas only. No such
    lemma is reported as a result, and the final theorem discharges them (COMMON rule 4).
* **Intermediate payoffs.** `decideUnitCS` (finite/affine skew-symmetrizable, polynomial) needs only M0 + M1 + the
  UNIT part of M3. `speyerThomasS` itself is a citable formalization: as far as we know, the first of ST for species.

## 6. Risks (ranked)

1. **M1 engineering.** Species in Mathlib means finite subfields and modules over intermediate fields. Mitigation:
   * keep everything concrete (subspaces of `K`, adjunction form instead of tensors);
   * build the Euler-form layer (`ST/Rep`) first as a spike of about 1k lines.
2. **Twisted affine root strings** (§4.4–4.5). This needs a classification-free proof that affine root strings have
   period `m ∈ {1,2,3}`, plus the node with `δ`-coefficient 1. Mitigation: write the paper proof first, in
   `docs/formalization-survey/skew/AFFINE-S.md`.
3. **Pattern lemma case explosion** (§4.3). Mitigation: a script-assisted enumeration of minimal non-PSD weighted
   patterns, followed by a classification-free proof shaped like `UGPattern`.
4. **Hidden uses of `|b_ij|` as a multiplicity** in E/G (`ArrowIneq`, `Wiggle`, `GenSection`), where the
   symmetrizable version needs `d_i|b_ij|`. These are found and fixed while copying. Low risk.
5. **Scale.** About 60k lines is comparable to the whole skew-symmetric P-time effort.

## 7. Phase 2: what SKEW does first

1. **M0** in `Skew/`: `RootsS.lean`, `KacS.lean`, `NZS.lean`, `CompanionS.lean`.
2. The **M1 spike**: species over `GaloisField`, representations, Ringel's map, the Euler formula
   (`Skew/ST/RepS.lean`). Then continue M1, unless the coordinator assigns M1 to a separate agent. In that case,
   continue with the §4.3–4.5 paper proofs and the M4 combinatorics.

## 8. Interfaces for parallel agents (fixed after M0, 2026-12-08)

### 8.1 M0 API (built: `lean/QuiverMutation/Skew/`, standard axioms, `CheckAxioms.lean`)

| file | declarations (namespace `QuiverMutation.Skew`) |
|---|---|
| `RootsS.lean` | `symz d B` (`= D · cartan B`), `symz_symm`, `bil_symz_comm`, `symz_diag`, `dvd_symz`; `rS B i` (`= Kac.r (cartan B) i`), `rS_mulVec`, `rS_rS`, `bil_symz_r`, `bil_symz_r_left`, `bil_symz_prod`; `realRoot_symz` (`(v,v) = 2d_i` and `d_i ∣ (v,x)`), `rootLen`, `realRoot_rootLen`, `realRoot_rootLen_pos`, `realRoot_rootLen_dvd`, `realRoot_bil_self`; `corow`, `reflMatS d B v`, `reflMatS_mulVec` (`s_v x = x − ((v,x)/d(v)) v`), `reflMatS_simple`, `rS_mul_reflMatS_mul_rS`, `reflMatS_eq_prod`, `realRoot_prod`, `realRoot_reflMatS`, `bil_symz_reflMatS`, `reflMatS_self`, `realRoot_ne_zero`, `realRoot_neg` |
| `UnfoldS.lean` | **`realRootS_sign`** (Kac positivity). Unfolding toolkit for qualitative transfer from the symmetric library: `At d B : Mat (NN d)` (symmetric GCM, `isCartanLike_At`, `At_neg`), `phi`, `At_mulVec_phi`, `orbProd_phi`, `liftW`, `prod_liftW_phi`, rotation `Rr`, `Pvec`, `liftW_Pvec` |
| `CompanionS.lean` | `companionS d B`, `companionAtS d B σ` (`= companionS (d ∘ σ) (relabel σ B)`), `companionS_one`, `transpose_sub_companionS` (`Uᵀ − U = Om d B`), `symz_eq_companionS_add` (upper labelled), `mul_reflProd_simple_gen`, **`companionS_mul_coxeter`** (`U₀ Φ = −U₀ᵀ`, `Φ = coxeter B⁰`), `coxeterS_preserves`, **`exchange_eq_cT_mul_mul_cS`** (`D B_t = C_tᵀ D B⁰ C_t`), `om_seed_eq_companionS` |
| `STStmtS.lean` | `reflProdS`, `reflProdS_simple` (`= coxeter B`), **`SpeyerThomasS d B⁰ : Prop`** (statement of [ST, Thm 1.4] for valued quivers; M1 proves it for `IsSymz d B⁰`, `UpperLabelled B⁰`) |

Reused unchanged from the library: `Mat`, `mutate`, `mutateSeq`, `relabel`, `UpperLabelled`, `IsAcyclic`,
`MutationAcyclic`, `cartan`, `IsRealRoot`, `Kac.r`, `Kac.prod`, `coxeter`, `seedOf`, `cvec`, `SameSign`, `Nonneg`,
`Nonpos`, `IsConnected`, `IsWild`/`coxPoly` (spectral, generic), `InLambda`/`wind`/chordless cycles (sign-pattern
only), `SignCohSym.IsSymz`, `SignCohSym.Om`, `Costed`.

### 8.2 M1 (owner: SKEW; `lean/QuiverMutation/Skew/ST/`)
* **Headline:** `speyerThomasS : IsSymz d B⁰ → UpperLabelled B⁰ → SpeyerThomasS d B⁰`.
* **Corollaries** (`Skew/CertS.lean`):
  * `CertificateS.Valid.mutationAcyclic`. A certificate is `(B⁰, r, σ)` such that:
    * `IsSymz d B⁰` and `UpperLabelled B⁰`;
    * ST conditions (1)–(3);
    * `Om d B (σ a) (σ b) = r a ⬝ᵥ (Om d B⁰ *ᵥ r b)`.
  * `seedOrderS`.

### 8.3 M3 (proposed owner: new agent; `lean/QuiverMutation/SkewP/`, docs `docs/formalization-survey/skew-p/`)
Port with suffix `S`, mirroring the library theorem in brackets. Until M1 lands, statements that need ST take
`(hST : SpeyerThomasS d B⁰)` as an explicit hypothesis. They are instantiated with `speyerThomasS` before
reporting (COMMON rule 4).

| statement | mirrors |
|---|---|
| `seedOrderS (h : IsSymz d B⁰) (hup) (hST) ks : ∃ σ, (∀ a b, bil (companionS d B⁰) (c (σ a)) (c (σ b)) = companionAtS d (seedOf B⁰ ks).B σ a b) ∧ StOkS …` | `seedOrder` |
| `neville_fnS (h) (hup) (hST) ks : ∃ o, (gram identity as above) ∧ InLambda (seedOf B⁰ ks).B o` | `neville_fn`, `thmP` |
| `spectralDataS_nonempty (h) (hup) (hconn : IsConnected B⁰) (hwild : IsWild B⁰) : Nonempty (SpectralDataS d B⁰)` (no ST; Ringel cone with `symz`, or by unfolding) | `spectralData_nonempty` |
| `decideUnitCS` (guard: `\|b_ij\| ≤ 4`, `\|b_ij b_ji\| ≤ 4`) with `decideUnitCS_sound (h : IsSymz d B) : … = true → MutationAcyclic B` (no ST) and `decideUnitCS_complete (h) (C : CompSysS d B) : … = true`; `compSysS_of (hST)` for inputs mutation-equivalent to a connected upper-labelled `Q₀` with `symz d Q₀` PSD | `decideUnitC_*`, `compSys_of` |
| `select_stageS` (candidates, `SeedHypsS`, the λ₊ test) | `select_stage` |
| chamber/caps layer (rows 18–20), `TheoremA_S`, `certStageCS_sound`/`_complete` | as in §3 |

### 8.4 M4 (proposed owner: new agent; `lean/QuiverMutation/SkewUG/`, docs `docs/formalization-survey/skew-ug/`)
* This milestone is pure combinatorics of symmetrizable GCMs: no cluster theory and no ST.
* The setting: `A : Matrix ι ι ℤ` with `A i i = 2`, `A i j ≤ 0` (`i ≠ j`), symmetrizer `d : ι → ℤ` (`d > 0`,
  `d i * A i j = d j * A j i`), and the form `Q_D x y = xᵀ (D A) y`.

| statement | mirrors |
|---|---|
| `pattern_lemmaS`: `¬ PSDon (D A) P → ∃ K ⊆ P, K.card ≤ 10 ∧ ∃ w, supp w ⊆ K ∧ (∀ i, \|w i\| ≤ c₀) ∧ Q_D w w < 0`, with `c₀` an absolute constant (to be found; §4.3) | `pattern_lemma` |
| `sign_coherentS`, `card_leS`, `play_lengthS`: on PD `D A`, the nonneg real roots (vectors with `Q_D x x = 2 d_i` in the `W`-orbit) pair in `{−3,…,3}`, there are `≤ C r²` of them, and plays are `≤ C r²` long | `UGFinitePlay.*` |
| `AffDataS.of_connected`, `shearS`, `root_string_periodS`: connected PSD singular `D A` has a positive null root `δ`; for a real root `u`, `{k : u + kδ real} = m_u ℤ`, `m_u ∈ {1,2,3}`; and `s_u s_{u+m_uδ} x = x − m_u ⟨u^∨,x⟩ δ` | `Affine.Classes` |
| `realRoot_of_psd_connS` (the corrected terminal criterion), `psdOn_of_smallS`, `progressS`, `rootTestCS_iff` | `RootTest.Math`, `rootTestC_iff` |
| `ug_relS` (the UG count for the numbers game on a symmetrizable GCM) | `ug_rel` |

The M4 agent picks the exact Lean forms. The deliverable contract is the semantic content above, plus
`#print axioms` clean.

**M4 interface as built (SKEWUG, 2026-12-08; deviation from the table above).**
* `pattern_lemmaS` delivers a **column-sum witness**, not a negative-norm vector:
  `SkewUG.pattern_lemmaS (h : SGCM A d) P (hP : ¬ PSDon (DA A d) P) : ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧
  ∃ v, UGCharge.Witness A K v 2310` (`1 ≤ v_i ≤ 2310` on `K`, `Σ_{i∈K} v_i a_ij ≤ -1` for `j ∈ K`). This is
  the form consumed by UG charging and the root test. Constants 10 / 2310 are independent of `d`. Proof by
  unfolding to the symmetric `UGPattern.pattern_lemma` (no new case analysis).
* Setting: `SkewUG.SGCM A d` (`SkewUG/Unfold.lean`) over any `Fintype ι`; `DA A d = D·A`.
* UG: `SkewUG.RelS.Step A S` fires with `A` and tests PSD with `S` (use `S = DA A d`, i.e. the Gram
  matrix); `SkewUG.RelS.ug_relS`. In the decider: positions `p_σ = ⟨σ^∨, y⟩`, firing matrix
  `A_{τσ} = (τ,σ)/d(τ)`.

## 9. M1 spike result (2026-12-08): feasible, foundation built

`lean/QuiverMutation/Skew/ST/RepS.lean` (346 lines, standard axioms) builds the representation layer of the
species port.

**Definitions.**
* `SpeciesS k n` is an abstract k-species: vertex fields `F i ⊇ k`; arrows `p` with fields `E p` containing
  `F (src p)` and `F (tgt p)`.
* `RepS S`: `F i`-spaces `X.V i`, with `X.arr p : E p ⊗[F src] X_src →ₗ[F tgt] X_tgt`.
* Ringel's map `deltaS`. It uses `tens1 p f = (AlgebraTensorModule.lTensor E E f).restrictScalars (F tgt)` and is
  `k`-linear.
* `HomSpS` / `ExtSpS` are its kernel and cokernel; `homDimS` / `extDimS` are their k-dimensions.

**Theorems.**
* **`euler_generalS`**: `hom − ext = Σ [F_i:k] x_i y_i − Σ_p [E_p:k] x_src y_tgt`.
* **`eulerS`**: for a species realizing `(d, B⁰)`, `hom − ext = bil (companionS d B⁰) x y`.
* **`exists_realizing`**: every upper-labelled `IsSymz d B⁰` is realized over `ZMod 2`. Take
  `F i = GaloisField 2 d_i` and `d_i b_ij / lcm(d_i,d_j)` arrows with `E = GaloisField 2 (lcm)`. The embeddings come
  from `FiniteField.nonempty_algHom_of_finrank_dvd`; the scalar towers hold because ring maps out of `ZMod 2` are
  unique.

**Typeclass terrain.**
* Mathlib finds `Module F' (E ⊗[F] X)`, `Module k (E ⊗[F] X →ₗ[F'] Y)`, `IsScalarTower F' E (E ⊗[F] X)` and the
  scalar towers on Hom spaces automatically.
* Two things had to be supplied by hand:
  * `SMulCommClass (F tgt) (F src) (E p)`, one line;
  * `FiniteDimensional (F tgt) (E ⊗ X)`, by `Module.Finite.trans E`.
* No blockers so far.

**Remaining M1 layers**, in port order, with the new ingredients each needs:
1. `SubRepS` (kernels, cokernels, images): flatness of `E` over `F src` (`Module.Flat`, lTensor injective) and right
   exactness of `⊗`.
2. `LESS` (snake lemma): unchanged in substance.
3. `Ext1S`: Happel–Ringel and Riedtmann–Schofield, with `End(X)` a division ring of k-dimension `d(dim X)` in place
   of `hom(X,X) = 1`.
4. `MutationS`: universal maps `X^p → Y` built from an `End(X)ᵐᵒᵖ`-basis of `Hom(X,Y)`, with
   `p = hom(X,Y)/d(X) = ⟨(dim X)^∨, dim Y⟩`. This is the one genuinely new construction.
5. `NoncrossingS`, `CanMutateS`, `OnlyIfS`.
6. `HurwitzS`: rep-free, reflections with coroots (`reflMatS`).
7. `ReachS`, `BraidS`, `DescentS` ⇒ **`speyerThomasS`**.

The estimate stays at 11–14k lines.

## Erratum (coordinator, 2026-12-08, from SKEWUG)
§4.5's terminal criterion "norm 2d_i + coroot integrality (+ residues) characterizes real roots" is **false already in
finite type**: in C₄ (α₄ long), x = (1,2,3,2) = ε₁+ε₂+ε₃+ε₄ has norm 4 = 2d₄, is coroot-integral, has connected support and
Cx ≥ 0, but is not a root (Lean `SkewUG.not_isRR_x`; coordinator re-checked in ε-coordinates). In A₂⁽²⁾ non-primitive
vectors (α₁ + δ = 2(α₀+α₁)) also pass. Replacement (SKEWUG, Lean): descent criterion `isRR_iff_desc`, completeness of
greedy descent `desc_step`, finite-type length `descent_lengthS`, affine jump `jump`/`le_of_jump`/`descent_length_box`.
