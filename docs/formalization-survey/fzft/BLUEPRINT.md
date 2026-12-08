# FZFT blueprint: Fomin–Zelevinsky finite type classification for quivers (+ BGZ)

Agent FZFT, 2026-12-07. Lean directory `lean/QuiverMutation/FiniteType/`, journal
`docs/formalization-survey/agents/FZFT.md`.

Sources (local LaTeX):
* [FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003),
  arXiv:math/0208229 — `docs/papers/fomin-zelevinsky-II-math0208229/caII.tex`.
  Numbering (arXiv): Thm 1.4 = classification (`th:fin-type-class`), Thm 1.5 = Dynkin ⇒ finite type
  (`th:finite-type-class-new`), Thm 1.8 = (i) finite type ⇔ (ii) finitely many cluster variables ⇔
  (iii) 2-finite ⇔ (iv) Dynkin data, Thm 1.9 = cluster variables ↔ almost positive roots, Thm 8.1 = 2-finite ⇒
  Dynkin (`th:2-fin-CK`), Thm 8.6 = connected 2-finite diagrams are mutation equivalent to Dynkin orientations,
  all orientations of one Dynkin diagram are mutation equivalent (`th:diagrams-fin-CK`), Lemmas 8.3/8.4,
  Props 9.1 (trees reorient), 9.3 (2-finite trees are Dynkin), 9.7 (2-finite cycles), Lemma 9.5 (crown).
* [BGZ] M. Barot, C. Geiss, A. Zelevinsky, *Cluster algebras of finite type and positive symmetrizable matrices*,
  J. LMS 73 (2006), arXiv:math/0411341 — `docs/papers/bgz-math0411341/bgz.tex`. Thm 1.1 (= FZ), Thm 1.2
  (main criterion), Props 1.3/1.4, Lemma 2.1, Prop 3.2 (companion mutation), Lemma 4.4.
* [YGA] S. Fomin, A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. Math. 158 (2003),
  arXiv:hep-th/0111053 — `docs/papers/fomin-zelevinsky-ysystems-hepth0111053/yga.tex` (Catalan numbers, Prop 3.9).
* [FWZ] Fomin–Williams–Zelevinsky, *Introduction to cluster algebras*, Ch. 5 (`docs/papers/fwz-ch45-1707.07190`).

All statements are for **skew-symmetric** `B : Mat n` (quivers). For skew-symmetric integer `B`,
`|b_ij b_ji| ≤ 3 ⇔ |b_ij| ≤ 1`, and only simply-laced Dynkin types `A, D, E` occur.

---------------------------------------------------------------------------------------------------

## 0. Statements (faithful forms)

```lean
-- FZII §8: B is 2-finite if every B' mutation equivalent to B has |b'_ij b'_ji| ≤ 3.
def TwoFiniteFZ (B : Mat n) : Prop := ∀ B', MutEquiv B B' → ∀ i j, |B' i j * B' j i| ≤ 3
def TwoFinite (B : Mat n) : Prop := ∀ ks i j, |mutateSeq ks B i j| ≤ 1        -- working form
theorem twoFiniteFZ_iff (hB : IsSkew B) : TwoFiniteFZ B ↔ TwoFinite B

inductive DynkinType | A (n : ℕ) | D (n : ℕ) | E (n : ℕ)   -- valid: A n≥1, D n≥4, E n∈{6,7,8}
def DynkinType.quiver : (T : DynkinType) → Mat T.rank       -- = FPSTData.dynA / dynD / dynE
-- Q is an orientation of the Dynkin diagram of T: skew, and the same underlying weighted graph up to relabelling
def IsOrientationOf (T : DynkinType) (Q : Mat n) : Prop :=
  IsSkew Q ∧ ∃ e : Fin n ≃ Fin T.rank, ∀ i j, |Q i j| = |T.quiver (e i) (e j)|
```

**Theorem 1 (FZII Thm 8.6 / 8.1, quivers).** For `B` skew, connected, `n ≥ 1`:
`TwoFiniteFZ B ↔ ∃ T, T.Valid ∧ ∃ Q, IsOrientationOf T Q ∧ MutEquiv B Q`;
any two orientations of the same Dynkin diagram are mutation equivalent; and the type is unique
(`MutEquiv B Q`, `MutEquiv B Q'`, `Q`, `Q'` orientations of valid `T`, `T'` ⇒ `T = T'`).
Bonus (BGZ Thm 1.1 (2)): `TwoFinite B ↔ ∃ B' , MutEquiv B B' ∧ cartan B'` positive definite.

**Theorem 2 (FZII Thm 1.8 (ii)⇔(iii), Thm 1.4/1.5, quivers).** For the coefficient-free pattern
`Laurent.cfClusOf B` (cluster variables `IsCFClusterVar B`) and for principal coefficients
(`ClusterAlg.clusOf`, `IsClusterVar B`):
(2a) finitely many cluster variables ⇒ `TwoFinite B`;
(2b) `B` mutation equivalent to a Dynkin orientation ⇒ finitely many cluster variables.
FZ's statement is coefficient-independent; we state both patterns explicitly.

**Theorem 3 (BGZ Thm 1.2, skew-symmetric).** `TwoFinite B ↔ (every chordless cycle of B is cyclically
oriented) ∧ (B has a positive quasi-Cartan companion)`, where a quasi-Cartan companion is a symmetric `A`
with `A_ii = 2`, `|A_ij| = |B_ij|` (`i ≠ j`), positive = positive definite. With Thm 2 this is BGZ's
"finite type ⇔ (4)".

**Theorem 4 (FZII Thm 1.9, YGA Prop 3.9).** For each Dynkin type: #cluster variables = `|Φ⁺| + n`,
#clusters = `∏ (h + e_i + 1)/(e_i + 1)`. Depends on (2b) plus a root-theoretic parametrization (§5).

---------------------------------------------------------------------------------------------------

## 1. Theorem 1: 2-finite ⇔ Dynkin (route and lemmas)

### Direction Dynkin ⇒ 2-finite (classification-free, Seven/BGZ companions)
`B ∼ Q₀ = T.quiver` (upper labelled). Every `mutateSeq ks B` is a relabelling of `(seedOf Q₀ ks').B`;
`cGram Q₀ ks'` is an admissible companion (`cGram_admissible`): `|S_ij| = |b_ij|`; it is positive definite
because `bil (cGram) x x = bil (cartan Q₀) (Σ xᵢcᵢ) (Σ xᵢcᵢ)` (`bil_cGram`), `Σ xᵢcᵢ ≠ 0` (`cvec_indep`) and
`cartan Q₀` is PD; PD with diagonal 2 forces `|S_ij| ≤ 1` (variant of `abs_le_two_of_psd`).
New: **PD of `cartan (dynA n)`, `cartan (dynD n)`, `cartan (dynE 6/7/8)`** by sums of squares
(`A`: `x₀² + Σ(xᵢ−xᵢ₊₁)² + x_{n−1}²`; `D`: path squares `+ x₀² + 2(x_{n−2}−x_{n−3}/2)² + 2(x_{n−1}−x_{n−3}/2)²`;
`E`: explicit rational LDLᵀ, checked by `nlinarith`/`ring`). ~250 lines.

### Uniqueness of the type
Acyclic orientations of the same tree are reflection equivalent (`CKFin.bgp`), so `MutEquiv` reduces to
standard quivers; `FPSTData.cartan_det_eq_of_mutEquiv` + `det_cartan_dynA/D/E` (`n+1`, `4`, `9−n`) and the
rank separate all valid types. ~150 lines.

### Direction 2-finite ⇒ Dynkin (new proof; replaces the FZ II §9 case analysis by the library's source game)
Strong induction on `n`. Ingredients:
1. **Restriction.** `TwoFinite` is invariant under `MutEquiv`; full subquivers (`B.submatrix f f`, `f`
   injective) of 2-finite quivers are 2-finite (mutation at vertices of `f` commutes with `submatrix`). ~200.
2. **Cycle lemma (FZII Prop 9.7 / Lemma 8.3).** A 2-finite quiver has no non-oriented chordless cycle
   (`IsChordlessCycle`, `IsFwd`, `IsBwd` of `Wiggle.lean`): induction on the length; length 3 → one mutation
   gives `|b| = 2`; length ≥ 4 → mutate at a vertex with one in- and one out-arrow (after a sink/source flip if
   the orientation alternates) and drop it. ~300.
3. **Graph lemmas.** (a) `¬ (CKFin.ugraph B).IsAcyclic ⇒ ∃` chordless cycle (shortest cycle); hence an acyclic
   2-finite quiver has a forest graph. (b) A connected graph has a vertex whose removal keeps it connected
   (Mathlib `Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`); relabel it to `Fin.last`.
   (c) A vertex with two neighbours in a connected `H` closes a chordless cycle. ~400.
4. **Induction step.** `B` connected 2-finite on `n+1` vertices, `v = last`, `H = B|Fin n` connected 2-finite ⇒
   (IH) `H ∼ T.quiver`; lift the mutations and relabel: `H = T.quiver` exactly (acyclic, PD by §1).
5. **Source game (library).** While some `z_i = b_vi > 0`: take such `i` with no strict `H`-ancestor of
   positive `z`; by `UnitBlockCycle.ancestor_cycle` + the cycle lemma, all strict ancestors have `z = 0`; mutate
   them as sources of `H` (rows/cartan unchanged: `mutate_source_row`, `mutate_source_abs`,
   `UnitGlue.rank_mutate_source`), then fire `i`. `UnitAlgo.posCount_le` (PD of `cartan H`) bounds the number of
   firings by `n³`, so the game stops with `v` a sink: `B ∼ B₁` acyclic, `B₁|H` an orientation of `T`'s graph.
   ~400.
6. **Leaf.** `B₁` acyclic 2-finite ⇒ forest (3a); `v` has exactly one neighbour `u ∈ H` (3c). By `CKFin.bgp`,
   `B₁ ∼ L(T,u) := T.quiver + arrow u → last`.
7. **Leaf classification.** `L(T,u)` is (up to relabelling/reorientation) `dynY (n+1)` or contains a forbidden
   full subquiver: `A`: `u ∈ {0, n−1}` → `A`, `u ∈ {1, n−2}` → `D` (note `dynD (n+1) = L(A_n, n−2)` exactly),
   `u ∈ {2, n−3}` → `E` (`dynE (n+1) = L(A_n, n−3)`) or `Ẽ₈ = T₁,₂,₅`, otherwise `Ẽ₇ = T₁,₃,₃`;
   `D`: `u = 0` → `D`, short arms → `E`/`D₅`/`Ẽ₈`, centre → `D̃₄`, interior of the long arm → `D̃_m`;
   `E₆, E₇, E₈`: finitely many concrete cases (explicit permutations / `decide`). ~800.
8. **Affine trees are 2-infinite (FZII Prop 9.3).** `D̃₄`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`: explicit mutation sequences
   (found by computer, checked by `decide` on concrete matrices); `D̃_m` (`m ≥ 5`): FZ's induction (mutate at
   the second vertex, delete it → `D̃_{m−1}`), parametric matrix identity. Orientation-independence via
   `CKFin.bgp` (forest property inherited by `IsAcyclic.comap`). ~500.
9. Assembly + "all orientations equivalent" (bgp) + uniqueness. ~200.

**Size of Theorem 1: ~3.5–4k lines.** No new axioms; reuses `UnitBlockCycle`, `UnitAlgoRun`, `UnitSource`,
`UnitGlue`, `UnitAdmissible`, `UnitPSD`, `UnitBase`, `CKFin.BGP`, `FPSTData.Dynkin/CartanInv`, `ConnMut`.

---------------------------------------------------------------------------------------------------

## 2. Theorem 2a: finitely many cluster variables ⇒ 2-finite (elementary)

If `B' = mutateSeq ks B` has `|b'_ij| = b ≥ 2`, alternate mutations at `i, j` after `ks`:
`z_{m+1} z_{m−1} = z_m^b P_m + Q_m` with `P_m, Q_m` monomials in the frozen cluster variables. By
`Laurent.cf_specialise` every cluster variable has a Laurent representative with **positive augmentation**
(`x, y ↦ 1`), and the exchange relation holds in `ℤ[x^{±1}]` (injectivity of `iX`). So `a_m = aug(z_m) ∈ ℤ_{>0}`
satisfy `a_{m+1} a_{m−1} ≥ a_m² + 1`; going forward or backward the `a_m` strictly increase, hence infinitely
many distinct cluster variables. Same proof for principal coefficients (`aug` on `ℤ[x^{±1}; y]`).
~500 lines (`FiniteType/RankTwo.lean`).

---------------------------------------------------------------------------------------------------

## 3. Theorem 3: BGZ criterion (skew-symmetric case)

* (⇒) 2-finite ⇒ chordless cycles oriented (cycle lemma §1.2) and `B ∼ T.quiver` ⇒ the relabelled
  `cGram` is a positive quasi-Cartan companion (§1).
* (⇐) Property `P(B)`: chordless cycles oriented ∧ positive companion `A`. Show `P(B) ⇒ P(μ_k B)`:
  - BGZ Lemma 2.1(b) (3×3 minors of a PD matrix) + oriented triangles ⇒ `A` is `k`-compatible;
  - BGZ Prop 3.2: `A' = (J−E)A(J−F)` is a quasi-Cartan companion of `μ_k B`, congruent to `A` (so PD);
  - BGZ Lemma 4.4 (simply-laced cases): a non-oriented chordless cycle in `μ_k B` gives one in `B`
    (cases 1.1, 1.2.1, 2.3) or `|b| = 2` in `B` (case 1.2.2); the "wheel" case 2 is a parity argument:
    PD companions have an odd number of positive entries on every chordless cycle (BGZ Prop 1.3, cf.
    `UnitBlock.blocking_vector`), and the sector cycles of a wheel would have an even total.
  Then every mutation of `B` has a PD companion, so `|b'_ij| ≤ 1`.
~1500 lines. Gives BGZ Thm 1.2 with condition (3) of BGZ Thm 1.1; with (2b) also with condition (1).

---------------------------------------------------------------------------------------------------

## 4. Theorem 2b: Dynkin ⇒ finitely many cluster variables — the hard part

Every known complete proof needs a **global** input:
FZII §2–5 + YGA (compatibility degree, cluster fan) + polytopality (π₁ of the exchange graph generated by
rank-2 polygons, FZII Lemma 2.1 via [CFZ]); Reading's Cambrian lattices / Reading–Speyer frameworks; the
cluster category (BMRRT, Caldero–Keller); or FWZ's type-by-type models (polygons for `A`, tagged arcs for `D`,
**computer search for `E`** — FWZ remark: "We are not aware of a simple argument"). A kernel `decide` of the
`E₈` pattern (25080 seeds, 128 Laurent polynomials with up to thousands of terms) is far out of reach.

**Proposed route (covering route), using the library's c-vector theory:**
1. `Γ` := seeds `(B_t, C_t)` (`seedOf`) modulo simultaneous column permutation. Finite: every c-vector is a
   real root of the PD form `cartan Q₀` (`cGram` diagonal 2; `CKFin.finite_of_posDefOn`). Columns of `C_t`
   are independent, so the permutation is unique.
2. Rank-2 periodicity of the cluster pattern (with principal coefficients, any rank): squares
   (`b_kl = 0`) and pentagons (`|b_kl| = 1`, `μ_kμ_lμ_kμ_lμ_k = (kl)`), with the frozen rows mutating
   tropically. ~600.
3. Green orientation of `Γ` (mutation at a positive c-vector; `cvec_signCoherent`): local confluence at every
   vertex (rank-2 shapes: square, pentagon with paths of length 2 and 3). ~500.
4. **ACYC**: the green orientation of `Γ` has no directed cycle.
5. Newman's lemma on `Γ` ⇒ every closed walk is a product of polygons ⇒ the cluster `x_t` depends only on
   the vertex of `Γ` ⇒ finitely many seeds and cluster variables. ~800.

Steps 1–3, 5 are elementary (~2.5k lines). **ACYC is the crux.** Its literature proofs are
(a) Reading's Cambrian lattice (green mutations increase a `c`-sortable element; potential = Coxeter length,
equivalently `N(t) = #{β ∈ Φ⁺ : ⟨g_{i;t}, β⟩ ≤ 0 ∀ i}`, which strictly increases along green mutations — true
in finite type but I have no direct proof), or (b) torsion classes (green mutation shrinks the torsion class;
BDP / AIR), which could build on `ST/Rep.lean` (representations, Hom, Ext¹, exceptional sequences).
Either is a large development (estimate 5–15k lines). A valid alternative global input is a polytope
realization (ABHY / deformed mesh relations): a function `h` on g-vectors with the strict tropical exchange
inequality gives the potential `Σ h(g_i) ht(c_i)` directly (I checked: it strictly decreases along green
mutations).

**Status: DONE by route C' (§4b).**

### 4a. Comparison with the synchronicity route (coordinator's suggestion, evaluated 2026-12-07)

Sources downloaded: Cao–Huang–Li, *A conjecture on C-matrices of cluster algebras*, arXiv:1702.01221
(`docs/papers/cao-huang-li-cmatrices-1702.01221/chl.tex`) — this is the "detropicalization" used by
Nakanishi; Nakanishi, *Synchronicity phenomenon in cluster patterns*, arXiv:1906.12036 (`.../19n1.tex`);
Cao–Li, *The enough g-pairs property…*, arXiv:1803.05281 (`.../caoli.tex`).

Route S = (i) finitely many `C_t` + (ii) `C_{t₁} = C_{t₂} ⇒ Σ_{t₁} = Σ_{t₂}` (CHL Thm 2.?/`mainthm`):
* (i) is easy: every c-vector `c` of an acyclic `B⁰` has `bil (cartan B⁰) c c = 2` (`cGram_admissible`,
  diagonal), and `CKFin.finite_of_posDefOn` gives finiteness for PD `cartan B⁰`. ~200 lines.
* (ii) CHL's proof: by NZ duality (`gmat_transpose_mul_cmat`, `gmatL_mul_B`) `C_{t₁} = C_{t₂}` gives
  `G_{t₁} = G_{t₂}`, `B_{t₁} = B_{t₂}`; applying the same mutations to both reduces to `G_t = I`
  (CHL Lemma `mainlem`). Then `B_t = B⁰`, `C_t = I`, so the pattern rooted at `t` has the same data; the
  separation formula gives `x_{i;t} = x_i F_i(ŷ)` and `x_i = x_{i;t} F'_i(ŷ_t)` (`F'_i` = F-polynomial of
  the reversed path, again of the principal pattern at `B⁰`), hence `1 = F'_i(y) F_i(Y(y))` with
  `Y_j = y_j ∏_l F'_l(y)^{b⁰_lj}`. **Here CHL use Laurent positivity** (`F ∈ ℕ[y]`, GHKK): then `F ≥ 1` on
  `ℝ^n_{>0}` and the identity forces `F_i = F'_i = 1`. Nakanishi's synchronicity paper lists the same inputs
  (separation formula, sign-coherence, **Laurent positivity**, duality, detropicalization); Cao–Li use GHKK
  scattering diagrams.
* Inputs vs. library: sign-coherence at the acyclic root (`NZ.cvec_signCoherent`) ✓; constant term 1 ✓
  (`repAt_of_coherent`); separation formula ✓ (`separation_formula`); NZ duality ✓. Missing:
  (a) a re-rooting transport lemma (the separation formula for the pattern started at a seed `t`, i.e. a
  ring homomorphism `ℤ[x^{±1};y] → ℚ(x,y)`, `x_i ↦ x_{i;t}`, requiring algebraic independence of `x_t`),
  ~500 lines; (b) **positivity of the F-polynomials of the principal pattern at an acyclic Dynkin `B⁰`**
  (or at least `F ≥ 1` on `ℝ^n_{>0}`). (b) is a major theorem: GHKK in general, Lee–Schiffler (combinatorial,
  ~50 pages) for skew-symmetric, Kimura–Qin for acyclic; I know no short Dynkin-specific proof, and no
  positivity-free variant of CHL's lemma (the lowest/highest-term comparisons do not close without signs).
* With (b), the potential `Φ(t) = Σ_i ht(c_{i;t}) · log x_{i;t}(1)` (strictly decreasing along green
  mutations, checked) is no longer needed: (i)+(ii) give finiteness directly.

Route C (§4) needs ACYC instead of positivity. Both cruxes are major theorems absent from the library:
positivity (Lee–Schiffler-style, est. 15–25k lines; maybe less for acyclic Dynkin via a representation-
theoretic formula, which would itself need the cluster multiplication formula) versus ACYC (Cambrian lattice
or torsion classes, est. 10–15k lines, could reuse `ST/Rep.lean`, `ST/Noncrossing.lean`). Route S's
remaining parts ((i), (a), CHL argument) are smaller (~1.2k) than route C's (~2.5k), but its crux is larger.
**Decision (provisional):** route C with ACYC, unless a short proof of positivity for acyclic Dynkin seeds
turns up while Theorems 1–3 are being formalized; the decision will be revisited then and recorded here.

### 4b. Decision and implemented route C' (FZFT2, 2026-12-07)

**Route S (synchronicity) rejected.** Its step (i) (finitely many `C`-matrices) is easy, but step (ii)
"`C_{t₁} = C_{t₂}` ⇒ same seed" (CHL Thm, Nakanishi's synchronicity, Cao–Li's enough g-pairs) needs Laurent
positivity of `F`-polynomials (GHKK, Lee–Schiffler; Kimura–Qin for acyclic): the identity
`F_i(u) F'_i(u_j ∏_l F_l(u)^{b_lj}) = 1` forces `F_i = 1` only with sign information (lowest- and highest-term
comparisons do not close without signs). Not in the library; a formalization would be a major project.

**Route C' (implemented): route C with ACYC replaced by a torsion-free-class potential.**
* Green potential (`Potential.lean`, `exists_green_potential`): for acyclic upper labelled `Q` with
  positive definite Cartan form, `Φ(C) = #{β positive root : Hom(M_{-c_j}, M_β) = 0 for every negative
  c-vector c_j}` (`M_γ` the indecomposable of dimension `γ`, Gabriel–BGP `root_and_unique_B`) strictly decreases
  along green mutations. Proof along a path with the Speyer–Thomas noncrossing family `V` (classes = c-vectors):
  under a green mutation at `k` every negative term `X_j` either stays, or (`j ∈ passSet`, so
  `Hom(X_k, X_j) ≠ 0`) is replaced by `coker(X_k^h ↪ X_j)` (still negative) or `X_j` is a quotient of `X_k^h`
  (the new term is positive); in both cases `Hom(X_j, M) = 0` follows from `Hom(X_k, M) = 0` and
  `Hom(X'_j, M) = 0` (left exactness). `c_k` itself leaves the set (`Hom(X_neg, X_pos) = 0` before, `End X_k ≠ 0`
  after). This is the torsion-theoretic proof of ACYC, here only ~300 lines on top of `ST/` and `Gabriel/`.
* Rank-2 relations (`Rank2.lean`): `μ_kμ_l = μ_lμ_k` if `b_kl = 0`; `μ_kμ_lμ_k = (k l)·μ_lμ_k` if
  `|b_kl| = 1`, for extended matrices `(B; C)` and for seeds with principal-coefficient clusters.
* Covering argument (`Covering.lean`): Newman's lemma on joint states up to relabelling ⇒ unique green normal
  form; lifting the normal-form path shows that reachable states are determined by their shadow `(B; C)`.
* Assembly (`Finite2bCore.lean`, `Finite2b.lean`): joint states (principal seed at `B⁰`, relabelled seed of
  `Q`) with `B⁰ ∼ Q`; finitely many shadows (`c`-vectors have `cGram = 2`, `finite_of_posDefOn`) ⇒ finitely
  many reachable states ⇒ finitely many cluster variables. Coefficient-free: `cf_specialise`.
* By-product: in finite type the `C`-matrix (with `B`) determines the seed (`CovHyp.sh_injective`), i.e. the
  synchronicity statement of route S, for 2-finite quivers.

## 5. Theorem 4 (counts) — status after 2b (FZFT2, 2026-12-07): NOT done

What 2b gives: reachable seeds are determined by their shadow `(B_t; C_t)` (`CovHyp.sh_injective`), and an
ordered cluster determines its `g`-vectors (`hasGVecAt_init_unique`), hence `G_t`, `C_t = (G_tᵀ)⁻¹`,
`B_t = C_tᵀ B⁰ C_t` and the seed. So **#clusters = #{reachable `C`-matrices of an acyclic Dynkin `Q`, up to
column permutation}** is within reach (~300 lines). Missing global inputs:
* **#clusters = Catalan(W)** for `A_n`, `D_n` (general `n`): needs a model of the reachable `C`-matrices
  (triangulations of an `(n+3)`-gon / tagged arcs of a punctured `n`-gon with a proof that flips = mutations), or
  the Catalan combinatorics of `W` (Speyer–Thomas: `C`-matrices = noncrossing families; counting noncrossing
  partitions of type `A`, `D`). `E₆,₇,₈`: a verified kernel BFS over `C`-matrices up to column permutation
  (833 / 4160 / 25080 classes) — feasible in principle, needs a canonical form and a correctness proof.
* **#cluster variables = |Φ⁺| + n**: needs "`g`-vectors determine cluster variables" in finite type (equivalently:
  two pairs (seed, position) with the same `g`-vector are connected by mutations avoiding that position), which is
  a global statement (the `g`-vector fan is a fan; or τ-tilting/categorification), plus a bijection of the
  `g`-vector set with `Φ_{≥-1}` (Gabriel + `g = C_Q^{-1}·dim`). Not in the library.
Estimate: 5–10k lines; a separate task.

---------------------------------------------------------------------------------------------------

## 6. Milestones and files (`lean/QuiverMutation/FiniteType/`)

| M | File(s) | Content | Size |
|---|---|---|---|
| M1 | `Basic.lean` | `TwoFinite(FZ)`, invariance under `MutEquiv`, submatrix restriction, `DynkinType`, `IsOrientationOf` | 400 |
| M2 | `Cycles.lean`, `Graph.lean` | cycle lemma; chordless cycle from a non-forest; non-cut vertex; two neighbours ⇒ cycle | 700 |
| M3 | `DynkinPD.lean`, `Unique.lean`, `DynkinTwoFinite.lean` | PD of A/D/E forms; Dynkin ⇒ 2-finite; uniqueness | 500 |
| M4 | `Affine.lean` | `D̃_m`, `Ẽ₆,₇,₈` 2-infinite | 500 |
| M5 | `Game.lean` | source game ⇒ acyclic, `H` keeps its graph, `v` a sink | 400 |
| M6 | `Leaf.lean`, `Main.lean` | leaf classification; induction; **Theorem 1** | 1000 |
| M7 | `RankTwo.lean` | **Theorem 2a** (both patterns) | 500 |
| M8 | `BGZ*.lean` | **Theorem 3** (DONE) | 1100 |
| M9 | `SeedAct`, `Rank2`, `Covering`, `Finite2bCore` | Theorem 2b steps 1–3, 5 (DONE) | 1500 |
| M10 | `Potential.lean` | ACYC replaced by the torsion-free-class potential (DONE) | 300 |
| M10b | `Finite2b.lean` | **Theorem 2b**, FZ II 1.4/1.5/1.8, BGZ finite type (DONE) | 200 |
| M11 | `Counts*.lean` | Theorem 4 (NOT done, §5) | 5–10k |

`CheckAxioms.lean` collects `#print axioms` for every headline theorem.
