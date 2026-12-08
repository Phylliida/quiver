# Blueprint: quivers with potentials (DWZ I) and graded QP-mutation in Lean

Agent QP, 2026-12-07. Lean directory `lean/QuiverMutation/QP/`, journal `docs/formalization-survey/agents/QP.md`.

**Sources.** [DWZ] Derksen–Weyman–Zelevinsky, *Quivers with potentials and their representations I: mutations*,
Selecta Math. 14 (2008), arXiv 0704.0649 (`docs/papers/dwz-I-0704.0649/main.tex`; numbering = shared counter per
section, e.g. Prop 2.4, Def 3.2, Thm 4.6, Lemma 4.12, Thm 5.7). [AO] Amiot–Oppermann, *Cluster equivalence and
graded derived equivalence*, Doc. Math. 19 (2014), arXiv 1003.4916 (`docs/papers/amiot-oppermann-1003.4916/`),
§6.3 (graded pre-mutation, graded right-equivalence, Graded Splitting Theorem 6.6, Def 6.8). [C] Casals,
arXiv 2608.12484. EULER-NOTE = `docs/formalization-survey/fpst/EULER-NOTE.md`.

## 0. Target statements (what "done" means)

All over an arbitrary field `k` (DWZ work over any field; no characteristic assumption is ever needed), vertex set
a `Fintype` `V`, arrows a `Fintype`, gradings with values in an additive group `G` (`G = ℤ`, `r = 1` for Casals).

1. **Foundations (DWZ §2–§3).** Complete path algebra `CPA Q k` (a `k`-algebra), `𝔪`-adic filtration, closure,
   potentials, cyclic equivalence (Def 3.2), cyclic derivatives (Def 3.1), Jacobian ideal `J(S)` and Jacobian
   algebra, right-equivalence (Def 4.2). Prop 2.4 (algebra homs fixing `R` ↔ arrow data; iso iff linear part
   iso), Prop 3.3, Prop 3.5, Lemma 3.8, Lemma 3.9, Prop 3.7.
2. **Splitting (DWZ §4).** Prop 4.4, Prop 4.5, Thm 4.6 (existence with `A_triv = ∂S⁽²⁾`, `A_red = A/∂S⁽²⁾`,
   and uniqueness of both summands up to right-equivalence), Prop 4.9, Prop 4.10, Lemmas 4.7, 4.8, 4.11, 4.12.
3. **Mutation (DWZ §5).** `μ̃_k` (pre-mutation), Prop 5.1, Thm 5.2, Lemma 5.3, Cor 5.4, Def 5.5 (`μ_k` as a
   relation "is a reduced part of `μ̃_k`"), Thm 5.7 (`μ_k² ≅ id`).
4. **Graded (AO §6.3).** `G`-graded QPs (potential homogeneous of degree `r`), graded right-equivalence, graded
   trivial/reduced, AO Thm 6.6 (graded splitting, existence + uniqueness), left/right graded pre-mutation and
   mutation (AO Def 6.?/6.8, [C, Def 2.13, Rem 2.14]); **payoff**: if `(Q', W', d')` is a left graded QP-mutation
   of `(Q, W, d)` at `k` and both quivers are 2-acyclic (so they define `FPST.GradedQuiver`s `G, G'`), then
   `FPST.IsGradedMutL k G G'`; hence `E(G') = M† E(G) M`, `coker` and `det` invariant ([C, Prop 3.12]) for graded
   QP-mutation itself (EULER-NOTE Lemma 2.3 becomes a Lean theorem).

**Uniform graded development.** Every construction carries a grading `d : Q.Arr → G` and every theorem is proved
for graded QPs and *graded* right-equivalences. The ungraded DWZ statements are the special case of the zero
grading (`G = ℤ`, `d = 0`, `r = 0`): then every element is homogeneous of degree 0 and every right-equivalence is
graded. This avoids proving everything twice; AO's remark "the right equivalence constructed in [DWZ, Lemma 4.8]
is graded" becomes an actual invariant carried through the proofs (also through the uniqueness part, which AO
assert but do not prove).

**On DWZ's condition (4.2)** ("no two cyclically equivalent cyclic paths occur in `S`"): it is a normalization
of the representative, not preserved by right-equivalences or by DWZ's own normal forms; all DWZ results are
invariant under cyclic equivalence. We define QPs without (4.2) (strictly more general hypotheses) and prove a
normalization lemma `exists_canonical_rep` (every potential is cyclically equivalent to one satisfying (4.2), of the
same order/homogeneity), so existence results can also be stated with outputs satisfying (4.2). Condition (4.1)
(no loops) is part of the QP hypotheses exactly as in DWZ.

## 1. Lean design of the objects

### 1.1 Quivers and paths (`QP/Path.lean`)
```lean
structure Quiv (V : Type) where
  Arr : Type
  [instFintype : Fintype Arr] [instDecEq : DecidableEq Arr]
  hd : Arr → V        -- DWZ h(a)
  tl : Arr → V        -- DWZ t(a); arrow a : tl a → hd a
```
DWZ's convention is kept literally: a path is a word `[a₁, …, a_d]` (DWZ `a₁ ⋯ a_d`) with `tl a_p = hd a_{p+1}`,
from `tl a_d` to `hd a₁`; concatenation of words is multiplication.
`IsPath Q i w j` (recursive on `w`), `structure Path Q := (hd tl : V) (w : List Q.Arr) (valid)`, `len`,
`Path.take n`, `Path.drop n` (middle vertex computed by `midV`), `Path.comp`, `vtx i` (length 0), `ofArr a`.
`pathsLT n : Finset (Path Q)` (paths of length `< n`; finite because `Arr`, `V` are finite).
Cyclic paths (`hd = tl`, `len ≥ 1`), rotation `rot` (via `List.rotate`), orbit `orbit p : Finset (Path Q)`.

### 1.2 The complete path algebra (`QP/CPA.lean`)
`structure CPA (Q : Quiv V) (k : Type) [Field k] where coeff : Path Q → k` — the direct product
`∏_d A^d` of DWZ Def 2.2 written in the path basis (a structure wrapper so that no `Pi` instance leaks).
* additive group / `k`-module: pointwise (via `Function.Injective.addCommGroup`/`.module` on `coeff`).
* multiplication: `(f * g).coeff p = Σ_{i ≤ len p} f.coeff (p.take i) * g.coeff (p.drop i)` — a finite sum (no
  topology needed to *define* anything); `1 = Σ_i e_i`. Ring axioms: distributivity directly; associativity via the
  continuity principle below (reduce to paths) or by the triangular reindexing of double sums.
* `Algebra k (CPA Q k)`; elements `single p`, `ev i = e_i`, `arr a`.
* **Filtration (no topology library):** `M n : Submodule k (CPA Q k)` = elements vanishing on paths of length
  `< n` (this is `𝔪ⁿ` of DWZ (2.3); `M 1 = 𝔪`). `M a * M b ⊆ M (a+b)`. `trunc n f = Σ_{p ∈ pathsLT n} f p • single p`,
  `f - trunc n f ∈ M n`. Closure `cl U = {f | ∀ n, ∃ u ∈ U, f - u ∈ M n}` (DWZ (2.4)), `IsClosedSet`.
* **Continuity principle (the workhorse):** `Cont L := ∀ N, ∃ n, ∀ f ∈ M n, L f ∈ M N` for linear maps
  `L : CPA Q k →ₗ[k] CPA Q' k`. *Two continuous linear maps that agree on every `single p` are equal.*
  (Proof: coefficient `q` only sees `trunc n f`, a finite sum.) Multilinear identities (associativity, Leibniz,
  chain rule, multiplicativity of substitution) are proved by fixing all arguments but one and reducing to paths.
* **Series and limits:** `sumSeq f` for `f n ∈ M n` (coefficient `q` = finite sum over `n ≤ len q`);
  `limSeq f` for `f (n+1) - f n ∈ M (n+1)`; `limSeq f - f n ∈ M (n+1)`.
* homogeneous components: `lenComp d f` (the `A^d` component; `S⁽²⁾ = lenComp 2 S`), and for a grading
  `d : Q.Arr → G`: `pdeg p = Σ d aᵢ`, `IsHomog d g f`, `homComp d g f`.

### 1.3 Substitutions = continuous `R`-algebra homomorphisms (`QP/Subst.lean`) — DWZ Prop 2.4, Def 2.5
`structure SubstData Q Q'` : `x : Q.Arr → CPA Q' k` with `x a ∈ M 1` and `e_{hd a} (x a) e_{tl a} = x a`.
`subst x : CPA Q k →ₐ[k] CPA Q' k`, coefficient formula
`(subst x f).coeff q = Σ_{p ∈ pathsLT (len q + 1)} f.coeff p * (pathImg x p).coeff q`, `pathImg x p = x a₁ ⋯ x a_d`
(`e_i` for length 0). Lemmas:
* `subst_single`, `subst_ev`, `subst_arr`, `subst` maps `M n` into `M n`, `subst` is continuous; multiplicativity
  by the continuity principle; `subst` is continuous *in `x`* (uniform estimate, used for limits of automorphisms).
* **automatic continuity** (DWZ §2, argument before Prop 2.4): every `k`-algebra hom `ψ` with `ψ e_i = e_i` maps
  `𝔪` into `𝔪'` (via invertibility of `e_i - y` in the corner `e_i CPA e_i`, `y ∈ 𝔪`, by `sumSeq`), hence `M n`
  into `M n` (`f ∈ M n` is a *finite* sum `Σ_{len p = n} single p * g_p`), hence `ψ = subst (ψ ∘ arr)`.
* composition `subst y ∘ subst x = subst (subst y ∘ x)`; linear part `lin x : Matrix Q.Arr Q'.Arr k`
  (block-diagonal for `(hd, tl)`); change of arrows (`x a` linear), unitriangular (`lin = 1`), depth.
* **Prop 2.4**: `subst x` is bijective iff `lin x` is invertible; unitriangular ⇒ bijective via the successive
  approximation lemma ("continuous linear `L` with `L f - f ∈ M (n+1)` for `f ∈ M n` is bijective"); general case by
  composing with the change of arrows `(lin x)⁻¹` (block-diagonality of the inverse via commutation with the block
  projections). `AlgEquiv` packaging: `RightEquivMap Q Q'` = `CPA Q k ≃ₐ[k] CPA Q' k` fixing every `e_i`.
* graded substitutions: `x a` homogeneous of degree `d a` ⟺ `subst x` maps `IsHomog g` to `IsHomog g`.
* direct sums `Q ⊕ Q'` (arrows `Q.Arr ⊕ Q'.Arr`), embeddings, projection killing one summand (a substitution),
  relabelling isos along `Q.Arr ≃ Q'.Arr` compatible with `hd, tl, d`.

### 1.4 Closed subspaces and linear compactness (`QP/Closure.lean`) — DWZ Appendix (Lemmas A.1–A.6)
Instead of the duality theory of D-spaces we prove directly the one fact used, in a "level space" setting
(`X → k` with `lev : X → ℕ` having finite level sets; `CPA Q k`, products `CPA^N`, are instances):
* **Image lemma** (replaces DWZ Lemmas 9.1–9.5): if `Z` is a closed subspace and `L` a continuous linear map then
  `L '' Z` is closed. Proof (Mittag-Leffler): for `g ∈ cl (L Z)` the sets `Yₙ = {z ∈ Z | L z ≡ g mod M n}` are
  nonempty cosets; their truncations to length `< N` are nested affine subspaces of a finite-dimensional space,
  hence stabilize (Artinian: `IsArtinian.monotone_stabilizes` on the linear parts); the stable values form a
  compatible system, giving `z ∈ ⋂ Yₙ` (closedness of `Z` puts `z ∈ Z`).
* consequences: sums of closed subspaces are closed; `I f₁ + ⋯ + I f_N + C` is closed for closed `I`, where `C`
  = closure of the span of commutators (DWZ Lemma 9.6 (`lem:If`) and the proof of Lemma 9.7).

### 1.5 Potentials, cyclic equivalence, cyclic derivatives (`QP/Cyclic.lean`) — DWZ Def 3.1–Prop 3.5
* `IsPot S` (supported on cyclic paths of length ≥ 1).
* `CycEquiv S S' := S - S' ∈ cl (span {single p - single (rot p) | p cyclic})` (literally Def 3.2).
* **orbit-sum characterization:** for potentials, `CycEquiv S S' ↔ ∀ p cyclic, Σ_{q ∈ orbit p} (S - S').coeff q = 0`
  (orbit = set of *distinct* rotations — multiplicities would break in positive characteristic). Proof: orbit sums
  are continuous functionals killing `p - rot p`; conversely telescoping inside each finite orbit + truncation.
* Prop 3.5: for potentials `CycEquiv S S' ↔ S - S' ∈ C` (`C` = closure of span of commutators); the diagonal
  projection `x ↦ Σ eᵢ x eᵢ` maps commutators to sums of commutators.
* `cder a S` (`∂_a`), coefficient `(cder a S).coeff q = Σ_{r ≤ len q} S.coeff (rotate (a :: q) r)` for `q` a path
  from `hd a` to `tl a`; continuous; Prop 3.3 (`CycEquiv ⇒` equal cyclic derivatives).
* `jac S` = closure of the two-sided ideal generated by `{cder a S}` as a `TwoSidedIdeal`; Jacobian algebra
  `(jac S).ringCon.Quotient`.
* `pushRot ρ S` (push-forward along any rotation-choice map) is cyclically equivalent to `S` — the tool for all
  "replace `S` by a cyclically equivalent potential of the form …" steps (normal forms (4.5), (5.2), Thm 5.7).

### 1.6 Calculus (`QP/Chain.lean`) — DWZ Lemma 3.8, Lemma 3.9, Prop 3.7
`Δ_ξ(u) □ g` is never formed in a completed tensor product: we define directly the continuous bilinear
`boxD a u g` (`= Δ_a(u) □ g`, on paths `Σ_{p : u_p = a} u_{>p} g u_{<p}`), prove `boxD a u g ∈ cl (ideal g)`,
the Leibniz rule (3.8) and the chain rule (3.9) by the continuity principle, and Prop 3.7:
`φ (jac S) = jac (φ S)` for every right-equivalence map `φ`.

### 1.7 QPs, triviality, arrow multisets (`QP/QP.lean`)
* `structure GQP` : quiver `Q` without loops, grading `d`, potential `S` with `IsPot S`, `IsHomog d r S`.
* graded right-equivalence `GRightEquiv P P'` (AO Def; DWZ Def 4.2 for `d = 0`), refl/symm/trans; direct sum
  (`P ⊕ P'`); trivial (DWZ Def 4.3: `S ∈ A²` and `span {∂_a S} = A`); reduced (`S⁽²⁾ = 0`).
* `gArrows P : V → V → Multiset G` (degrees of arrows `i → j`); **invariance** under graded right-equivalence
  (the linear part is block-diagonal for `(tl, hd, d)` and invertible ⇒ equal block sizes — EULER-NOTE Lemma
  2.2(1)); additivity under `⊕` (Lemma 2.2(5)); **trivial ⇒ balanced**: the map `e_x ↦ ∂_x S` is a bijection
  sending block `(i,j,g)` into block `(j,i,r-g)` ⇒ `#(i,j,g) = #(j,i,r-g)` (Lemma 2.2(2)).

### 1.8 Splitting, existence (`QP/SplitExist.lean`) — DWZ Prop 4.4, Lemmas 4.7, 4.8, Thm 4.6 (existence)
Proof by splitting off **one trivial pair at a time** (induction on the number of unpaired arrows), which replaces
the rank normal form of DWZ Prop 4.4 by two elementary changes of arrows:
1. If `∂S⁽²⁾ = 0` then `S⁽²⁾ ~ 0` and `S ~ S - S⁽²⁾` is reduced (base case).
2. Otherwise there are arrows `a : j → i`, `b : i → j` (`i ≠ j`, `d a + d b = r`) with nonzero coefficient `M_{ab}` of
   the quadratic form; two elementary graded changes of arrows make `S⁽²⁾ ~ ab + S''⁽²⁾` with `a, b` not in `S''⁽²⁾`.
3. Normal form (4.5) for one pair by `pushRot` ("rotate `a` to the front, else `b` to the back"):
   `S ~ ab + a u + v b + S'`; **Lemma 4.8** (`d`-split ⇒ `2d`-split via a graded unitriangular automorphism of depth
   `d`) and **Lemma 4.7** (limit: `Φₙ = φₙ ⋯ φ₁` converges arrowwise; `Φₙ(S) - Sₙ₊₁ ∈ C` by induction; `C` closed,
   so `Φ(S) ~ lim Sₙ = ab + S'_∞`).
4. Induction on the remaining arrows inside the fixed quiver, then relabel `Q.Arr ≃ Q_t.Arr ⊕ Q_r.Arr`.
5. Dimension statement (`#arrows_t(i→j) = dim (∂S⁽²⁾)_{ij}`, `A_red = A/∂S⁽²⁾`) from the invariance of `∂S⁽²⁾`
   under right-equivalences (degree-1 part of the chain rule). Prop 4.4 follows (trivial ⇒ no reduced arrows ⇒
   standard pairs).

### 1.9 Splitting, uniqueness (`QP/SplitUnique.lean`) — DWZ Prop 4.5, 4.9, 4.10, Lemmas 4.11, 4.12
* Lemma 4.12 from the image lemma (`IJ ⊆ Σ I f_k + C`, then diagonal projection using bihomogeneity of `f_k`);
  graded version by `homComp` (closed ideals generated by homogeneous elements are graded).
* Lemma 4.11 in the form needed: for `φ(a) = a + b_a`, `b_a ∈ M (n+1) ∩ J`, `S ∈ M 3`:
  `φ S - S - Σ b_a ∂_a S ∈ (M (n+2) ∩ J)·J + C` (noncommutative telescoping `Π(aᵢ+bᵢ) - Π aᵢ = Σᵢ (Π_{l<i}(a_l+b_l)) bᵢ Π_{l>i} a_l`
  on each cyclic path, closedness for the infinite sum).
* Prop 4.10 (1) `J(S') = J(S)`; (2) the iteration `b_{k,n}` and the limit `φ₁ ⋯ φₙ`.
* Prop 4.9 via `ψ = p ∘ φ ∘ ι`, block-triangular linear part (`Matrix.det_fromBlocks_zero₁₂`), `L ⊆ J' + φ(L)`.
* Prop 4.5 (`J(S+T) = J(S) ⊕ L`, quotient iso). Thm 4.6 uniqueness: identify arrow counts (invariance of `∂S⁽²⁾`),
  trivial parts are both ≅ standard pairs, then Prop 4.9. AO Thm 6.6 = graded instance.

### 1.10 Mutation (`QP/PreMut.lean`, `QP/MutWellDef.lean`, `QP/Involution.lean`) — DWZ §5, AO §6.3
* `Q̃ = preMutQuiv Q k`: arrows `{c // not incident to k} ⊕ {(b,a) // tl b = k = hd a} ⊕ {a // hd a = k} ⊕
  {b // tl b = k}` (`[ba]`, `a*`, `b*`); gradings `L`/`R` with parameter `r` (AO Def 6.?).
* `Q̂` with arrows `Q.Arr ⊕ {a // hd a = k} ⊕ {b // tl b = k}`, embeddings `ι_A : CPA Q → CPA Q̂`,
  `ι : CPA Q̃ → CPA Q̂` (`[ba] ↦ ba`), injective on paths; `[S] := S ∘ ιPath` (coefficientwise; equals the DWZ
  substitution of `[a_p a_{p+1}]`), `μ̃_k S = [S] + Δ_k` (after rotating `S` to satisfy (5.2)).
* Prop 5.1; `ι` reflects cyclic equivalence (orbits of image paths); `ι(μ̃_k S) ~ S + (Σ b*b)(Σ a a*)`;
  Lemma 5.3 (extension `φ̂`, inverse of `C₀ + C₁` by Neumann series over `CPA`), Thm 5.2, Cor 5.4, Def 5.5.
* Thm 5.7: relabel `Q̃̃.Arr ≃ Q.Arr ⊕ C.Arr`; Steps 1–3 of DWZ (sign change, `[ba] ↦ [ba] + ba`,
  `[a*b*] ↦ [a*b*] - f(a,b)`), extraction of `f(a,b)` by `pushRot`.

### 1.11 Payoff (`QP/Casals.lean`)
`gArrows (preMutL P) = FPST.preMutDegL k (gArrows P)` (direct count); a left graded QP-mutation is, by definition,
a reduced graded QP `P'` with `μ̃^L_k P ≅_gr P' ⊕ P_t`, `P_t` trivial graded; by 1.7,
`gArrows (μ̃^L_k P) = gArrows P' + gArrows P_t` with `gArrows P_t = pairsDeg T` (`r = 1`): this is
`FPST.CancelsTo`, i.e. `FPST.IsGradedMutL k G G'`. Corollary: `euler G' = M† (euler G) M`, `coker`, `det`
invariant; sequences. Existence of `P'` from AO Thm 6.6 (so the statement is not vacuous).

## 2. Milestones and size estimates

| M | Content | Files | est. lines |
|---|---------|-------|-----------|
| M1 | paths, CPA ring, filtration, continuity principle, series/limits | Path, CPA | 1200 |
| M2 | substitutions, Prop 2.4, automatic continuity, composition, invertibility, ⊕, relabel | Subst | 1100 |
| M3 | potentials, cyclic equivalence (Def 3.2, orbit sums, Prop 3.5), ∂_a, Prop 3.3, J(S) | Cyclic | 800 |
| M4 | graded QPs, graded r.e., trivial/reduced, gArrows invariance, trivial ⇒ balanced, pre-mutation quiver/potential, **payoff** `IsGradedMutL` | QP, PreMut, Casals | 1000 |
| M5 | splitting existence (Lemmas 4.7, 4.8, one-pair induction, Prop 4.4), graded | SplitExist | 1300 |
| M6 | image lemma, Leibniz/chain rule, Prop 3.7, Lemmas 4.11, 4.12, Props 4.10, 4.9, 4.5, Thm 4.6, AO 6.6 | Closure, Chain, SplitUnique | 2000 |
| M7 | Thm 5.2 (Q̂, Lemma 5.3), Cor 5.4, Def 5.5, Thm 5.7 | MutWellDef, Involution | 1800 |

Total ≈ 9000 lines. Order: M1 → M2 → M3 → M4 (payoff early: it needs only definitions + 1.7) → M5 → M6 → M7.
Every milestone ends with `lake build QuiverMutation.QP.<File>` and `#print axioms` on its headline theorems in
`QP/CheckAxioms.lean`.

## 3. Risks / decisions
* Infinite sums are only ever handled coefficientwise (finite sums per coefficient) plus the continuity principle;
  no `TopologicalSpace` instance on `CPA` is used (the `𝔪`-adic closure is defined explicitly as in DWZ (2.4)).
* The only genuinely topological input is the image lemma (§1.4), proved by a finite-dimensional
  Mittag-Leffler argument.
* `[S]` is defined coefficientwise through the injective path map `ιPath : Path Q̃ → Path Q̂` (no partial
  word-rewriting function needed).
* If a stated DWZ/AO result turns out to need a different formulation in Lean (e.g. condition (4.2)), the
  deviation is documented here and reported to the coordinator.
