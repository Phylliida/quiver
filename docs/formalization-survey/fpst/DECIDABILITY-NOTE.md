# Mutation equivalence of morsification quivers: what is proved (agent FPC, 2026-12-07)

**Sources.** [FPST] S. Fomin, P. Pylyavskyy, E. Shustin, D. Thurston, *Morsifications and mutations*,
arXiv:1711.10598 (`docs/papers/fpst-morsifications-1711.10598/fpst14.tex`; numbering of that source).
[C] R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484.
[EN] `docs/formalization-survey/fpst/EULER-NOTE.md` (agent FPA: combinatorial proof of [C, Prop. 3.12]).
[S] A. Seven, *Cluster algebras and symmetric matrices*, Proc. AMS 143 (2015) (admissible companions).
[T] Tang's undecidability theorem, `lean/QuiverMutation/Tang/Main.lean`.
Data and checks: `fpst/DATA.md`; scripts: `fpst/scripts/`; Lean: `lean/QuiverMutation/FPSTData/`.

Rule followed (COMMON rule 4): only proved statements are stated as results. Nothing below depends on the FPST
Main Conjecture; where a question is open it is said so.

## 0. Summary

1. **Simple singularities (complete, Lean).** For the quivers of all divides of real morsifications of simple
   plane curve singularities (the list of [FPST, Prop. 18.7]), mutation equivalence (up to reversal) holds iff the
   ADE types agree, and it is decided by the size and one integer (the Cartan determinant of the type). Proved in
   Lean for all `n`, with explicit mutation sequences and a mutation invariant (§3).
2. **Quasi-homogeneous singularities `x^a + y^b`, on the divides we construct (complete for the listed range).**
   Mutation equivalence ⟺ same `{a, b}`: (⇒) mirror symmetry (all `(a,b)` with `a` or `b` odd) and explicit,
   Lean-checked mutation sequences (small `μ`); (⇐) [C, Main Theorem] + the lemma that the Brieskorn polynomial
   determines `{a, b}` (§4). Lean covers the NO-direction for pairs of simple singularities (Cartan determinant).
3. **General morsification quivers.** Unconditionally: YES is recursively enumerable; NO-certificates are
   computable from `n`, `rank B` [FPST, Prop. 4.7] and, for malleable divides, from `det E(t)` / `coker E(t)`
   [C, Main Theorem] — they separate quivers of topologically different singularities whenever the integral
   monodromy modules differ. Decidability of mutation equivalence on morsification quivers is **open** (it would
   need a terminating YES-procedure for equal topological types); in general mutation equivalence is undecidable
   [T] (§2, §5).

## 1. Objects

A divide `D` and its A'Campo–Gusein-Zade diagram `AΓ(D)` ([FPST, Defs. 2.1, 3.1]); the quiver `Q(D)` orients the
edges `● → ⊕ → ⊖ → ●` ([FPST, Def. 4.2]). FPST quivers are taken up to simultaneous reversal of all arrows
([FPST, Def. 4.1]); accordingly

    FPSTEquiv B B'  :⟺  MutEquiv B B' ∨ MutEquiv B (−B')          (Lean: `FPSTData.FPSTEquiv`)

where `MutEquiv` (library, `ReflClass.lean`) is mutation equivalence up to relabelling. `FPSTEquiv` is an
equivalence relation because `μ_k(−B) = −μ_k(B)` (`mutate_neg`). Casals' graded Euler matrix of a graded quiver
`(Q, d)` is `E(t)_{ij} = (1−t)δ_{ij} − Σ_{a:j→i} t^{d(a)} + Σ_{a:i→j} t^{1−d(a)}` [C, Prop. 3.6]; for a divide we
use Casals' grading `d_D` (`⊕ → ⊖` arrows of degree 1, all others 0) [C, §6.4].

## 2. Unconditional facts used (all proved; literature)

* **[FPST, Thm 4.4]** The quiver `Q(D)` of an algebraic divide determines the complex topological type of the
  singularity (via the Leviant–Shustin theorem that the AΓ-diagram does, [FPST, Thm 3.4]).
* **[FPST, Prop. 4.7]** `μ = n`, `r = n − rank B + 1`, `δ = n − rank B / 2`; rank is a mutation invariant
  ([BFZ, Lemma 3.2]; Lean `Inv.mutEquiv_rank`, `FPST/Topology.lean`). Also `det B` and `coker B` are mutation
  invariants (Lean `Inv.mutEquiv_det`, `Inv.mutEquiv_coker`).
* **[C, Main Theorem]** For a malleable divide `D` ([FPST, §14]; scannable divides are malleable),
  the mutation class `[Q(D)]` determines the integral monodromy module of the singularity, in particular
  `Δ_C(t) = det E(t)` up to units. The invariance step [C, Prop. 3.12] has a combinatorial proof [EN, Thm A]
  (`E' = M_k^† E M_k`, formalized in `lean/QuiverMutation/FPST/`); the remaining inputs are the uniqueness of the
  non-degenerate potential and of the dilation class [C, Thm 4.1, Cor. 4.3] and the Seifert-matrix identification
  [C, Prop. 5.3]. Since `Δ_C` determines the topological type of an irreducible singularity, this proves the
  direction (ii) ⇒ (i) of [FPST, Conj. 5.5] for irreducible malleable divides [C, §1].
* **[S] (determinant part, proved here in Lean).** For acyclic `Q₀, Q₁` with `MutEquiv Q₀ Q₁`,
  `det (2I − |Q₀|) = det (2I − |Q₁|)` (`FPSTData.cartan_det_eq_of_mutEquiv`; from the library's formalization of
  Seven's admissible companions `cGram_admissible`, `admissible_unique`, sign-coherence of `c`-vectors and
  unimodularity of the `C`-matrix).
* **[T]** There is a fixed quiver `tangB0` such that `{B : MutEquiv tangB0 B}` is not computable (r.e.-complete)
  (`Tang.mutEquiv_undecidable`, `Tang.mutEquiv_reComplete`).

**Consequences (unconditional).** For quivers `Q₁ = Q(D₁)`, `Q₂ = Q(D₂)` of morsification divides:
(a) YES is r.e.: enumerate mutation sequences and relabellings; (b) NO-certificates: different `n` or rank; for
malleable `D₁, D₂`, different `det E(t)` or non-isomorphic `coker E(t)` (computable, e.g. invariant factors over
`Q[t]` and `F_p[t]`, `fpst/scripts/euler.py`); if both quivers are mutation-acyclic, different Cartan
determinants of acyclic representatives. These separate quivers of topologically different singularities whenever
the invariants differ; by [C, §7] (Table `tab:main`) the integral monodromy module plus the top HOMFLY coefficient
separate all 74 types with `μ ≤ 16`. What is **not** known: a procedure that terminates with YES for two divide
quivers of the same topological type — this is the open direction (i) ⇒ (ii) of [FPST, Conj. 5.5]. So
decidability of mutation equivalence restricted to morsification quivers is open; contrast [T].

## 3. Theorem S: simple singularities (Lean, all `n`)

**Lemma A** (`A_n`, [FPST, Fig. 64]). The divides of type `A_n` are two strands crossing `⌈n/2⌉` times (open
or closed ends). Their AΓ-diagram is the path node–region–node–…, all regions of one sign (adjacent bigons meet only
at opposite quadrants of a node), so `Q(D)` is the alternating path `pathAlt n` (nodes at even positions are
sources) or its reversal (divide (ii)). (Checked by `divides.py` for `n ≤ 12`.)

**Lemma D** (`D_n`, [FPST, Fig. 65, Prop. 18.7]: a transversal overlay of an `A_{n−3}` divide and a line).
(i) If the line crosses the two strands inside a region `R` of the chain (a bigon between nodes `N_j, N_{j+1}`, or a
cap), it creates two nodes `p, q` and splits `R` into `R_L` (corners `N_j, p, q`) and `R_R` (corners `p, q,
N_{j+1}`), adjacent across the 1-cell `pq`; regions left of the line get one sign and regions right of it the
other. The AΓ-diagram gives the main path `N_1 – Reg_1 – ⋯ – N_j – R_L – R_R – N_{j+1} – ⋯` with orientation
node → (+) on the left, (−) → node on the right, `R_L → R_R`, and `p, q → R_L → R_R → p, q`. In path coordinates
(`P u`, `u = 0 … m−1`, `n = m + 2`, `R_L = P c`) this is `dq m c`: `P u → P (u+1)` iff `u = c` or `u ≡ c + 1 (mod 2)`,
plus `p, q → P c`, `P (c+1) → p, q` (`FPSTData.dq`, defined by `dl`). (ii) If the line crosses the two free tails
at an open end, it bounds a triangle region with corners `N_K, p, q` of the same sign as the bigons: `Q(D)` is the
bipartite orientation of the `D_n` tree, `FPSTData.dtails`. Every non-tails `D_n` divide quiver produced by
`divides.py` (`n ≤ 12`) is isomorphic to some `dq m c` (`dfamily_check.py`, `/tmp`-free copy in the scripts folder).
Our list contains every line position, a superset of the `⌊n/2⌋` divides of [FPST, Prop. 18.7] (the count matches
after identifying symmetric positions).

**Lemma E** (`E_6, E_7, E_8`). The `2 + 2 + 3` divides of [FPST, Prop. 18.7] are drawn in [FPST]
(`fig:E6-morsifications`, `fig:divides-D5-D6-E7`, `fig:divides-quasihom` cell (5,3)); their quivers, computed exactly
from the LaTeX picture code (and equal to the drawn quivers where FPST draws them), are `e6div1 … e8div3`
(`FPSTData/EInstances.lean`).

**Theorem S** (`FPSTData.fpst_main_simple`). Let `B₁, B₂ ∈ Mat n` satisfy `IsSimpleDivideQuiver t₁ B₁`,
`IsSimpleDivideQuiver t₂ B₂` (relabellings of the quivers of Lemmas A, D, E, of types `t₁, t₂`). Then
`FPSTEquiv B₁ B₂ ↔ t₁ = t₂`. Moreover `FPSTEquiv B₁ B₂ ↔ t₁.det n = t₂.det n` (`fpst_simple_decide`), and every
such `B` is mutation-acyclic (`simple_mutationAcyclic`).

*Proof.* (⇒ same type) `A_n`: the quivers are `pathAlt n` up to relabelling and reversal. `D_n`: the **sliding
sequence** — mutate `dq m c` at `P c, P (c−1), …, P 0` — ends at an acyclic quiver; the intermediate quivers have
a closed form `slide m c τ` (fork `P c → p, q`; unvisited arm; a triangle on `P(τ−1), P τ, P(τ+1)`; visited
vertices in two chains of skip-two edges), and each step is an exact matrix identity (`mutate_dq`, `mutate_slide`,
`mutateSeq_dq`, `DFamily.lean`). The end point is an orientation of the `D_n` tree, relabelled (`piPerm`,
`slide_zero_eq_relabel`), and every orientation `orD n f g` of the `D_n` tree is reached from `dynD n` by
reflections, one edge at a time by flips across a prefix of the path or a leaf (`reflTransGen_orD`, using
`CKFin.reflTransGen_flipAcross`; `DTree.lean`). Hence `dq m c` and `dtails n` are mutation equivalent to
`dynD n`. `E_n`: explicit sequences checked by `decide +kernel` (`EInstances.lean`).
(⇐) Every quiver of type `t` is FPST-equivalent to an acyclic representative with `det cartan = t.det n`
(`A_n ↦ n+1`, `D_n ↦ 4`, `E_n ↦ 9 − n`; `det_cartan_dynA/D/E`, Laplace recurrence `det_prepend`). If
`FPSTEquiv B₁ B₂`, the representatives are mutation equivalent up to reversal, so their Cartan determinants agree
(`cartan_det_eq_of_mutEquiv`, `cartan_neg`). For equal `n` the values `n+1, 4, 9−n` coincide only for `n = 3`
(`A_3 = D_3`, not a `D` type) or non-existent `E_4, E_5`. ∎

This proves [FPST, Conj. 5.5] for pairs of simple singularities without the finite-type classification of cluster
algebras used in [FPST, Thm 18.3]. (That a simple singularity is never mutation equivalent to a non-simple one is
[FPST, Thm 18.3/Cor. 18.6], a published theorem; it is not formalized here.)

## 4. Theorem Q: quasi-homogeneous singularities on our divides

Let `𝒬_{a,b}` be the set of quivers of the divides of `x^a + y^b` that we construct: Lissajous divides with both
colourings ([FPST, Def. 16.1]), alternating wiring diagrams for `b | a` ([FPST, Def. 16.3]; FPST §16 states
that they represent `x^a + y^b` exactly when `b | a`), and the divides of `x^a + y^b` drawn in [FPST] (DATA.md §1).

**Lemma M (mirror symmetry).** The reflection `j ↦ a − 2 − j` of the `(b−1)×(a−1)` grid changes the parity of
`i + j` by `a − 2 − 2j ≡ a`; so it exchanges the two checkerboard colourings iff `a` is odd; likewise `i ↦ b−2−i`
iff `b` is odd. A reflection of the plane does not change the AΓ-diagram as a coloured graph (signs up to a global
swap), hence `Q(Lissajous(a,b,0)) ≅ ±Q(Lissajous(a,b,1))` whenever `a` or `b` is odd. (If both are even the two
divides represent different real forms — different numbers of circles, e.g. `(4,4)`: 2 intervals + 1 circle vs
2 circles; their quivers are isomorphic up to reversal for `(4,2), (6,2), (8,2)` but not for `(4,4), (6,4), (6,6),
(8,4)`; computed.)

**Lemma B.** `Δ_{a,b}(t) = (t^L − 1)^d (t − 1) / ((t^a − 1)(t^b − 1))` (`d = gcd`, `L = lcm`) determines `{a, b}`.
*Proof.* `Φ_m` occurs with exponent `d·[m | L] − [m | a] − [m | b] + [m = 1]`. For `m = L` the exponent is
`d − [L = a] − [L = b] ≥ 1` (if `b | a` then `L = a ≠ b` and the exponent is `d − 1 = b − 1 ≥ 1`), and no `m > L`
occurs; so `L = max{m : Φ_m | Δ}`. The exponent of `Φ_1` is `d − 1`. Hence `ab = dL` and
`a + b = ab + 1 − deg Δ` are determined. ∎

**Theorem Q.** (⇐, all `(a,b)`) If `Q ∈ 𝒬_{a,b}`, `Q' ∈ 𝒬_{a',b'}` and `FPSTEquiv Q Q'`, then
`{a,b} = {a',b'}`. *Proof.* Lissajous and wiring divides are scannable, hence malleable; every figure divide in
`𝒬_{a,b}` that is not scannable is mutation equivalent to a Lissajous quiver by an explicit sequence (DATA.md §4).
By [C, Main Theorem] `det E(t) = Δ_{a,b}` is an invariant of the mutation class (reversal does not change it), and
Lemma B. ∎ Elementary NO-certificates cover most pairs: different `μ` (size), different `gcd(a,b)` (`rank B`;
library theorem `Inv.mutEquiv_rank` — the rank computations for the concrete matrices are done in Python, not in
Lean), and pairs of simple singularities (`b = 2`, or `b = 3, a ≤ 5`; Lean Theorem S via the Cartan determinant).
Pairs with equal `(μ, r)` that are not both simple, e.g. `(13,2)/(7,3)/(5,4)` (`μ = 12`), rest on [C].
(⇒) Within `𝒬_{a,b}` all quivers are FPST-equivalent: by Lemma M for the two Lissajous divides when `a` or `b` is
odd; by explicit mutation sequences (Lean `QHInstances.lean`, checked by `decide +kernel`) for all classes listed in
DATA.md §4; and by Theorem S for the simple cases `b = 2`, `(3,3)`, `(4,3)`, `(5,3)`.
**Range.** Within the catalogue (Lissajous/wiring with `μ ≤ 30`, all FPST figure divides), all quivers of
`𝒬_{a,b}` are known to be FPST-equivalent for: every `(a, 2)`; `(3,3), (4,3), (4,4), (5,3), (6,3)` (explicit
sequences, Lean); and `(5,4), (6,5), (7,3), (7,4), (7,5), (7,6), (8,3), (8,5), (9,4), (10,3), (11,3), (11,4)`,
where `𝒬_{a,b}` is a single isomorphism class up to reversal (Lemma M; the figure divides of `(5,4)` fall into it).
Not established here (several classes, no sequence found yet): `(5,5), (6,4), (6,6), (8,4), (9,3), (10,4), (12,3)`
(for these FPST [§16, Ex. 5.7] state that the divides are `≃⁺`-equivalent / have mutation equivalent quivers; we
do not use those statements). So on the union `𝒬` of the established `𝒬_{a,b}`, mutation equivalence up to
reversal holds iff `{a,b}` agree, it is decided by `det E(t)` (equivalently by `(μ, Δ)`), and the Main Conjecture
holds on `𝒬` (direction (⇐) through [C]).

## 5. Data on mutation-acyclicity (DATA.md §2)

Every quiver of a simple singularity in the catalogue is mutation-acyclic with acyclic representative of the same
Dynkin type (proved in Lean for all ADE divide quivers, Theorem S). `x^4 + y^4` (`X_9`) and `x^6 + y^3` (`J_10`)
give quivers that are not mutation-acyclic (decider NO for every class; elliptic types `E_7^{(1,1)}`,
`E_8^{(1,1)}`). For non-simple singularities with `μ ≥ 11` the question is undecided by our runs (30 min decider
time-outs; no BBH/BMR certificate found). No non-simple singularity in the catalogue was found to give a
mutation-acyclic quiver. Non-algebraic divides can give mutation-acyclic quivers of wild type (Balke–Kaenders
divides of [FPST, `fig:counterexample-balke-kaenders`]: acyclic representative a tree with Cartan determinant −6).

## 6. Structure found that may help with the full conjecture

* **Sliding sequences.** Moving the line of a `D_n` divide through the chain is a triangle move, but with boundary
  faces nearby it is *not* one mutation: consecutive positions are related by 4–5 mutations that reach the end of
  an arm (no window-local sequence of length ≤ 6 exists for interior positions). The global sequence
  `P c, P(c−1), …, P 0` (triangle travelling along the arm) has a closed form and is the right object.
* **Explicit sequences between morsifications** of `x^4 + y^4`, `x^6 + y^3`, `E_6`, `E_8`, `D_4` (DATA.md §4) — e.g.
  `Lissajous(4,4;0) → Lissajous(4,4;1)` by `μ_2 μ_6 μ_5` (up to relabelling and reversal).
* **Separating invariants**, in increasing strength: `n`, `rank B` (`r`, `δ`), `det B`, `coker B`; for mutation-acyclic
  classes `det cartan` (formalized) and the Coxeter polynomial; for malleable divides `det E(t)` and the
  `Λ`-module `coker E(t)` [C] (integral structure beyond `Q[t]`: Grima's pair [C, Ex. 7.2]).
* **Balanced gradings.** In 4800 random graded mutations from Casals' canonical gradings, every 2-cycle cancelled in
  balanced pairs and `det E`, `coker E ⊗ Q, F_2, F_3` were constant (DATA.md §3) — consistent with [EN, Thm A] and
  [C, Cor. 4.3]; a combinatorial proof that canonical gradings stay balanced along all mutations would remove the
  last non-combinatorial input of [C]'s invariance.
