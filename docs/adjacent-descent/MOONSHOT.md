# Moonshot: parameter rigidity on the beacon pencil (2026-11-24, evening)

**Goal.** Close (C0), "the unpatched first-found run halts at `s² = 2^{1/(n+1)}` when `V = 0`", in one
uniform stroke, instead of case by case.

## 1. The pencil picture

* The beacon is one point of the pencil `ψ_x = √x·λ₊ + λ₋/√x`, with `x = σ² > 0`.
* Every test made by `descend_adjacent` is the sign of `x·λ₊(w) + λ₋(w)` for some integer vector `w`:
  * admissibility of the move `m → m − αp` is `h(2m − αp) > 0`;
  * the flip is `h(m − αp) < 0`;
  * the start normalization is `h(e_i) < 0`.
* So a run is a function of where `x` sits among the **thresholds** `t_w = −λ₋(w)/λ₊(w)`. When
  `χ_c` is irreducible and palindromic, `t_w = −ε σ(u)/u` with `u = λ₊(w) ∈ K`. So every threshold
  is a rational point of the norm-one torus `T¹ = {q : q σ(q) = 1}` of `K/K⁺`.
* `J_t` is the interval of `x` that follow the actual run for `t` steps.
  `J_∞ = ∩J_t`.
* An infinite run at `s` is an infinite symbolic path whose interval shrinks to (or contains) `s²`.
* (C0) says that `s²`, an algebraic number of degree `n + 1`, is not the parameter of any infinite
  path.

**Known instances of rigidity.** Each says that an infinite path forces an algebraic coincidence that
`s²` cannot satisfy.

| result | infinite regime | forced coincidence |
|---|---|---|
| T-Thm 2.1 | `|Z| = 2` (pair) | `x ∈ K(μ)`, `μ² − αμ + 1 = 0` |
| Lemma A | `|Z| = 3`, bounded `Z`-Gram | `ψ|_M` is an eigen-covector of `c_M` |
| Thm B | `|Z| = 3`, `(2,1)`, transversal | beyond-Dirichlet approximation (Schmidt) |
| Thm C | `Z = ∅`, bounded Gram | shadowing a periodic orbit forces `κ = 1` |
| Thm E, Lemma E4 | `n = 4`, `(2,2)⁻`, near `γ₀` | polylog height bound (Baker) |

## 2. The experiment: where do infinite paths live? (`v0/pencil_tree.py`, `v0/batch_classify.py`)

**Method.** Exhaustive 1-D tree search over `x ∈ (s²/20, 20s²)`.
* Each node is a frame together with an open `x`-interval. A test whose threshold falls inside the
  interval splits the node.
* Every branch is followed until it halts, hits the node budget (6000–20000), or reaches the
  precision limit (`dps` 60–400).
* Deep leaves are clustered, and the run at each cluster is classified by its regime.

**Results.** 114 random `n = 4`, `V = 0`, signature `(2,2)` instances with real `ρ`: 62 with `ρ > 1`
(de Sitter) and 52 with `ρ < −1` (`H²`). Batch 1 also left 44 deep clusters unclassified, because
its zoom step missed them. Batch 2 classifies the deepest leaf directly, and every one of its clusters
was classified.

| what the deep branches turned out to be | count |
|---|---|
| `|Z| = 2` pair regime: two heights decay geometrically (rate `μ^{−2}` per period), two frozen | **148** accumulation points |
| long **finite** linear drift: Gram entries grow linearly, `L` decreases linearly, length `≈ C/|x − x₀|` with `x₀` the threshold of a translation vector; halts | 42 |
| `|Z| ≥ 3` regime, or an infinite `Z = ∅` regime | **0** |

* Depth near a pair point grows like `log(1/|x − x*|)`. So each pair point is an isolated parameter
  with a truly infinite run, approached by ever longer finite runs.
* Both signs of `ρ` behave the same. The de Sitter geometry makes no visible difference.

## 3. Conjecture P and what it gives

**Conjecture P.** Let `V = 0`. At an algebraic parameter `x`, every infinite first-found run on the
beacon pencil ends in a `|Z| = 2` pair regime.

* **P implies (C0).** At `x = s²` a pair regime is impossible by T-Thm 2.1, which needs `V = 0` and
  `deg s² = n + 1`.
* **P implies (C1) with the Pair rule alone.** In a pair regime the heights approach the stable ratio
  `γ₂/γ₁ → 1/μ`, so `D = γ₁²(1 + r² − αr) → 0`. At the exact pair parameter `D = 0`, so Pair fires.
  (At `s²` there is no pair regime in the first place.)
* The algebraic hypothesis is there because, at Liouville-type transcendental `x`, `|Z| = 3`
  transversal runs might exist. Theorem B shows that they need beyond-Dirichlet approximation.

## 3½. Lemma G: bounded directions (any `n`, any rule, any `ψ`)

**Lemma G.** Fix an infinite run at a covector `ψ`. Let `B` be the set of covectors `δ` that stay
bounded on the run, i.e. `sup_{i,t} |δ(γ_i(t))| < ∞`. Then:
* (a) `B` is a linear subspace containing `ψ`.
* (b) Every covector `ψ'` that reproduces the whole run (same moves, positive heights) lies in `ψ + B`,
  and the set of such `ψ'` is convex.
* (c) `B ⊆ D^⊥`, where `D` is the span of the accumulation directions of `γ_i(t)/‖γ_i(t)‖` over the
  particles whose norms tend to `∞`.

*Proof.* The heights at `ψ'` are positive, and their total decreases along the run, so they are bounded
by `L₀(ψ')`. The same holds at `ψ`. Subtracting gives `|(ψ' − ψ)(γ_i(t))| ≤ L₀(ψ) + L₀(ψ')`. For (c),
`δ ∈ B` and `‖γ‖ → ∞` give `δ(γ/‖γ‖) → 0`. ∎

**On the beacon pencil.** `span(ψ_x, ∂_xψ_x) = span(λ₊, λ₋)`. So the run's parameter interval `J_∞` is
nondegenerate iff `λ₊` and `λ₋` are both bounded on the run. When `Z ≠ ∅`, this forces the vanishing
particles toward the `c`-invariant complement `W₁^⊥` (the special directions).
* For `n = 4`, the discreteness of Lemma E1 then gives Lemma E4.
* For general `n`, the special directions are a whole subspace, and a Baker/Schmidt argument on
  `W₁`-coordinates would be needed.

So "an infinite run at `s` is unstable in `s`" is equivalent to "`λ₊` is unbounded on the run".

## 4. Why pairs, heuristically: codimension of stable sets

The heuristic counts how many constraints a regime puts on the beacon.
* Near an infinite path, a nearby beacon `ψ'` follows the same path iff `C_t(ψ' − ψ)` stays small
  enough, where `C_t` is the frame.
* So the beacons sharing a path form, roughly, the annihilator of the limiting span `ℒ` of the
  growing directions of the vanishing particles. That set has codimension `r = dim ℒ`.
* **Pair regime.** Both particles grow along one eigenvector `v₊`, so `r = 1`. This is a codimension-1
  set, and a line (the pencil) meets it in isolated points. That matches the data exactly.
* **`|Z| ≥ 3` regimes.**
  * When the particles spread over several ideal directions, `r ≥ 2`. A generic line misses a
    codimension-2 set, so on a pencil these regimes would need extra coincidences or branching (a
    Cantor set of paths of dimension `≥ 2`).
  * The 3-D and 4-D cone searches (`cone_dfs2.py`, `cone4x.py`) do find long `|Z| ≥ 3` cascades,
    but only in extremely thin cones, i.e. at special `ψ`. That is consistent with codimension `≥ 2`.

## 5. Proof program

A proof of P would have three parts.
1. **(P1) Collapse dichotomy.** An infinite run either has a bounded `Z`-Gram, or a pair regime, or its
   `Z`-minimizers achieve **beyond-Dirichlet** approximation. Beyond-Dirichlet means
   `ψ(z) ≤ ‖z‖^{−e(M)−δ}`, where `e(M)` is the root-approximation exponent of the generic `ψ` on `M`:
   `e = 0` for rank 3 and `e = 1` for `(2,2)`.
2. **(P2) Roth-type theorem for roots at algebraic beacons.** If `ψ` is algebraic with `V = 0`, then
   `ψ(z) ≥ ‖z‖^{−e(M)−δ/2}` for all but finitely many roots `z ∈ M`. This is proved for rank 3
   (Extended Theorem V, via Schmidt). It is proved for `(2,2)` near `γ₀` (Corollary E3, via Baker).
   It is open for generic directions in `(2,2)`.
3. **(P3) Bounded Gram.** Bounded-Gram regimes are periodic, and periodicity forces an eigen-covector
   coincidence. This is done: Lemma A and Theorem C.

**Where it is stuck.** (P1) in rank 4. Lemma D's potential gives only `ψ ≲ ‖z‖^{−c}` with `c < 1`, which
is **below** the Dirichlet exponent 1 of roots in `(2,2)`. The data says that `|Z| = 4` runs do not occur
at all, even at generic `x`. So some dynamical mechanism stronger than Lemma D must be at work.
Candidates:
* the determinant identity `Σ ν_i γ_i = √det A` (with `ν_i` the 3-volumes);
* the Pfaffian invariant `u₁₂u₃₄ − u₁₃u₂₄ + u₁₄u₂₃ = ±√f(−1)`;
* for (C1), TS-forced near-collinearity (Lemma F).

**Exponent test (done, `v0/cone4x_exp.py`).** I measured `e = −log(h/‖ψ‖)/log‖z‖` along the exact
4-D cascades of `cone4x.py`, using TS + ICC pruning at the final cone's integer centroid.
* In three `(2,2)` blocks (14, 19 and 14 phases, norms up to `10^{70000}`), the cascades turned out to
  be **rank-3 tangent cascades**: one particle stays frozen (`|z| ≈ 1`, `10` or `10⁸`).
* The three growing particles have `e → 1.000` exactly. This is the tangent scaling `h ~ 1/‖z‖`.
* Two centroids have `A(x',x') < 0` (de Sitter type) and one has `A(x',x') > 0` (`H²` type). The
  behaviour is the same.
* So the 4-D searches have not produced a single cascade in which all four particles keep moving.
  The `|Z| = 4` regime may be impossible for **every** `ψ`, which would make (P1) in rank 4 a purely
  dynamical statement.

## 6. Side notes

* A program-level consequence of the pencil picture: an infinite run at `s` would have to be
  **unstable** in `s`. By Corollary E5 this is proved for `n = 4`, `ρ < −1`. It is conjectural in general.
* Signature `(2,2)` also occurs with a **complex** quadruple `ρ, ρ̄, ρ⁻¹, ρ̄⁻¹`. The Sage program rejects
  such inputs (`"Eigen tie"`), so they are out of scope. The claim in V0-PROOF that "`(2,2)` iff all
  four roots are real" is false, but harmless.

## 7. Conditional closure of `n = 4` (what remains, assuming four-particle runs are impossible)

**Hypotheses.**
* **H4.** No infinite first-found run at `s²` has `|Z| = 4`, for `V = 0` and signature `(2,2)` or
  `(1,3)`.
* **H4′.** The weaker statement for the patched program: no infinite run at `s²` with `|Z| = 4` and
  signature `(2,2)` keeps Pair, TS and ICC silent.

The case list for `n = 4`, `V = 0`, at `s²`. Valid inputs force `χ_c` irreducible: `f·f*` would give
the eigenvalue tie `±ρ`.

| regime | status |
|---|---|
| `|Z| = 1` | impossible (T-Thm 5.1(d)) |
| `|Z| = 2` | impossible (T-Thm 2.1; trace proof in PROVER-PROMPT-P §3) |
| `|Z| = 3` | impossible: Thm B (transversal), the tangent case needs `n ≥ 6`, V0 Thm 1 (`(1,2)`), semidefinite (TP Cor 3.2), Lemma A |
| `|Z| = 4`, signature `(3,1)` | impossible (finite window, since `ρ > 1` is forced) |
| `|Z| = 4`, `(1,3)` | (C1): TS fires at step 0. (C0): H4 |
| `|Z| = 4`, `(2,2)` | H4 / H4′. Proved for `ρ < −1` near `γ₀` (Thm E) |
| `Z = ∅`, bounded Gram | impossible (Thm C) |
| `Z = ∅`, unbounded Gram | (C1): Pair or ICC fires (V0-PROOF Cor C′). (C0): **open** |

**Theorem (conditional).** For `n = 4` and `V = 0`:
* under H4′, the patched program (Pair + TS + ICC, **no cap**) halts on every input;
* under H4, the unpatched program halts, **provided** also that `Z = ∅` runs with an unbounded Gram do
  not occur.

**The `Z = ∅`, unbounded-Gram case for (C0).** What we have so far:
* (Z1) Eventually every move is a flip `m ↦ αp − m`.
  * A non-flip lowers `h_m` by `αh_p ≥ L_min`, and only finitely many such drops fit in a finite total.
  * The decreases `d_t = 2h_m − αh_p > 0` are summable, and `α ≤ 2H/L_min` is bounded.
  * A flip preserves the pair's pairing.
* (Z2) Two particles cannot flip forever on their own. With `α = 1` the pair spans a finite `A₂`. With
  `α = 2` the heights form an arithmetic progression with step `ψ(z_p − z_m) ≠ 0`. With `α ≥ 3` they
  are `c₁μ^k + c₂μ^{−k}`, which cannot stay bounded and positive.
* (Z3) The test vectors `w_t = 2z_m − αz_p` have `0 < ψ(w_t) = d_t → 0`, `A(w_t,w_t) = 8 − 2α²`, and
  `‖w_t‖ → ∞`.
  * So the parameter interval shrinks to `s²` from at least one side.
  * By Lemma G and Lemma E1, if `λ±` stay bounded on the run, the `w_t` lie in finitely many
    `U₁`-orbits. Then Baker gives `d_t ≥ c(log‖w_t‖)^{−C}`, which is consistent with
    `Σd_t < ∞` only if `log‖w_t‖` grows faster than `t^{1/C}`. This alone is not a contradiction.
* (Z4) First-found's choices depend only on the heights and on a truncated Gram matrix: signs, zero
  pattern, and the values of the entries `≤ 2H/L_min`. Larger positive entries are never admissible.
  The truncated dynamics is not closed, though: large entries can cancel under
  `A_{m'r} = αA_{pr} − A_{mr}`.

Missing: a mechanism that bounds the Gram, replacing Pair + ICC (as in COMPLETENESS Thm 20.1), or a
shadowing argument (Thm C) that works with unbounded but "irrelevant" large entries.

**All-four cascade search** (`v0/cone4x_all.py`, exact 4-D cones, unpatched, prunes any branch in which
some vector is older than 12 steps).
* In 3 of 4 blocks, the best paths (21–29 steps) are rank-3 cascades on positions 1–3 whose `α`
  exponents grow like the golden ratio. They die as soon as position 0 has to move.
* In block `[[1,−3,1,−4],[0,1,−4,−4],[0,0,1,4],[0,0,0,1]]`, a 50-step, 13-phase path keeps all four
  vectors moving, with entries of 10⁴–10⁶ digits. It chains pair phases with `α ≈ 10^{2893}`.
* So all-four cascades do occur for a while at special `ψ`. Whether infinite ones exist (at special,
  non-pencil `ψ`) is open, as it is for the rank-3 cascades.

## 8. Toward H4′ (patched program, `(2,2)`, `|Z| = 4`)

**Evidence** (`v0/cone4x_all.py` with the exact Pair check at the final centroid).

| block | unpatched all-four search | with TS + ICC pruning |
|---|---|---|
| `[[1,3,2,2],[0,1,1,−3],[0,0,1,3],[0,0,0,1]]` | 60-step, 20-phase all-four cascade. **Pair fires** (state 0, and 5 states in all) | best path 22 steps, effectively rank 3 (one vector stays at 7 digits). Pair fires on all 23 states |
| `[[1,−3,1,−4],…]`, `[[1,−2,−1,−4],…]`, `[[1,−3,3,0],…]` | 31–50-step cascades. Pair fires only late: at state 48 of 51 for `[[1,−3,1,−4],…]` and at state 41 of 45 for `[[1,−2,−1,−4],…]` | **TS fires at step 0** for every start sign, so the patched program answers NO immediately |

So the all-four cascades that exist off the pencil are killed by TS + ICC. Pair also fires on them,
although in one case only late.

**Structure forced by silent rules when `ρ < −1`** (`H²`). Late `Z`-pairs have `|A| ≥ 2 − o(1)`.
* **TS silent** (Lemma F). Every triple's lattice `S = span(z_j, z_k, z_l)` has signature `(2,1)`, and
  all four particles lie within `O(γ)` of one geodesic `g_t`. Moves among three particles preserve
  their span.
  * So the run is a concatenation of **phases**. In each phase one particle is frozen, and the other
    three run inside a fixed rank-3 lattice `S` of signature `(2,1)`, transversal.
  * That is exactly Theorem B's setting, with phases that are finite but unbounded in number.
* **ICC silent.** On `g_t`, with large distances, a particle on one sheet cannot lie between two
  particles of the other sheet.
  * For the cross particle `l` and the same-sheet pair `(i,j)`, the ICC inequality is
    `cosh d_ij + 1 ≤ cosh d_il + cosh d_jl`, which fails when `l` lies between `i` and `j`.
  * So the sheets form contiguous blocks along `g_t`.
  * A non-flip move, which changes the mover's sheet, must jump toward the other block.
* **Pair silent.** Same-sheet pairs satisfy `|log γ_i − log γ_j| > d_ij`. The higher particle of the
  first positive wiggle-adjacent pair jumps over the lower one (a half-turn on `g_t`).

**What a proof needs.** One of the following:
* (a) a version of Extended Theorem V that is uniform over the rank-3 lattices `S` met along the run, so
  that Theorem B's potential argument can be carried across phase boundaries;
* (b) a bound on the number of phases, from the 1-D "line model" above (contiguous sheets, steep
  heights, half-turns) together with the invariant `γᵀU⁻¹γ = χ(w*,w*) > 0`.

For `ρ > 1` (de Sitter), TS is silent for generic triples, so (b) has less to work with.

### 8.1 Lemma H: exact structure of rule-silent late states (`(2,2)`, `ρ < −1`, `|Z| = 4`)

Take late states of an infinite run in which TS and ICC are silent. Write `|G_ab| = 2cosh δ_ab`
whenever `|G_ab| ≥ 2`.

* **(a) Sheets and adjacency.**
  * All `|G_ab| ≥ 2`, and there are signs `ε_a` (sheets) with `sign G_ab = ε_a ε_b`. This follows
    from `H²` geometry, since late pairings are `γ_aγ_b ± 2(1 − O(γ²))cosh d`.
  * So `≺` relates every pair `a < b`, and **only consecutive positions are wiggle-adjacent**.
  * First-found therefore moves the first consecutive same-sheet pair `(a, a+1)`. With Pair silent the
    higher particle of that pair moves (Lemma 11.1), and the two particles swap positions.
* **(b) TS, exactly.** `sign(G_ab G_bc G_ac) = +1`, and
  `det G_T = 8 + 2|G_ab G_bc G_ac| − 2(G_ab² + G_bc² + G_ac²)`.
  * Solving for the largest entry gives: `det G_T < 0` iff `δ₃ > δ₁ + δ₂` or `δ₃ < |δ₁ − δ₂|`.
  * So **TS is silent iff in every triple the largest `δ` exceeds the sum of the other two**: every
    triple strictly violates the triangle inequality.
  * Because the `δ`'s are hyperbolic distances up to `O(γ²)`, all triples are nearly degenerate. Hence
    there is a **line order** of the four particles along a geodesic.
* **(c) ICC, exactly, given (b).** Suppose `b, d` are on one sheet and `a` on the other.
  * The ICC inequality for the two cross pairs at `a` is `cosh δ_bd + 1 ≤ cosh δ_ab + cosh δ_ad`.
  * If `a` lay between `b` and `d`, i.e. `δ_bd > δ_ab + δ_ad`, then
    `cosh δ_bd − cosh δ_ab − cosh δ_ad + 1 > (cosh δ_ab − 1)(cosh δ_ad − 1) + sinh δ_ab sinh δ_ad > 0`,
    and ICC would fire.
  * So **the sheets are contiguous blocks in line order**. A non-flip move, which changes the mover's
    sheet, must jump toward the other block.
* **(d) Pfaffian, exactly.** `u₀₁u₂₃ − u₀₂u₁₃ + u₀₃u₁₂ = ±√f(−1)`, and all three products carry the same
  sign `ε₀ε₁ε₂ε₃`. Hence
  `|u₀₂||u₁₃| = |u₀₁||u₂₃| + |u₀₃||u₁₂| ∓ √f(−1)`.
  * This is a Ptolemy relation: **the sequence order `0,1,2,3`, read cyclically, has the diagonals
    `{0,2}, {1,3}`**.
  * With `δ ≈` additive line distances, the diagonals must be the crossing or the nested pairs of the
    line order, never the adjacent ones. This allows 16 of the 24 relative orders.

So a rule-silent `|Z| = 4` run in `(2,2)⁻` is shadowed by a **1-D model**:
* four points on a line, with contiguous sheet blocks and steep heights within each sheet
  (`|Δ log h| > Δτ`);
* a sequence order that is cyclically Ptolemy-compatible with the line order;
* moves: at the first consecutive same-sheet pair in sequence order, the higher particle half-turns
  over the lower one (`τ ↦ 2τ_p − τ`, `h ↦ |h_m − 2cosh(Δτ) h_p|`), and the two swap positions.

The open question is whether this 1-D model admits a perpetual motion in which all four particles keep
moving and all heights tend to 0. The exact searches above say no beyond about 20 steps.

## 9. Update 2026-11-28: prover results (see PROVER-INSIGHTS.md)

* **`Z = ∅` is excluded for `n = 4` at `s²`**, with three independent proofs.
* **TS fires in every four-vanishing frame sequence on the pencil.** H4′ is proved, so the patched
  program needs **no cap for `n = 4`**.
* **Conjecture P is false** at special algebraic `x`. The counterexample is a rank-6 rank-one-triple
  Euclid at a threshold `x* ∈ Q(ρ)`. The corrected version is P′: `x` is not a threshold of any rational
  vector, e.g. `s²`.
* Strong structural constraints on unpatched `|Z| = 4` runs: two blocks, scale separation, unbounded
  `α`'s on the moves taken.
