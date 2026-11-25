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

**Next concrete test.** Measure the approximation exponent `log ψ / log‖z‖` achieved along the exact
4-D cascades of `cone4x.py`. These are finite `|Z| = 4`-like cascades at special `ψ`. If it exceeds 1,
that supports (P1).

## 6. Side notes

* A program-level consequence of the pencil picture: an infinite run at `s` would have to be
  **unstable** in `s`. By Corollary E5 this is proved for `n = 4`, `ρ < −1`. It is conjectural in general.
* Signature `(2,2)` also occurs with a **complex** quadruple `ρ, ρ̄, ρ⁻¹, ρ̄⁻¹`. The Sage program rejects
  such inputs (`"Eigen tie"`), so they are out of scope. The claim in V0-PROOF that "`(2,2)` iff all
  four roots are real" is false, but harmless.
