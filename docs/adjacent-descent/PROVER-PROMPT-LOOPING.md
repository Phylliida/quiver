# Prover prompt: a fast, provably correct "it's looping" detector for adjacent descent

> **Status (2026-11-28): goal reached.** Rounds 5 and 6 (`PROVER-INSIGHTS.md` R5.1, R6.1, R6.2) closed the
> open regime of §6: the path-shadow and quotient rules catch every run with vanishing heights, and the
> flip rule can replace ICC. The patched `user-impl/is_mutation_acyclic_adj.sage` has these rules. The
> follow-up question, a worst-case step bound, is in `PROVER-PROMPT-STEPBOUND.md`. This prompt is kept
> for the record.

You are asked to help design and prove a **stopping condition** for a short deterministic algorithm.
The algorithm decides mutation-acyclicity of quivers. It is correct whenever it halts, but on some
inputs it runs forever.

We want a cheap test, evaluated at every step, that:
* **(sound)** never changes an answer the algorithm would give;
* **(complete)** eventually fires on every run that would otherwise never halt;
* **(fast)** costs polynomial time per step, and fires within a modest number of steps in practice.

This prompt is self-contained.
* **[proved]** means we have a proof, which you should check rather than trust.
* **[data]** means numerical evidence.

**The task.** Give a set of cheap, sound stopping rules that is **complete for every input**, meaning
every `n` and every `U`, with `V = 0` or `V ≠ 0`. Prove soundness and completeness.
* The rules may be the existing ones (§3), possibly with new rules added. They are checked at every
  state, and they may look at the current state and at the run so far.
* Keep the algorithm itself unchanged. The rules are an add-on that stops the run and answers NO.
* **Size thresholds do not count.** The entry cap of §3 already makes the program halt, and so would
  any cap on entries, norms, heights or step counts derived from Liouville-type bounds. Such caps fire
  only after astronomically many steps. We want **structural** rules, like Pair, TS and ICC, that
  recognise a loop from the shape of the states.
* Please do not substitute a different goal: not a restricted input class, a modified algorithm, a step
  bound or a counterexample search.
* If you cannot finish, report precisely how far your argument gets toward full completeness, and
  exactly which case blocks it.

---

## 1. The algorithm

### Data

* The input is an integer **upper unitriangular** `n × n` matrix `U`, obtained from the quiver; think of
  it as an Euler form.
* `χ(x,y) = xᵀUy` and `A = U + Uᵀ`. So `A` is symmetric with diagonal 2, and `χ(x,x) = A(x,x)/2`.
* `c = −U⁻¹Uᵀ` is the Coxeter transformation. It equals `s_{e₁} ⋯ s_{eₙ}`, where
  `s_v(x) = x − A(x,v)v`, and it preserves `A`. Its characteristic polynomial `χ_c(t) = det(tU + Uᵀ)`
  is reciprocal.

### The beacon

* `ρ` is the eigenvalue of `c` of largest modulus. It is assumed simple, real and strictly dominant;
  the program asserts this.
* `λ₊` and `λ₋` are left eigenvectors (covectors) for `ρ` and `ρ⁻¹`. Each is normalized so that its
  first nonzero entry is 1, so the entries lie in `K = Q(ρ)`.
* The relative sign follows the **sign rule** `χ(x,x) > 0` for `x = U^{−T}(λ₊ + λ₋)ᵀ`.
* The beacon is `ψ = sλ₊ + λ₋/s` with **`s² = 2^{1/(n+1)}`**, which has degree `n + 1` over `Q`.
* The **height** of an integer vector `z` is `ψ(z)`.

### States, moves and the first-found rule

* A **state** is an ordered basis `(γ₁, …, γₙ)` of `Zⁿ` (the "c-vectors") whose χ-Gram matrix
  `G_ab = χ(γ_a, γ_b)` is **upper unitriangular**. Every state vector is then a real root,
  `A(γ,γ) = 2`.
* The start is `γ_i = ±e_i`, with signs chosen so that all heights are positive. Heights stay positive.
* **Precedence:** `≺` is the transitive closure of the relation "`a < b` and `G_ab ≠ 0`". A pair
  `a < b` is wiggle-adjacent if there is no `r` with `a ≺ r ≺ b`.
* **Moves** at a wiggle-adjacent pair with `α := G_ab > 0`. Put `L = {r ∈ (a,b) : r ≺ b}` and let `R` be
  the rest of `(a,b)`. Reorder as `[0..a) + L + [a, b] + R + (b..n)`, and put the moved pair at positions
  `p = a + |L|` and `p + 1`. The two moves are:
  * `σ`: `γ_b ← ±(γ_b − αγ_a)`, placed before `γ_a`;
  * `σ⁻¹`: `γ_a ← ±(γ_a − αγ_b)`, placed after `γ_b`.
* A move is **admissible** iff `|ψ(γ_moved − αγ_pivot)| < ψ(γ_moved)`, i.e. the replaced height strictly
  decreases. The sign `±` makes the new height positive.
* **First-found:** scan pairs `(a,b)` in lexicographic order, try `σ` before `σ⁻¹`, and take the first
  admissible move.
* **Halting:** the run halts when no admissible move exists. The output is YES iff the final χ-Gram has
  all off-diagonal entries `≤ 0` ("obtuse") **and** a final seed-certificate check passes. Otherwise
  the output is NO.

Reference implementation (Sage):

```python
def descend_adjacent(C, beacon, U):
    n = C.nrows(); G = C * U * C.T
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a,b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a,b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = C[moved] - al*C[pivot]
            if abs(r*beacon) < C[moved]*beacon:
                v = r if r*beacon > 0 else -r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return (a, b), matrix(rows)
    return False      # halt
```

### Facts [proved]

* Gram matrices stay upper unitriangular, and every vector is a real root.
* Each particle's height is non-increasing, and the **total height strictly decreases**.
* `s_{γ₁} ⋯ s_{γₙ} = c` at every state, so `det(tG + Gᵀ) = χ_c(t)` for every state's Gram matrix `G`.
* Answers given on halting are correct, and YES inputs halt.
  * For mutation-acyclic quivers in the relevant setting, the run ends obtuse; this is proved, with a
    Lean formalization.
  * A run on a non-acyclic input can never end obtuse.
* **The only failure mode is running forever.** This happens on some NO inputs; certified examples
  are in §5.

---

## 2. Structure of infinite runs [proved]

**The regime `Z`.** For an infinite run, let `L_i` be the limit height of particle `i` (a particle is
a vector followed through the moves), and let `Z = {i : L_i = 0}`.
* `Z`-particles move infinitely often, and their norms tend to `∞`.
* Late `Z`-movers have `Z`-pivots.
* `M = span{γ_i : i ∈ Z}` is eventually constant, and `ψ` vanishes on a nonzero `A`-null vector of `M_R`.
* `|Z| ≠ 1`.
* If `|Z| = 2`, the pair has a constant `α ≥ 3` and alternates (a "pair regime").

**The blind subspace `V`.** `V` is the largest rational subspace on which `ψ_s` vanishes for **every**
`s`. Equivalently, `V = ker h(c) ∩ Qⁿ`, where `h = χ_c / lcm(f, f*)`, `f` is the minimal polynomial of
`ρ`, and `f*` that of `ρ⁻¹`.
* At the algebraic `s`, a rational `β` has `ψ(β) = 0` iff `β ∈ V`.
* `V = 0` iff `χ_c ∈ {f, f·f*}`.
* **In odd rank `V ⊇ ker(c + 1) ≠ 0` always.** So `V ≠ 0` is common, and a complete detector must
  handle it.

**Geometry.** Write `ψ = A(x', ·)`. On the `ρ^{±1}`-eigenplane,
`A(x',x') = A(x,x)/(2 − ρ − ρ⁻¹)`, so `x'` is timelike iff `ρ > 1`. Small-height roots lie near
`ker ψ`, whose signature fixes the local geometry:
* hyperbolic space, where pairings are `≈ ±2cosh d`;
* de Sitter space;
* a line `H¹`.

**Invariants along every run** [proved].
* `hU_t⁻¹hᵀ = χ(w*, w*) = (2 − ρ − ρ⁻¹)A(x',x')/2 > 0`, where `h` is the height row, `U_t` the state's
  χ-Gram, and `w* = (1 − c)x'`.
* `hG_t⁻¹hᵀ = A(x',x')`, where `G_t = U_t + U_tᵀ`.

---

## 3. Known sound rules [proved sound]

**Soundness principle (the "obtuse shadow").** Suppose some run ends obtuse; its final basis is then the
simples of `mod kQ` for an acyclic quiver `Q`, and `ψ > 0` on all positive roots. Then for any earlier
state and any subset `S` of its vectors:
* `S` is a complete exceptional sequence in a wide subcategory `≅ mod kQ_S`, for an acyclic `Q_S`
  (Igusa–Schiffler, Crawley-Boevey–Ringel);
* the simples of that subcategory are positive roots with `ψ > 0`.

A rule that contradicts this is sound.

**The rules.** Each is checked at every state.
* **Pair.** Fire if `D = ψ(x)² + ψ(y)² − A(x,y)ψ(x)ψ(y) ≤ 0` for two state vectors.
  * `D` is `GL₂(Z)`-invariant on the span, up to the factor `½ψ·adj(A_S)·ψᵀ`.
  * On the simples it is `ψ(σ₁)² + ψ(σ₂)² + mψ(σ₁)ψ(σ₂) > 0`.
* **TS (triple signature).** Fire if three state vectors have an `A`-Gram matrix with at most one
  positive eigenvalue.
  * The Tits form `2I − N` of an acyclic 3-vertex quiver has `tr N = 0`, and Perron–Frobenius then gives
    two eigenvalues `≥ 2`.
* **ICC (imaginary-cone consistency).** Collect the vectors `x + y` for state pairs with
  `A(x,y) ≤ −2`, together with `±(x − y)`, oriented to `ψ > 0`, for pairs with `A(x,y) = 2`. Fire if two
  collected vectors have `A > 0`.
  * These vectors lie in the closed imaginary cone, by Dyer (arXiv:1210.5206, Thm 6.3) and
    Dyer–Hohlweg–Ripoll; and `A ≤ 0` on the imaginary cone (Kac).
* **R3:** a semidefinite null subset.
* **TAN′** (optional): a finite-area `(2,1)` triple (sign-adjusted entries in `{0, ±1, ±2}`, `det < 0`)
  with `Q*_S(ψ_S) ≥ 0`, where `Q*_S` is the dual form on that span.
* **Subsystem return** (new, 2026-11-28; proved sound, not yet tested numerically). Monitor all pairs,
  all triples and the full set of particles, each with a fixed label order.
  * A *history* of a set `S` restarts whenever a particle of `S` is moved with a pivot outside `S`.
  * Within one history, fire if an earlier tuple `B` and the current tuple `B'` satisfy
    `H_{B'} = H_B` (labelled `A`-Gram) and `h_{B'} = q·h_B` with `0 < q < 1`.
  * *Soundness.* The lattice spanned by `S` is unchanged within a history. The map `T: b_i ↦ b'_i`
    preserves `A`, maps `Φ_B = ±⟨s_{b_i}⟩·{b_i}` into itself, and satisfies `ψ∘T = qψ`. So `Tᵐb₁` are
    infinitely many real roots with positive heights `≤ ψ(b₁)`, which is impossible in a run with finite
    windows, i.e. one that ends obtuse.
  * *Cost.* `O(n³)` keys per step, with logarithmic lookups, exact in `Q(ρ, s²)`. Memory grows with the
    run.
  * It catches every regime in which a monitored subsystem returns projectively. It should catch pair
    regimes and the periodic evaders of §5. Nothing yet forces such a return in general.
* **Euler-inverse rule `J`** (new; proved sound; in the applied patch). For a subset `S` in state order,
  with upper unitriangular χ-Gram `E_S` and height row `h_S`, fire if `J(S) = h_S E_S⁻¹ h_Sᵀ ≤ 0`. It is
  tested on height-sorted prefixes and all triples, in `O(n³)` per step, with no history.
  * For a pair, `J` is the Pair expression. For the full state, `J = χ(w*, w*) > 0` (§2), so it never
    fires there.
  * *Soundness.* `J` is basis-invariant on the span. In a YES run, in the simple basis of the wide
    subcategory (topological order), `E = I − N` with `N ≥ 0`, so `J = d(I + N + ⋯)dᵀ ≥ Σd_i² > 0`.
  * *Coverage.* If `Z ≠ ∅` and the internal `Z`-Gram is bounded along a subsequence, then `J(Z)`, a
    constant once the span is fixed, must be 0, so the rule fires. This holds for any `V` and whatever
    the external pairings do.
  * Checks: it catches D, E and U8 at steps 0, 0 and 10, and is silent on 200 YES runs.
* **EIG** (proved sound; optional). Fire if `ψ_S·c_S = νψ_S` for a subset `S` and some real `ν > 0`,
  `ν ≠ 1`, where `c_S = −E_S⁻¹E_Sᵀ`. In a YES run, Serre duality would give `ψ(P_i)` and `ψ(I_i)`
  opposite signs. Its regime is subsumed by `J`.
* **`ρ < 0` ⇒ NO** (proved; in the applied patch). A YES run forces `c` to be conjugate to the Coxeter
  matrix of an acyclic quiver, whose dominant eigenvalue is positive.
* **Entry cap** (the only rule proved complete): fire if some entry of a state vector exceeds
  `E = (n(1 + max|U_ij|))^{⌈n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4⌉}`.
  * It is sound because every vector of a YES run at the relevant ordering has entries `≤ E`; the bound
    comes from a Liouville estimate on the finite window of roots of bounded height.
  * It makes the program halt always, but `E` has about `10⁴` digits for `n = 5`, so it is useless as a
    practical bound.

**[data] What the rules catch.**
* Pair, TS and ICC never fire on 317 YES runs.
* They catch all 129 stored loop suspects within 25 steps, and all six certified loops within 13 steps.
* About `2·10⁶` adversarial runs found no evader at the actual beacon.

---

## 4. What is proved about completeness

| regime of an infinite run | caught by | conditions |
|---|---|---|
| semidefinite `Z`-lattice | R3 | — |
| `Z`-lattice with at most one positive eigenvalue | TS | — |
| `Z = ∅` with bounded Gram | impossible | `V = 0` (shadowing of a periodic limit orbit) |
| `Z = ∅` (patched) | Pair + ICC | `V = 0`; with Pair and ICC silent the Gram is bounded |
| `|Z| = 3`, signature `(2,1)`, transversal | impossible (Schmidt subspace theorem) | algebraic `s`, `V = 0` |
| `|Z| = 3`, `(2,1)`, tangent | impossible in **every** degree (trace identity below) | `V = 0` |
| any regime with a bounded `Z`-Gram on a lattice `M` where `A|_M` is nondegenerate | impossible: a bounded `Z`-Gram forces exact tangency of `ψ|_M`, and the trace identity forbids it | `V = 0` |
| any infinite run with a **bounded full Gram** | impossible: the reciprocal-scaling argument below | any `V`, any `s` |
| `Z = ∅` for `n = 4` | impossible, for any rule (exact resonance and the alternating sum below) | `V = 0`, `s²` |
| **`Z = ∅`, all `n`** | **Pair + ICC**. With both silent the Gram is bounded, and a bounded full Gram is impossible | **any `V`** |
| **`Z ≠ ∅`, internal `Z`-Gram bounded along a subsequence** | **`J`** | **any `V`** |
| `|Z| = 2` | impossible when `V = 0` at `s²`; otherwise Pair, with `D = 0` exactly | any `V` |
| `|Z| = 3`, `(2,1)`, `V = 0` | impossible: transversal by Schmidt, tangent by the trace identity | `s²` |
| **`n = 4`, `V = 0`: every regime** | **Pair + TS + ICC, no cap** | 2026-11-28, re-derived line by line. Via the end-minor formula, TS must fire when all four heights vanish |

**Exact tools behind these results.**
* **End-minor formula.** Put `D = (1 − c)⁻¹`, so `χ(v,w) = A(v, Dw)`. For a state `(z₁, …, zₙ)` the first
  and last `A`-dual vectors are `Dz₁` and `D*zₙ`. So the corresponding principal `(n−1)`-minors of the
  `A`-Gram are `det A · A(Dz, Dz)`, and on each eigenplane `A(Dz, Dz) = Σ_j A(P_jz, P_jz)/(2 − t_j)`.
* **Exact resonance for `Z = ∅`.** In a `Z = ∅` run, eventually every move is an exact flip
  `γ'_m = αγ_p − γ_m` with `αL_p = 2L_m`. After rescaling, these are affine point reflections, and they
  preserve alternating sums such as `p₁ − p₂ + p₃ − p₄`.
* **Trace identity (no tangency).** Let `M` be a rational subspace with `A|_M` nondegenerate, rational
  basis matrix `B`, and `H = BᵀAB`. Suppose `V = 0` at `s²`.
  * Then `[K(s²):K] = n + 1 ≥ 3`, so tangency forces `(λ₊B)H⁻¹(λ₋B)ᵀ = 0`.
  * Galois conjugation gives `(λ_iB)H⁻¹(λ_{i*}B)ᵀ = 0` for every reciprocal pair of eigenvalues.
  * `c`-invariance gives `A = Σ_i b_i λ_iᵀλ_{i*}`, so `tr(H⁻¹H) = 0`. But it equals `dim M`.
* **Reciprocal scaling (bounded full Gram).** States with the same full Gram differ by a `P` that
  preserves `U` and commutes with `c`, so `λ₊P = aλ₊` and `λ₋P = a⁻¹λ₋`. This holds for **every** `V`,
  because `ρ` is simple and `λ₊`, `λ₋` pair nondegenerately under `U⁻¹`. So the whole pencil is
  `Aut(χ)`-stable.
  * Each transition translates `log|a|` by an element of a finite list.
  * Convergence of the total height then forces finitely many height rows, which contradicts strict
    descent.

---

## 5. Known infinite runs and evaders

**Certified loops at the actual beacon.** All have `V ≠ 0`, and all are caught early by TS or ICC.
* `D`: `U = [[1,2,2,−2,−3],[0,1,2,0,−3],[0,0,1,2,0],[0,0,0,1,−3],[0,0,0,0,1]]`, with `n = 5`.
* `E`: `U = [[1,−1,−2,0,−2,2],[0,1,−2,−1,0,1],[0,0,1,0,0,0],[0,0,0,1,−2,2],[0,0,0,0,1,−2],[0,0,0,0,0,1]]`,
  with `n = 6`.
* Further examples with `n = 8` (a tubular `(2,2,2,2)` block) and `n = 10`.

The mechanism is a block whose span meets `V`, typically a Markov or tubular block. There the heights
cannot "see" the block's translation, because it lives in the blind subspace.

**Evaders of Pair + TS + ICC**, for special covectors `ψ` (not the actual beacon).
* Rank-3 blocks with exact tangency `Q*_M(ψ|_M) = 0` and a rational kernel vector of `ψ|_M`.
* The itinerary is periodic, so the Gram is bounded.
* Example: block `U = [[1,3,3],[0,1,−3],[0,0,1]]` with `ψ = (−(2 − √3), −(√3 − 1), −1)`. It runs
  periodically, with heights below `10⁻¹¹⁵` after 400 steps, and Pair, ICC and TS stay silent.
* For the actual beacon this would need an exact coincidence with `V ≠ 0`.
* A candidate rule for it, **not yet proved sound**: a state triple `S` with `span(S) ∩ V ≠ 0` on which
  `λ₊|_S` and `λ₋|_S` are proportional and isotropic for the dual form `Q*_S`.

**A rank-6, `V = 0` infinite run at a special parameter.**
* `U = [[1,2,2,−7,3,5],[0,1,2,−9,3,5],[0,0,1,−1,1,5],[0,0,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]]`, at
  `s² = x* ≈ 1.1408` instead of `2^{1/7}`.
* The parameter is a threshold where `ψ` kills the rational vector `e₁ − e₂ + e₃`.
* Three particles with all pairings 2 (a rank-one triple) run subtractive Euclid.
* TS fires at step 0.

---

## 6. What remains for full completeness: one regime

With Pair, TS, ICC and `J`, plus "`ρ < 0` ⇒ NO", every regime of an infinite run is now closed except:

**Open regime (★).** `Z ≠ ∅`, the internal `Z`-Gram entries **tend to infinity**, the `Z`-lattice `M` is
indefinite with `p(M) ≥ 2` positive directions, and one of:
* (★a) `V ≠ 0` and `|Z| ≥ 3` (a blind block whose Gram escapes);
* (★b) `|Z| ≥ 4` with `n ≥ 5`, or `n = 4` with `V ≠ 0`.

All rules are silent along the run.

What is known about (★):
* `J(Z)` is a positive constant, while `h_Z → 0` and `E_Z⁻¹` grows. Expanding `E_Z = I + B` writes
  `J(Z)` as a sum over increasing paths `h_{i₀}B_{i₀i₁}⋯B_{i_{ℓ−1}i_ℓ}h_{i_ℓ}`. Only the end factors
  are known to vanish.
* A complete rule set needs either:
  * a dynamical reason why the escaping Gram forces a TS, ICC or `J` witness, or a projective /
    contracting return of some subsystem; or
  * a new structural witness for escaping blocks.
* For `V = 0` with `|Z| = 3`, (★) cannot occur.
* For `n = 4` and `V = 0`, (★b) cannot occur: the end-minor formula forces TS.
* Cost: each rule should stay polynomial-time per step.

---

## 7. Tools that have worked

* **Thresholds lie on a torus.** Every test is the sign of `sλ₊(w) + λ₋(w)/s` for an integer `w`. When
  `χ_c` is irreducible and palindromic, `λ₋ = ±σ(λ₊)` with `σ: ρ ↦ ρ⁻¹`. So the threshold of `w` is
  `−λ₋(w)/λ₊(w) = ∓σ(u)/u`, where `u = λ₊(w)`. This is a rational point of the norm-one torus of
  `K/K⁺`.
* **Parameter intervals (Lemma G).** The covectors that reproduce a whole run form a convex set in
  `ψ + B`, where `B` is the space of covectors bounded on the run. On the beacon pencil, the interval of
  `s²` reproducing the run is nondegenerate iff `λ±` stay bounded on the run.
* **Arithmetic coordinates.** `A(z,z') = Tr_{K/Q}(β u σ(u'))`, so root norms lie on a trace-one slice of
  a lattice in `K⁺`. The norm-one units `{κ : κσ(κ) = 1}` act as automorphisms of the χ-lattice and
  rescale `s`.
* **Diophantine bounds.**
  * The Schmidt subspace theorem, applied to the field embeddings and to difference vectors living in
    fixed rational subspaces.
  * Baker–Wüstholz on unit orbits.
  * `s²` has degree `n + 1`, so it lies in no field of degree prime to `n + 1` built from `K`; this kills
    exact coincidences.
* **Dynamics.**
  * A potential `log ψ + c·(hyperbolic distance)` drops at large-`α` moves.
  * With Pair silent, admissibility is purely combinatorial: a move is admissible iff the pairing is
    positive and the pair is wiggle-adjacent.
  * Late states with all `|G| ≥ 2` have only consecutive pairs wiggle-adjacent.

## 8. What has been tried and does not work

This section is here so you do not repeat dead ends. Every item comes with its counterexample. The
certified examples were checked with exact or outward-rounded interval arithmetic.

### 8.1 Hoping the algorithm always halts: false

| name | move rule | `U` | parameter | mechanism | heights |
|---|---|---|---|---|---|
| **A** | greedy (largest decrease); also first-found | `U1` (rank 4, `ρ ≈ 32.09`, signature `(2,2)`) | one algebraic `s* ≈ 0.6015461` | pair regime (`α = 3`) | `→ 0` geometrically |
| **B** | some admissible sequence ("any step") | `U2` (rank 5, signature `(3,2)`) | `s = 1.12`, and an open interval of `s` | Markov (rank-one) triple doing subtractive Euclid | `→ K > 0` |
| **C** | first-found | rank 4, `ρ = (7+3√5)/2`, `A` degenerate | `s = 2` | pair at positions `(0,1)` | `→ 0` |
| **D** | **first-found at the default `s`** | `U_m` (rank 5) | `2^{1/12}`, every rational `s ≠ 1`, all but countably many `s` | Markov block whose alternating vector lies in `ker B = ker(c+1) ⊆ V`, so `K = 0` for every `s` | `→ 0` |
| **E** | first-found, at a "SELECT" order | rank 6 (§5) | `2^{1/14}` and `28/25` | `K = 0` Markov block at the end of the order | `→ 0` |
| **U8, U9, U10** | first-found at the default `s` | ranks 8, 9, 10 | default `s`, every rational `s ≠ 1` | tubular positive semidefinite block with `(1 − c_M)M ⊆ V`. `U10` has `ker B = 0`, and its `V` comes from another factor of `χ_c` | `→ 0` |

```
U1  = [[1,-3,3,-1],[0,1,0,-4],[0,0,1,-4],[0,0,0,1]]
U2  = [[1,-2,2,0,3],[0,1,-2,-2,-2],[0,0,1,3,1],[0,0,0,1,-1],[0,0,0,0,1]]
U_m = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]]          # "D"
U8  = [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],
       [0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]
```

* **Every** loop known at the default parameter lives inside the blind subspace `V`.
* All of them are caught by TS or ICC within 13 steps.

### 8.2 Changing the parameter `s`: cannot help when `V ≠ 0`

* Every pencil member `sλ₊ + λ₋/s` vanishes on `V`, so D, E and U8 loop at every `s` tested.
* Even for `V = 0`, special algebraic parameters carry infinite runs.
  * Pair regimes occur at isolated `x* ∈ K(μ)`.
  * The rank-6 example of §5 runs a rank-one-triple Euclid at a threshold `x* ∈ Q(ρ)`.
  * So "every infinite run ends in a pair regime" is false at special `x`.

### 8.3 Changing the move rule or the order: still loops

* **Greedy** (largest decrease): loops on A. On `U_m` it is numerically infinite too.
* **"Any admissible move"**: loops on B.
* **Cyclic rotation** `(γ₁, …, γₙ) → (γ₂, …, γₙ, c⁻¹γ₁)` as an extra move, used lazily or greedily:
  * the loops persist at the default `s`, on E, D and D′;
  * the trap vector in `V` is `c`-stable, and rotation applies `c^{±1}`, so it cannot leave the blind
    subspace.
* **Choosing a special order first** (the "SELECT" front end): E passes SELECT and loops.

### 8.4 Weaker detectors: evaded

* **The rank-one-triple detector** ("three state vectors with pairwise Gram entries `±2` and product
  `+8`"), with or without the Salem/quadratic test R1, is evaded by U8, a certified loop. The tubular
  block is semidefinite of rank 4, not a rank-one triple. R3 or TS is needed.
* **R1** (the test "ρ is Salem or quadratic") fails on every known loop.
* **Pair + TS without ICC** cannot see negative pairings. Negative `Z`-pairings can grow while every
  positive pair stays unbalanced, which is the reason ICC exists.
* **"The root window is infinite, so some witness must exist"** is false.
  * A rank-one Markov block with `K = ψ(W) ≠ 0` has infinitely many roots of bounded height.
  * Yet every root pair in it has `A = ±2` and `D = (h ∓ h')² > 0`, so there is no Pair or null-pair
    witness. (The first-found run halts there anyway.)
  * So completeness must use the dynamics, not just the set of reachable roots.

### 8.5 Evaders of Pair + TS + ICC at special covectors `ψ`

These are infinite runs of rank-3 blocks at a special `ψ` that keep all three rules silent. Neither is
at the actual beacon.

* **Example 1.** `U = [[1,2,2],[0,1,−2],[0,0,1]]` (the ideal `(2,2,2)` triangle),
  `ψ = (−1, φ − 1, −(2 − φ))`, with `φ` the golden ratio.
  * It is periodic with 2 Grams, and its heights fall below `10⁻⁸⁴` within 400 steps.
  * It has exact tangency, `Q*_M(ψ) = 0`, and a rational kernel vector, `ψ(1,1,−1) = 0`.
  * The rule TAN′ catches it.
* **Example 2.** `U = [[1,3,3],[0,1,−3],[0,0,1]]`, `ψ = (−(2 − √3), −(√3 − 1), −1)`.
  * It is periodic with 4 Grams, with heights below `10⁻¹¹⁵`.
  * TAN′ does not apply.
* **Requirement at the actual beacon.** To occur there, either example needs an exact coincidence:
  * `λ₊|_M ∥ λ₋|_M`, isotropic for the dual form;
  * a rational kernel vector in `V`;
  * hence `V ≠ 0` and `n ≥ 6`.

  Whether this embeds in an actual input is open.
* **Four-particle cascades off the pencil.** For general `ψ` in rank-4 `(2,2)` blocks, cascades of
  44–60 steps with all four vectors growing exist when no rules are applied.
  * In three of the four blocks tried, TS fires at step 0.
  * In the fourth, pruning by TS + ICC leaves only short, effectively three-particle paths, and Pair
    fires on them.
  * So a proof must use the pencil structure or the rules; the geometry of `(2,2)` alone is not
    enough.

### 8.6 Proof strategies that fall short

* **Potentials plus single-vector Diophantine bounds.** The potential `log ψ + c·(hyperbolic distance)`
  forces `ψ ≲ ‖z‖^{−c}` with `c < 1` (`c < 0.42` without Pair).
  * Near generic boundary directions in signature `(2,2)`, roots with `ψ ≈ ‖z‖^{−1}` are plentiful, so
    no such potential can give a contradiction.
  * This worked in rank 3, where the generic exponent is 0, and near special directions, but not in
    general.
* **Using Pair as a pruning heuristic in cone searches**, i.e. checking it at a cone's centroid, is
  unreliable. Pair is quadratic in `ψ`, and it misses the isolated evaders of §8.5.
* **Shadowing or periodicity arguments** need a bounded Gram. Infinite runs with vanishing heights
  always have an unbounded Gram.

### 8.7 Perturbing the beacon off the pencil: not cheap

* Taking `ψ' = ψ + εη`, with `η` rational and nonzero on `V`, makes `V` visible.
* On the YES side, `ψ'` keeps the same chamber only for `ε < h_*/(n·E·max|η|)`, with `E` the entry cap
  and `h_*` the Liouville height bound. That is astronomically small, and it has not been checked
  against the formal YES proofs.
* On the NO side, it reduces to the `V = 0` question.

### 8.8 Noncrossing states: not a usable signal

* The Speyer–Thomas noncrossing test (relative to `U`) holds on loop states only during the transient,
  before the trap block locks in.
* On YES descent graphs, only 30–80% of the states are noncrossing. So "crossing ⇒ NO" is not sound as
  it stands.

### 8.9 From earlier prover rounds: valid but insufficient

* **Contracting-return rule** (sound). With histories keyed by the Euler Gram, fire when `ψ|_M Tᵏ → 0`
  for the return map `T`. It is subsumed by `J`, which needs neither history nor cyclicity.
* **Phase rule for a recurring full Gram** (sound). It is redundant, since a bounded full Gram never
  occurs.
* **COX3** (Coxeter trace `≤ −2` on an indefinite triple) is sound but implied by TS.

* **Full-itinerary replay rule.** At a repeated full Gram, fire if the recorded guards keep their signs
  under the replay scaling. It is sound, but a bounded full Gram cannot occur on an infinite run (§4),
  so it never helps with completeness.
* **Subsystem return without a return.** The rule of §3 needs an exact projective return of a
  subsystem. No argument yet forces one, even when the subsystem's Gram is bounded. The history reset
  cannot be dropped from its soundness proof.
* **A bounded block Gram does not give a bounded full Gram.** The pairings with particles outside the
  block can grow.
* **Tangency as a NO rule when `V ≠ 0`.** Real proportionality of two `K`-valued rows on a rational
  triple does not give a rational kernel vector. A single row can have three `Q`-independent entries.
  So tangency alone is not a sound NO certificate there.

Please state clearly which parts of any argument are complete and which rely on unproved claims, and
give exact versions of any cited theorems. Each new rule needs:
* its exact definition;
* a soundness proof from the obtuse-shadow principle, or from another argument that it never fires on a
  run that would end obtuse;
* its cost per step;
* the regimes it closes, and how they fit into a proof of completeness for every input.
