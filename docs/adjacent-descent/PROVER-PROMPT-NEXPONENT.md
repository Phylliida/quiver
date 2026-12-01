# Prover prompt: accelerated root descent in c·n⁶·(X+1) macro-steps

This prompt is self-contained.
* **[proved]** marks a statement whose proof is complete; you may use it without proof.
* **[data]** marks computations.

## 0. The task

**Prove Theorem N (§3).** Give a deterministic descent strategy and a complete proof that it reaches the target
simple system in at most `c·n⁶·(X+1)` macro-steps, with an explicit absolute constant `c`.

**Only a complete proof is wanted.**
* It must cover every connected symmetric generalized Cartan matrix that is not positive semidefinite, of every rank
  and type, wild and indefinite included.
* The exponent of `n` must be at most 6, and the dependence on `X` must stay linear.
* **Not wanted:**
  * bounds for special classes of matrices;
  * exponents larger than 6;
  * bounds with a worse dependence on `X`;
  * partial potentials;
  * lower-bound examples;
  * descriptions of where an argument stops.
* If an approach leaves a case open, keep working on that case, then write up the complete argument.

**Why it matters.** This descent is the expensive step of a polynomial-time algorithm for mutation-acyclicity of
quivers. The best proved bound (§4) is `10¹³·n¹⁷·(X+1)` macro-steps. The other steps of the algorithm cost far less
in `n` (§2.6).

## 1. Setting

**Form and roots.** `A` is an `n × n` integer matrix with `a_ii = 2` and `a_ij = a_ji ≤ 0`, connected and **not**
positive semidefinite.
* The form is `⟨x,y⟩ = xᵀAy` on `ℤⁿ`, with simple roots `e_1, …, e_n`.
* The simple reflections are `s_i(x) = x − ⟨x,e_i⟩e_i`, and `W = ⟨s_i⟩`.
* The real roots are `Δ_re = W·{e_i}`. Each is all `≥ 0` or all `≤ 0`, and `s_β(x) = x − ⟨x,β⟩β`.
* A set `J` of roots (or of nodes) is *PSD*, *finite* or *affine* according to the type of its Gram matrix. "Affine"
  means connected, PSD and of corank 1, with primitive null root `δ_J > 0`.

**The functional.** `φ : ℤⁿ → ℝ` is linear with two properties:
* **generic:** `φ(β) ≠ 0` for every `β ∈ Δ_re`;
* **finite inversion set:** `{β ∈ Δ_re⁺ : φ(β) < 0}` is finite.

Heights are `h = φ`, and `P = {β ∈ Δ_re : φ(β) > 0}`.

**Tits cone facts [proved].**
* There is a unique `w ∈ W` with `P = wΔ_re⁺`. The target simple system is `Π_φ = {we_1, …, we_n}`.
* Every element of `P` is a nonnegative integer combination of `Π_φ` (its *target coordinates*).
* Every root in `P` has height `≥ h_min := min φ(Π_φ) > 0`.
* `φ` is strictly positive on every nonzero element of the imaginary cone.
* Two roots `x, y ∈ P` with `⟨x,y⟩ > 0` have different heights.

## 2. States, macro-steps, tools

### 2.1 States and moves
* **States.** A state is a `ℤ`-basis `Γ = (γ_1, …, γ_n)` of `ℤⁿ` consisting of roots in `P`. The start is
  `γ_i = ±e_i`, signed into `P`. Put `H₀ = max φ(γ_i)` at the start and `X = log₂(H₀/h_min)`.
* **The move.** Pick `i ≠ j` with `α = ⟨γ_i,γ_j⟩ > 0`, and replace `γ_i` by `ε(γ_i − αγ_j)`, with `ε = ±1` chosen
  so that the result is in `P`. The move is *admissible* if the height at position `i` strictly decreases.
* **[proved]** Moves preserve the property of being a state.
* **[proved] Obtuse-state theorem.** A state whose off-diagonal pairings are all `≤ 0` equals `Π_φ` up to order.

### 2.2 The four macro-step types

Let `x, y` be state vectors with `α = ⟨x,y⟩ > 0` and `h(x) < h(y)`.
1. **Move:** one admissible move.
2. **Euclidean macro-move** on `(x, y)`.
   * If `α = 2` and `h(y) < 2h(x)`: replace `(x, y)` by the canonical simple roots of the infinite dihedral group
     `⟨s_x, s_y⟩` with respect to `φ`. In closed form, with `δ = y − x` and `k = ⌊h(x)/h(δ)⌋`, the new pair is
     `a = x − kδ` and `b = (k+1)δ − x`.
   * Otherwise: replace `y` by `±(y − αx)`.

Now let `S` be a set of state vectors with pairwise pairings `≤ 0`, let `y` be another state vector, and put
`p_σ = ⟨y,σ⟩`.

3. **Firing** at `σ ∈ S`: `y ↦ y − p_σσ`. It is *allowed* iff `p_σ > 0` and `h(y) − p_σh(σ) > 0`.
4. **Affine macro-firing** over `J ⊆ S` with affine Gram matrix: replace `y` in one step by the endpoint of a
   maximal allowed play firing only nodes of `J`. This is computed in closed form.

**T-positions and folds.**
* `y` is a *T-position* for `S` if every `p_σ ≤ 0`, or if some `σ` has `p_σ > 0` and `p_σh(σ) ≥ h(y)`. In the
  second case the fold is *blocked* at `σ`.
* A *fold* of `y` modulo `S` is a sequence of firings and affine macro-firings ending at a T-position.

**Requirements on a strategy.**
* Every macro-step is one of the four types.
* Every macro-step, and every decision between macro-steps, is computable in time polynomial in `n` and the bit
  size of the input and the current state.
* The target chamber `w` may be used; it is computed in preprocessing (§2.6), and that computation is not counted as
  macro-steps.

### 2.3 Standard tools [proved]

* **(P) Pattern lemma** (classification-free). If a set `T` of nodes or roots is not PSD, it contains `K` with
  `|K| ≤ 10` and integer weights `1 ≤ v_i ≤ 231` such that `Σ_{i∈K} v_i ⟨σ_i,σ_j⟩ ≤ −1` for every `j ∈ K`. `K` can
  be taken connected.
* **(F) Fold costs.** A fold over an obtuse set whose components are finite or affine takes at most `(|S|+1)³`
  macro-steps: a finite component needs at most `|Φ_F⁺|` firings, and an affine component one macro-firing.
* **(N) Finite normalization.** Let `J` be finite of rank `r`, with `r` state vectors forming a lattice basis of
  `ℤ^J`. Plain largest-decrease moves among them reach the target simple system of `Φ_J` in at most `30r` moves.
* **(PE) Pending obtuse sets.** Let `Σ` be linearly independent roots of `P` with pairwise pairings `≤ 0`, and `G`
  their Gram matrix.
  * **(i)** If `x ≥ 0`, `x ≠ 0` and `Gx ≤ 0`, then `φ(Σ x_σσ) > 0`.
  * **(ii) Imaginary-cone form.** If moreover `Σ` is connected and `Gx < 0` entrywise, then `z = Σ x_σσ` lies in the
    imaginary cone. The reason: `Σ` is the canonical simple system of `W_Σ = ⟨s_σ⟩` (Dyer), `z` is
    `W_Σ`-antidominant, and the imaginary cone of a reflection subgroup lies in that of `W`.
  * Hence `φ(vz) > 0` for every `v ∈ W`, in particular `φ(s_y z) > 0` for every real root `y`.
  * **Caution:** (i) does not apply directly to the functional `φ∘s_y`, because members `σ` with `⟨y,σ⟩ > 0` are
    negative for it. Use (ii).
* **(D) Dominance.** If `x, y ∈ P` are independent, `h(y) > h(x)` and `p = ⟨x,y⟩ ≥ 2`, then `y ≥ μ_p x` in target
  coordinates, where `μ_p = (p + √(p²−4))/2`.
  * Every macro-step leaves every target coordinate of every state vector non-increasing.
  * A sign-reversing step `y' = px − y` with `p ≥ 3` has `h(y') < h(y)/4`.
  * A Euclidean compression lowers the product of the two heights by a factor greater than 4.
* **(Bits)** Every state coordinate in the standard basis is at most `(n−1)!·2^{nX}`.

### 2.4 Imaginary-direction comparison [proved]

If `u, v ∈ P` are independent with `h(v) > h(u)` and `q = ⟨u,v⟩ ≥ 2`, then `v − μ_q u` is a limit of positive real
roots divided by scalars tending to infinity. Consequently `⟨v − μ_q u, z⟩ ≤ 0` for every `z = Σ_{i∈K} v_iσ_i`
built as in (P) from an obtuse set of roots in `P`.

### 2.5 Witnessed folding (one phase) [proved cost]

To fold `y` over an obtuse set `S`, maintain a PSD subset `I ⊆ S`, initially empty, and repeat:
* If `y` is a T-position for `S`, stop.
* Otherwise let `σ_j` be the least-index element of `S` with positive pairing.
* If `I ∪ {σ_j}` is PSD: fire `j`, add it to `I`, and fold over `I` using (F).
* Otherwise: fire `j`, choose a connected pattern `K ⊆ I ∪ {σ_j}` by (P) (deterministically, depending only on its
  Gram matrix), and clear `I`. This is a *reset charged to `K`*.

Every node of the pattern of a reset has fired during the phase ending at that reset. A phase costs at most
`2(n+1)⁴` macro-steps.

### 2.6 The rest of the algorithm [proved; for context]

* The target chamber `w` is computed with at most `5000·n³·ln(n+2)·(X+1)` closed-form chamber advances, without
  touching the state ("witnessed descents").
* Bins are located exactly.

## 3. Theorem N (the goal)

> **Theorem N.** There is a deterministic strategy satisfying the requirements of §2.2 which, for every connected,
> not positive semidefinite, symmetric generalized Cartan matrix `A` of size `n` and every admissible `φ`, goes from
> the start to `Π_φ` in at most `c·n⁶·(X+1)` macro-steps, with `c` an explicit absolute constant.

## 4. The best proved bound: `10¹³·n¹⁷·(X+1)` [proved]

**The strategy.**
* *Bins:* `B_i = ⌊log₂(h(γ_i)/h_min)⌋`. An *epoch* ends whenever some bin decreases.
* Process the occupied bins from lowest to highest. For the current bin `b`, let `S = {γ_i : B_i < b}`. By
  induction `S` is obtuse.
  1. For each root `y` in bin `b`, in index order, fold `y` over `S` by witnessed folding (§2.5).
  2. If any macro-step decreases a bin, restart the epoch.
  3. If a fold blocks, perform the Euclidean macro-move on the blocking pair, and restart the epoch.
  4. Once all roots in bin `b` are obtuse to `S`, check the pairings within bin `b`. If one is positive, perform the
     Euclidean macro-move on the first such pair and restart the epoch.
  5. Otherwise go to the next bin.
* When all bins are processed, the state is obtuse, hence equals `Π_φ`.

**The proof.**

1. **Height drops.** Within one bin only pairings 1 and 2 occur: pairing `p ≥ 3` would force `h(y) ≥ μ₃h(x) > 2h(x)`
   by (D). In addition:
   * a sign reversal with `p ≥ 3` divides the height by more than 4;
   * a compression divides the product of the two heights by more than 4;
   * a `p = 1` move within a bin halves the taller height.

   So every blocked-pair or within-bin operation ends its epoch. With `Σ B_i ≤ nX` there are at most
   `E₀ = ⌊nX⌋ + 1` epochs.
2. **Deficit potential.** For a pattern `K` with weights `v`, put `z_K = Σ v_iσ_i` and `P_K(y) = ⟨y, z_K⟩`.
   * Firings over an obtuse superset of `K` weakly increase `P_K(y)`. A firing of amplitude `a` at a member of `K`
     increases it by at least `a`.
   * If `h(y) ≥ max_K h(σ_i)`, then (PE)(ii) gives `0 < φ(s_y z_K) = φ(z_K) − P_K(y)h(y)`, so
     `P_K(y) < Σ v_i ≤ 2310`. Since `P_K` is an integer, `P_K ≤ 2309`.
   * With `D_K = max{1, 2310 − P_K}` and `F_K = log₂(D_K + 4620)`, every reset charged to `K` lowers `F_K` by at
     least `1/7200`. The reason: `D_start − D_end ≥ T` (the total amplitude at `K`), and `D_end ≤ 2310 + 231T`,
     because the last firing at node `i` leaves `⟨y,σ_i⟩ = −a_i`.
3. **Amplitude propagation.** Consider a stretch with `K` fixed (connected, `r = |K|`), `y` in a strictly higher bin
   than `K`, and only positive firings changing `y`, which contains `2r − 1` resets charged to `K`.
   * A firing at `i` between firings at a neighbour `j` satisfies `a ≤ b₋ + b₊`.
   * A firing at the tallest member `i*` has amplitude `< H/H_K`, where `H_K = max_K h`.
   * Propagating along a path of length `≤ r − 1` gives `a ≤ 2^{r−1}H/H_K` during the central reset.
   * Hence `F_K ≤ 21 + log₂(H/H_K)` after the central reset.
4. **Exceptional operations.**
   * Firings, affine macro-firings and within-bin firings (whose pivots are obtuse to the lower bins) never increase
     `F_K`.
   * A sign reversal `y' = px − y` increases `F_K` by at most 12, by §2.4 with `q = p² − 2`.
   * A compression `(x, y) ↦ (a, b)` gives `P_K(a) ≥ P_K(x)` and `D_K(b) ≤ (k+1)D_K(y)`, so `F_K` increases by at most
     `log₂(h(y)/h(b))`.
5. **Causal chain.** Put `L = Σ_i log₂(h(γ_i)/h_min)`, which is at most `nX` and nonincreasing.
   * *Statement:* suppose at time `t₀` the positions of `S` are pairwise obtuse, every position outside `S` has
     height `≥ H/2`, and position `i ∈ S` changes before `t₁`. Then
     `log₂(H/h(γ_i(t₁))) ≤ n + 1 + L(t₀) − L(t₁)`.
   * *Proof:* two unchanged positions of `S` cannot interact, and at the first modification of a position the
     partner's height is at most twice its own (by (D) for sign reversals). Trace back to an outside position and
     telescope.
6. **Episodes.** For a fixed tracked position `ℓ` and pattern `K`, an *episode* is a maximal interval with the roots of
   `K` unchanged, containing resets charged to `(ℓ, K)`. Put `R_ε = h(y)/max_K h` at the episode's first reset.
   * By the causal chain, `Σ_ε log₂ R_ε ≤ (n+1)X + (n+1)B`.
   * The number of episodes is `B ≤ E₀`, since `ℓ` is folded at most once per epoch.
7. **Count per pair.** Combining 2–6, the resets charged to `(ℓ, K)` number at most `10⁶(n+1)²(X+1)`.
8. **Total.**
   * There are at most `n·10n^{10}` pairs `(ℓ, K)`.
   * Hence `N_reset ≤ 10⁷(n+1)^{13}(X+1)`, and `N_phase ≤ N_reset + nE₀`.
   * Each phase costs at most `2(n+1)⁴` macro-steps.
   * So `N_macro ≤ 10¹³n¹⁷(X+1)`.

**Where the 17 comes from:**

| source | factor |
|---|---|
| charging per pair `(ℓ, K)`: `n` positions × `≤ 10n^{10}` patterns of size `≤ 10` | `n^{11}` |
| resets per pair | `n²` |
| phase cost: up to `n` enlargements, each followed by an `(F)` fold of cost `(n+1)³` | `n⁴` |

Removing the pattern-subset count would give `n⁷`. Theorem N asks for `n⁶`, which also needs a saving in the phase
cost or in the per-pair count.

## 5. Barriers and dead ends

* **Patterns of size 10 are unavoidable.** Minimal non-PSD sets can have 10 elements (hyperbolic `E₁₀`-type), with
  weights up to 231. The `n^{10}` comes from counting subsets, not from the pattern size. Any improvement must charge
  resets without enumerating all patterns.
* **Per-pattern potentials do not add.** The deficits `F_K` of different patterns are unrelated. Summing their
  initial values over patterns is exactly what costs `n^{10}`.
* **A single global witness is too weak.** The antidominant vector `b` (with `b_j = 3ⁿv_j` on a pattern and
  `3^{n−dist(j,K)}` elsewhere) works as a witness for all of `{1, …, n}`. But its weights are exponential in `n`, so
  the per-reset drop of the corresponding deficit potential is only about `3^{−n}`.
* **The `X²` trap.** Counting resets per fold by bin changes inside the fold costs `poly(n)·X` per fold. Multiplied
  by `nX` epochs, this gives a bound quadratic in `X`. Linearity needs amortization across epochs,
  such as the causal chain.
* **Greedy growth is exponential.** Index-order greedy growth without bins needs exponentially many macro-steps, on
  a triangle on nodes 2, 3, 4 with a pendant node 1 attached to node 2 (all simple edges), with targets `w = t^m` for
  a translation `t` of the triangle.
* **Firing roots are state vectors.** They are not simple roots of `A`, so arguments about the ambient positive
  system (bins of the chamber's antidominant coordinates) do not transfer to folds directly.

## 6. Data [data]

* On the triangle family above, with `m = 4, …, 128`, the strategy of §4 reaches `Π_φ` with:
  * epochs growing from 12 to 27;
  * phases from 41 to 96;
  * fold calls from 20 to 60.

  Each grows by a constant per doubling of `m`, i.e. linearly in `X`. There were 0 resets and 1 compression.
* In all experiments, actual macro-step counts were far below every proved bound.

## 7. What to report

A complete proof of Theorem N:
* the strategy, specified completely;
* every lemma, with proof;
* the explicit constant `c`.

Say exactly which results of §2 and §4 you use, and where you change the strategy of §4.
