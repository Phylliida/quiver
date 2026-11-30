# Attempt: a linear-in-X descent bound via macro-depth (2026-11-29, in progress)

Goal (`PROVER-PROMPT-DESCENT.md` v5): some strategy reaches `Π_φ` in `c·n^k(X+1)` macro-steps, for every symmetric
GCM `A`. Plain depth fails because affine pieces make it exponential in `X` (`e₁ + mδ` has depth `m+1` in
`Ã₁`). **Idea:** measure depth in the target Coxeter system with whole affine parabolic elements as single
letters.

## Definitions
* `(W, S_Π)` is the Coxeter system with `S_Π = {s_π : π ∈ Π_φ}`.
* An **affine parabolic** is `J ⊆ Π_φ` whose Gram matrix is connected affine (PSD of corank 1).
* A **macro-word** is `g_1 ⋯ g_m`, where each letter `g_i` is a simple reflection `s_π` or an arbitrary element of
  some `W_J` with `J` an affine parabolic. The **macro-length** `mℓ(w)` is the least `m` with `w = g_1⋯g_m`.
* **Macro-depth:** for `β ∈ P`, `md(β) = min{mℓ(w) : w(β) ∉ P}`. Always `md ≤ dp`.

## (1) Proved: `md(β) ≤ poly(n)·(1 + log₂(h(β)/h_min))`
* Run the auxiliary descent of `β`: reflect at `π_i ∈ Π_φ` with `⟨β, π_i⟩ > 0` until `β` is simple, then once
  more. Its product `w_aux` has `w_aux(β) ∉ P`.
* **Block bound** (PROVER-PROMPT-DESCENT §4).
  * With bins of ratio `q = 513/512` on the `Π_φ`-coordinates (all `≤ h(β)/h_min`), there are at most
    `B = n(1 + ⌊X_β/log₂q⌋)` bin changes.
  * Every stretch between bin changes fires a PSD set `D`.
* **Grouping a stretch.** Its product lies in `W_D = Π_c W_{D_c}` (commuting connected components). Each affine
  component contributes one macro-letter. Each finite component contributes an element of a finite Weyl group,
  of reduced length at most its number of positive roots, `≤ C(|D_c|+3, 3)` (classification-free bound).
* **Total.** `md(β) ≤ B + (B+1)(n + C(n+3,3)) + 1`, which is `O(n⁵·(1 + X_β))`.

## (2) Proved: firings do not increase macro-depth
* **Claim.** Let `y, σ ∈ P` with `p = ⟨y,σ⟩ > 0` and `y′ = y − pσ ∈ P`. Then `md(y′) ≤ md(y)`.
* **Proof.**
  * Take an optimal macro-word `w = g_1⋯g_m`, with `w(y) ∉ P`, expanded into simple letters
    `w = s_{π_1}⋯s_{π_N}`.
  * If `w(y′) ∉ P` we are done. Otherwise `w(σ) ∉ P`, since `w(y) = w(y′) + p·w(σ)`, and a real root that is a
    positive combination of positive roots is positive.
  * Let `t` be maximal with `s_{π_t}⋯s_{π_N}(σ) ∉ P`, and put `v = s_{π_{t+1}}⋯s_{π_N}`. Then `v(σ) = π_t`, so
    `s_{π_t} = v s_σ v⁻¹`, and `w s_σ = s_{π_1}⋯\widehat{s_{π_t}}⋯s_{π_N}`.
  * Deleting a letter inside a macro-letter `g_i ∈ W_J` leaves an element of `W_J`; deleting a single `s_π`
    removes that letter. So `mℓ(w s_σ) ≤ m`, and `(w s_σ)(y′) = w(y) ∉ P`. ∎
* **Strictness.** `md(y′) ≤ md(y) − 1` whenever the deleted position is a single-letter `g_i`.
* **Corollary.** Affine macro-firings, being compositions of firings, do not increase `md`. Plain Euclidean
  steps are firings.

## (3) Key observation: deletions inside one affine letter come from a PSD set of state vectors
* Fix the macro-word of `y` and update it by deletion at each firing, without re-optimizing. Suppose a run of
  consecutive firings at `σ₁, σ₂, …` all delete inside the same letter `g_i ∈ W_J`.
* The macro-suffix `u = g_{i+1}⋯g_m` is unchanged during the run. Each `v_k = (\text{tail of } g_i)·u`, so
  `u(σ_k) ∈ (\text{tail})⁻¹(π_{t_k}) ⊂ Φ_J`, the root system of `J`.
* So all `u(σ_k)` lie in `span J`, where the form is PSD. **The fired state vectors of the run span a PSD
  subspace: their Gram matrix is PSD.**
* Hence the run is a play inside a PSD subset of the state set `S`: finite components (bounded length) and
  affine components (one macro-firing each, if the strategy jumps maximal affine plays).

## (4) Gaps (what is not yet proved)
1. **Run switching.** Runs in different affine letters can alternate without any strict decrease of `mℓ`. A
   deletion in `g_{i′}`, `i′ > i`, changes the suffix of `g_i`. We need a bound on the number of runs, e.g. a
   refined potential `Σ_letters cost(g)` with `cost(s_π) = 1` and `cost(g ∈ W_J) = 1 + log₂(1 + ℓ_J(g))`. Then
   show a maximal state affine play drops the cost of the corresponding target letter by `≥ 1` (halves its
   translation length).
2. **Strategy property.** The reduction strategy must fire every run inside a PSD subset of `S` with `O(1)`
   macro-steps. That is, process PSD components with jumps, as the PSD-case strategy in the prompt does. It
   must also stay within the uniform-growth framework for non-PSD stretches.
3. ~~**Sign-flipped Euclidean steps and dihedral compressions.**~~ **Closed** (see (5)).
4. **Assembly.** With (1)–(3) and gaps 1–3: total macro-steps
   `≤ Σ_i md(γ_i)` (strict drops) `+ (#runs)·O(n + C(n+3,3))` `+` (thick steps and repairs, `O(nX)` by `Ψ`).
   This would be `O(n⁷X)` or similar.

## Status
(1) and (2) are proved here; (3) is a clean observation. Gap 1 is the real difficulty: it is the same
phenomenon as the "triply small firings" of the prompt, seen on the target side.

## (5) Proved: weak monotonicity for sign-flipped steps and compressions (closes gap 3)
* **Ray fact (writeup, proof of the rays lemma).** In an infinite dihedral reflection subgroup `⟨s_x, s_y⟩`, with
  canonical roots `β₁, β₂`, the positive roots form two rays `a_k`, `b_k` on which `φ` increases. For every
  `w ∈ W`, the roots of a ray sent out of `P` by `w` form an initial segment. So
  **`md` is nondecreasing along each ray** (the same `w` works for every earlier root).
* **Sign flip** `y ↦ y′ = αx − y` (`α ≥ 2`, `h(y′) < h(y)`). `x`, `y`, `y′` lie on one ray with `y′` before `y`,
  so `md(y′) ≤ md(y)`.
* **Compression** (`α = 2`, `h(y) < 2h(x)`; affine dihedral, `δ = y − x = β₁ + β₂`, `x = β₁ + kδ = a_k`,
  `y = a_{k+1}`). The outputs are `β₁ = a₀` and `β₂ = b₀`. Match `x ↦ β₁` and `y ↦ β₂`.
  * `md(β₁) ≤ md(x)`, by the ray fact.
  * `β₂ = a₁ − 2β₁` and `⟨a₁, β₁⟩ = 2`, so `β₂` is a firing of `a₁`. By (2), `md(β₂) ≤ md(a₁) ≤ md(a_{k+1}) = md(y)`,
    the last step by the ray fact (`k + 1 ≥ 1`).
* So **every macro-step of the prompt's §3 weakly decreases `Σ_i md(γ_i)`**, for a suitable matching of
  positions in compressions.

## (6) Gap 1, refined
* **Transported play.** With the macro-word `w = A·g_i·u` of `y` and a firing at `σ` deleting inside `g_i`, we
  have `w s_σ = A·(g_i s_r)·u` with `r = u(σ) ∈ Φ_J`. So the letter becomes `g_i ↦ g_i s_r`, with
  `ℓ_J(g_i s_r) < ℓ_J(g_i)`, i.e. `g_i(r) < 0`. A run inside `g_i` is a descent of `g_i` by reflections `s_r` with
  `r ∈ u(S_run) ⊂ Φ_J`.
* **State side.** `S_run` is PSD (observation (3)), so the state strategy processes it as finite components plus
  affine macro-firings over an affine `J′ ⊆ S`. `u(J′)` is an obtuse set of roots of `Φ_J`, the simple system of a
  reflection subgroup `W′ ⊆ W_J`.
* **What is missing.** A maximal affine play over `J′` makes `u(y)` antidominant for `W′`. This shortens `g_i` by a
  large amount when `W′` has full rank and finite index in `W_J`, but not obviously otherwise (`W′` of lower rank,
  or a proper translation sublattice).
  * **Needed:** a cost on affine letters, e.g. `1 + log₂(1 + ‖translation part‖)`, that each maximal state
    affine play lowers by `≥ 1`.
  * **And:** a bound on how often runs can switch between letters without a strict drop.
* **Gap 2 ties in.** The uniform-growth (REDUCE) strategy already processes PSD phases with jumps (finite
  components bounded, affine components one macro-firing). What must be shown is that its phase count is paid
  for by drops of the refined `md`, not by a per-reduction witness count.

## (7) Reformulation of gap 1 via inversion sets (heuristic, assumes reduced expansions)
* **Positions are inversions.** For a reduced expansion `w = s_{π_1}⋯s_{π_N}`, position `t` corresponds to the
  inversion `β_t = s_{π_N}⋯s_{π_{t+1}}(π_t) ∈ N(w) = {β > 0 : w(β) < 0}`. The fold argument deletes exactly the
  position with `β_t = σ`. So a firing at `σ` (in the case `w(y − pσ) ∈ P`) removes `σ` from `N(w)`, and it
  needs `σ ∈ N(w)`.
* **Letters partition the inversions.** The letters split `N(w)` into blocks: a single letter at slot `i`
  contributes the singleton `{u_i⁻¹(π)}`, and an affine letter `g_i` contributes `u_i⁻¹(N(g_i))`, a subset of
  `u_i⁻¹(Φ_J^+)`. Here `u_i = g_{i+1}⋯g_m`. Then `md` = number of blocks for an optimal `w`.
* **The firing deletes inside the block that contains `σ`.** So gap 1 asks: as `y` moves, can state vectors
  `σ ∈ S` keep landing in large affine blocks of different letters, alternately, without ever emptying a block or
  hitting a singleton? Within one reduction `S` is fixed, but `w` changes by `w ↦ w s_σ`. That changes the
  blocks by the action of `s_σ` on the inversion sets.
* **Caveat.** The concatenation of reduced words for the letters of an optimal macro-word need not be reduced
  overall. Then a reflection may correspond to several positions. A rigorous version must handle this, e.g. by
  choosing `w` minimizing `(mℓ, ℓ)` lexicographically.
* **Next experiment idea.** For small wild matrices with affine sub-diagrams, compute `Π_φ`, the auxiliary-descent
  macro-word of the top vector, and the block containing each fired `σ` along ACCEL-R reductions. Check whether
  blocks alternate.

## (8) Experiment (macrodepth_exp.py, 2026-11-29)
* **Setup.** ACCEL-R with single firings, run on four small wild GCMs with affine sub-diagrams: `Ã₁` plus a vertex,
  two `Ã₁`, `Ã₂` plus a vertex, and `Ã₁` inside a 5-cycle. Take `φ = λ∘w⁻¹` with random words `w` of length up to 90
  and `λ ∈ [1, 10⁴]`.
* **Labels.** A firing's block is that of the step at which `σ` turns negative in the top vector's greedy
  auxiliary macro-word (maximal PSD runs; affine components as one letter).

| Run | Result |
|---|---|
| words ≤ 40, `λ ≤ 10³`, 60 trials | longest affine run without a single-letter hit 5–8; at most 30 switches between affine letters per family; reductions ≤ 14 firings |
| words ≤ 60, `λ ≤ 5000`, 25 trials | proxy `U = Σ` (greedy letters) never goes more than **6 macro-steps without a strict drop** |

* `U` is only an upper bound for `md`, and it occasionally increases (up to 56 times per family), which `md` itself
  cannot do by (M2)–(M3).
* **Reading.** The key statement, a polynomially bounded number of macro-steps between strict drops of `Σ md`,
  looks true in practice, with a small constant. Alternation between affine letters occurs but stays short.
* **Caveats:** small `n` (3–5), a recomputed greedy proxy rather than tracked optimal macro-words, and single
  firings with no affine jumps.
