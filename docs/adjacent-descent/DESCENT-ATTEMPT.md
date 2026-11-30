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
3. **Sign-flipped Euclidean steps and dihedral compressions.** Prove weak monotonicity of `md` for them (an
   analogue of the rays lemma for macro-words).
4. **Assembly.** With (1)–(3) and gaps 1–3: total macro-steps
   `≤ Σ_i md(γ_i)` (strict drops) `+ (#runs)·O(n + C(n+3,3))` `+` (thick steps and repairs, `O(nX)` by `Ψ`).
   This would be `O(n⁷X)` or similar.

## Status
(1) and (2) are proved here; (3) is a clean observation. Gap 1 is the real difficulty: it is the same
phenomenon as the "triply small firings" of the prompt, seen on the target side.
