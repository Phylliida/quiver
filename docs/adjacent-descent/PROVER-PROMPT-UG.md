# Prover prompt: uniform growth in the height-bounded numbers game (Conjecture UG)

> **Status (2026-11-28): proved** with a polynomial `c(r)` by round 9 (`PROVER-INSIGHTS.md`), pending an
> audit of the closed-form affine macro. Pseudocode of the resulting procedure: `docs/STOPPING-CONDITION.md`.

You are asked to prove a statement about the **numbers game** on a symmetric generalized Cartan matrix. It is
the one missing piece of a decision procedure for mutation-acyclicity of quivers that runs in time
polynomial in the bit size of the input. Everything else in that procedure is proved (some parts on paper
only); §6 explains how this statement is used. You do not need any quiver theory: §1–§2 are self-contained.

This prompt is self-contained.
* **[proved]** means a written proof exists. Several are condensed and **not yet independently audited**;
  you should check rather than trust them.
* **[data]** means computational evidence (exact arithmetic unless said otherwise).

**The task.** Prove Conjecture UG (§2) for every rank `r` and every signature, with an explicit bound
`U_r(X) ≤ c(r)·(X + 1)` and a strategy computable in polynomial time.
* `c(r)` must be explicit. **The full target is `c(r)` polynomial in `r`**: that makes the whole decision
  procedure polynomial in `n` and `log β`. An explicit `c(r)` that is exponential in `r` still solves the
  main case: the procedure is then polynomial in `log β` at every fixed `n`.
* The open cases are listed in §4: Lorentzian matrices whose play leaves hyperbolic space, and matrices with
  two or more negative eigenvalues. A proof must cover them.
* You may use any polynomial-time strategy, not only the straight-line play of §3. Steps must be single
  firings or closed-form affine macro-firings (§2). Counting an arbitrary composition of firings as one step
  is not allowed: it would make the bound meaningless.
* If you cannot finish, report exactly how far your argument gets and which case blocks it.

---

## 1. The height-bounded numbers game

**Setting.**
* `A = (a_ij)` is a symmetric generalized Cartan matrix of size `r`: integers, `a_ii = 2`,
  `a_ij = a_ji ≤ 0` for `i ≠ j`, of any type (finite, affine, hyperbolic, indefinite of any signature,
  degenerate allowed).
* `V` is a real vector space with a symmetric bilinear form `⟨ , ⟩`, possibly degenerate.
  `α_1, …, α_r ∈ V` are linearly independent with `⟨α_i, α_j⟩ = a_ij`. Put `s_i(v) = v − ⟨v, α_i⟩α_i`.
* `h` is a linear functional on `V` with `h(α_i) > 0` for all `i`.
* `y ∈ V` has `h(y) > 0` and integer **positions** `p_i = ⟨y, α_i⟩`.

**Firing.** A firing at `i` is **allowed** if `p_i > 0` and `h(y) − p_i h(α_i) > 0`. It replaces `y` by
`s_i(y) = y − p_i α_i`. In coordinates: `p_i ↦ −p_i`, `p_j ↦ p_j − a_ij p_i` for `j ≠ i`, and
`h(y) ↦ h(y) − p_i h(α_i)`.

**Stopping (T-positions).** A play stops at a **T-position**: either `p_i ≤ 0` for all `i`, or some `i`
has `p_i > 0` and `p_i h(α_i) ≥ h(y)` (a firing at `i` would make the height nonpositive). This is exactly
what the application needs (§6); a play need not continue past a T-position even if other firings are
allowed.

**Size parameter.** Each firing lowers the height by at least `min_i h(α_i)`, so every play stops after at
most `2^X` firings, where
`X = log₂( h(y) / min_i h(α_i) )`.
This order is attained: if `A` has an affine block such as `a_12 = −2`, plays can be translations of length
about `2^X`. Every fired value `p_i h(α_i)` lies in `[min h, h(y))`, and the fired values sum to less than
`h(y)` [proved].

**Affine macro-firings.** Let `J ⊆ {1, …, r}` with `A_J` connected of affine type (positive semidefinite
with one-dimensional kernel): `Ã_k` (`Ã_1` is a pair with `a_12 = −2`), `D̃_k`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8`. An
**affine macro-firing** replaces `y` in one step by the endpoint of an allowed play that fires only nodes of
`J`, computed in closed form. It may be a maximal such play or stop partway (a "partial affine play"); the
application accepts both.

## 2. Conjecture UG

> **Conjecture UG (uniform growth).** There is a function `c(r)` (conjecturally a polynomial) such that for
> every symmetric generalized Cartan matrix `A` of size `r`, every realization `(V, ⟨ , ⟩, α, h)` and every
> starting `y` as in §1, the height-bounded numbers game can be played to a T-position in at most
> `c(r)·(X + 1)` steps, each a single allowed firing or an affine macro-firing, by a strategy computable in
> time polynomial in `r`, `X` and the bit sizes of the data.

Read backwards: root heights grow exponentially and uniformly, except inside affine parabolic subgroups,
where growth is polynomial and can be jumped over in closed form.

---

## 3. What is proved

**Rank `r ≤ 2` [proved].** If `a_12 ≤ −3`, heights shrink by a factor at least 4 per useful firing. If
`a_12 = −2`, one macro-firing suffices (a Euclidean division). If `a_12 ≥ −1`, the play is bounded.

**The straight-line play (SLP) [proved legal, any rank].** Fix a generic point `f'` in the open fundamental
chamber (positions `q_i = −g_i`, `g > 0`; genericity by symbolic perturbation). Follow `λ_T = f' + T·y` for
increasing `T`: apply each firing to both `y` and `f'`, and at each step fire the `i` with `p_i > 0` that
minimises `−q_i/p_i` (the next wall crossed by the segment), stopping before a firing that is not allowed
by height.
* The fired word is reduced (in fact every legal play is reduced), the gallery is the one met by the
  segment, and the walls crossed up to time `T` are the positive roots `β` with `T⟨y, β⟩ > g(β)`.
* The play ends at a T-position or at the dominant end.
* **Genericity matters [data].** With the non-generic choice `f' = h`, adversarial inputs make the line pass
  through an affine face and play 4185 firings at a single parameter value.

**Tools valid in every rank and signature [proved].**
* **Lemma A (dihedral rays).** The crossed walls of an infinite non-affine dihedral reflection subgroup lie
  on one ray. Their values are `V_j = Aλ^j + Bλ^{−j}` with `AB = ⟨z_P, z_P⟩/2`. At most 4 lie in any dyadic
  value range, and if `⟨z_P, z_P⟩ ≤ 0` any two differ by a factor at least `(3 + √5)/2`.
* **Lemma B.** Two real roots with pairing `±2` span an affine dihedral subgroup whose imaginary direction
  is a positive imaginary root, hence lies in the Tits cone and is a cusp. Without affine subdiagrams there
  are no root pairs with `|pairing| = 2`; with off-diagonal entries in `{0} ∪ {≤ −3}`, distinct roots are
  orthogonal or have `|pairing| ≥ 3`.
* **Lemma C.** The star `vW_JC` of a face, intersected with the Tits cone, is convex. So the SLP visits each
  star once, and its crossings there are firings of `J`: an affine block is one macro-step per visit.
* **Lemma F (closed-form affine blocks, all affine types).** Locate the alcove by rounding in the root
  lattice of `J` plus a finite reduction; act on all `r` positions and on the height by Kac's translation
  formula `t_b(v) = v + ⟨v, δ⟩b − (⟨v, b⟩ + ½⟨b, b⟩⟨v, δ⟩)δ`; count crossings in closed form; find the block's
  end by bisection on `T`. [data: agrees with the naive play on 3032 reductions and 1620 games, including
  `Ẽ_8`.]
* Products: for a reducible `A`, step counts of the components add.

**Rank 3, every type [proved; condensed, not audited].** The SLP reaches a T-position within
`146 log₂ B + 173` macro-steps, `B = 2^X`. Finer: reducible `≤ 2⌈log₂ B⌉ + 3`; `A_3` `≤ 6`; `Ã_2` one closed-form
jump; Lorentzian with `y` timelike or lightlike `≤ 44 log₂ B + 46`; Lorentzian with `y` spacelike
`≤ 146 log₂ B + 173`. Ingredients:
* rank-3 symmetric GCMs are reducible, `A_3`, `Ã_2` or Lorentzian (signature `(2,1)`), never compact
  hyperbolic;
* rigidity in the hyperbolic plane: two walls meet at angle `π/2` or `π/3`, are asymptotic, or are at
  distance at least `arccosh(3/2)`; three pairwise intersecting walls are concurrent, at most 3 per point;
* walls whose values lie in one dyadic range pairwise intersect or are asymptotic, so all have an endpoint
  among at most 6 ideal points, giving at most 42 macro-steps per range;
* spacelike `y`: the line is perpendicular to `ℓ = y^⊥`; nested walls on one side differ by a factor 1.5, and
  walls crossing `ℓ` pass within `arcsinh 1` of the foot;
* crossings outside `H²` stay in the caps at **one** ultra-ideal vertex, i.e. they are walls of one
  non-affine dihedral subgroup: at most `2⌈log₂ B⌉ + 1` of them.

**Theorem L: Lorentzian rank `r`, play inside hyperbolic space [proved; condensed, not audited].** Let `A`
be nondegenerate of signature `(r−1, 1)`, any realization, `f'` timelike generic, and suppose **every SLP
crossing is at a timelike point**. Then the SLP with single firings and affine blocks reaches a T-position or
the dominant end within `5^r⌈log₂ B⌉` macro-steps if `⟨z_U, z_U⟩ ≤ 0`, and `5^r(3.42 log₂ B + 4)` if `z_U`
is spacelike (`z_U` the projection of `y` to the span of the `α_i`). Proof outline:
* values in one dyadic range force pairwise `|pairing| ≤ 2` (Lemma A);
* such a family with nondegenerate span has at most `5^{dim}` members, since each root is determined by its
  pairings in `{−2, …, 2}` with a basis inside the family;
* with degenerate span it lies in `ξ^⊥` for a cusp `ξ`. In the chart `⟨μ, ξ⟩ = −1`, every wall not through
  `ξ` is a hemisphere of radius `√2/|⟨γ, ξ⟩|`, at most twice the spacing of the parallel `ξ`-walls. So a
  horoball lies in `star(ξ)`, few `ξ`-walls are crossed outside it, and inside it there are boundedly many
  macro-steps;
* spacelike `z_U`: as in rank 3.

Corollaries: UG with `5^r⌈log₂ B⌉` steps if `z_U` is in the closed future cone; and UG for every `y` if no
vertex of the fundamental simplex is ultra-ideal (every `A_{[r]∖{k}}` finite or affine).

**Partial structure outside hyperbolic space [proved].** For spacelike `λ` in a chamber `D`:
* (O1) every facet wall of `D` meets the polar hyperplane of `λ` or lies in `{⟨·, λ⟩ < 0}`;
* (O2) the set `M_T` of facets whose walls meet the polar hyperplane is non-decreasing along the outside part,
  preserved across crossings, and contains every crossed facet. (`M_T` can be all of `[r]`, so this does not
  finish the proof.)

---

## 4. What is open

1. **Lorentzian, crossings outside `H^{r−1}`.** The rank-3 fact "after leaving `H²` the play stays near one
   ultra-ideal vertex" is **false in rank 4**. Exact counterexample:
   `A = [[2,−10,0,0],[−10,2,0,−1],[0,0,2,−2],[0,−1,−2,2]]`, `p = [10,−36,−46,32]`,
   `g = [8010,8052,166,834]`, `h = [1,1,15,3]`, `h(y) = 2^40`. After the exit the SLP fires `2, 3, 0` (the
   star of the `Ã_1` cusp, at spacelike points), then `1, 0, 1, 0, …` (the star of the ultra-ideal edge with
   `a_01 = −10`); every node is fired.
   * **Conjectured replacement (Lemma O′):** the outside part is a concatenation of at most `c(r)` phases,
     each inside the star of a proper face. [data: 7184 games, ranks 4–7, entries up to 10, budgets up to
     `2^250`: one phase in 7181, two phases in 3 (always a cusp star then an ultra-ideal dihedral star),
     never more; outside crossings always come last.]
   * Modulo Lemma O′, UG holds for every nondegenerate Lorentzian GCM by induction on `r`:
     `U_r(B) ≤ 5^r(3.42 log₂ B + 4) + 2c(r)·max(U_{r−1}(B), N(r) + 1)` [proved modulo O′].
2. **Two or more negative eigenvalues.** Nothing is proved. Only Lemmas A, B, C, F and products are
   available. The key rank-`r` Lorentzian step (values in one dyadic range force pairwise `|pairing| ≤ 2`)
   **fails**: dihedral values are cosh-shaped. There is no hyperbolic geometry to use.
3. **Polynomial dependence on `r`.** The per-range constant above is `5^r`. Natural examples have `O(r²)`
   walls per range; at most 6 were observed.
4. **Degenerate `A`** that is not covered by products of the above.

**[data] for the open cases (exact integer SLP with closed-form affine blocks).**
* 4000 random games, ranks 4–8, 1–4 negative eigenvalues: at most `0.76(X + 1)` macro-steps, at most 3 per
  dyadic range.
* 480 adversarial searches without affine subdiagrams of rank `≥ 3`: at most 4 per range.
* 400 adversarial searches with affine blocks of size up to 5: at most 6 per range, at most `1.04(X + 1)` in
  all, `X ≤ 320`.
* 240 adversarial searches with 2–3 negative eigenvalues, `X` up to 640: at most 6 per range, at most
  `0.79(X + 1)` in all.
* 6000 random games of ranks 2–7 with adversarial slow starts: at most `6.33(log₂ max|p_i| + 1)` steps.

---

## 5. Dead ends and pitfalls

* **Periodic-run detection does not compress affine blocks of rank `≥ 3`.** On an `Ã_2` triangle it needed
  197 steps at `log₂ max|p_i| = 13`. Macro-firings must be genuine closed-form jumps (lattice rounding in
  `W_J`).
* **Without closed-form jumps on `Ã_2` subdiagrams**, reductions modulo four vectors took up to 952 steps;
  with them, at most 4 in 17,650 descents.
* **A non-generic starting point** (`f' = h`) can pass through an affine face and play thousands of firings
  at one parameter value.
* **"After the exit the play stays in the star of one proper face" (Lemma O)** is false (§4.1).
* **The pairwise `|pairing| ≤ 2` property** in one dyadic range holds only in Lorentzian signature.
* **The potential "total height"** gives only `2^X` (one firing can lower it by `min h`).

---

## 6. How UG is used (context; not part of the task)

The decision procedure works on an integer skew-symmetric `n × n` matrix `B` with entries at most `β`:
1. A proved polynomial-time step picks one linear order of the vertices (or proves the answer is NO).
2. An accelerated descent ACCEL-R moves a basis of real roots towards a simple system, using Euclidean
   divisions on pairs and, recursively, **reductions of one root `y` modulo a set `S` of `r < n` roots with
   pairwise nonpositive pairings**. A reduction is exactly the height-bounded numbers game of §1 on the
   Gram matrix of `S`, stopped at a T-position.
3. **Theorem (proved, and formalized in Lean):** if every reduction modulo `r` vectors uses at most `U_r(X)`
   steps, ACCEL-R reaches the simple system within `nX + (nX + 1)·Σ_{r<n} U_r(X)` macro-steps, where
   `X = log₂(H₀/h_min) = O(n⁴ log(n(1 + β)))`.
4. All numbers met have `O(n⁵ log(n(1 + β)))` bits; each macro-step costs polynomial time; the final
   certificate check is polynomial. Capping ACCEL-R at the bound of item 3 decides the question.

So UG with `U_r(X) = c(r)(X + 1)` gives running time `c(n)·poly(n, log β)`, and polynomial time when `c` is
polynomial. Ranks `n ≤ 4` need only `r ≤ 3` and are therefore polynomial, modulo the audit of the rank-3
proof. For `n ≥ 5` the Gram matrices met include Lorentzian ones with crossings outside `H^{r−1}` and ones
with two or more negative eigenvalues [data: in 86,609 top reductions at `n = 4..9`, `r = 4..8` with `≥ 2`
negative eigenvalues occurred 8190 times], so the open cases of §4 genuinely arise.

---

## 7. What to report

* The strategy, exactly, and why it is computable in polynomial time.
* An explicit `c(r)`, with a complete proof for every rank and signature, stating clearly which parts are
  complete and which rely on unproved claims, with exact statements of any cited theorems.
* If the argument is incomplete: exactly how far it gets, and which case (§4.1, §4.2, §4.3 or §4.4) blocks
  it.
