# Prover prompt: how many bits do the heights need?

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[proved]** marks a statement whose proof is complete (machine-checked in Lean); use it freely.
* **[data]** marks exact computations (evidence only, not usable in a proof).

## 0. The task

**Prove Theorem P (§3), or give an explicit counterexample with exact verification.**

**Only a complete answer is wanted.**
* A proof must cover every n and every input satisfying the hypotheses.
* A counterexample must give U, the frame data and the precision, and verify exactly that no admissible
  integer row of that precision satisfies Hypothesis (H) at any of the trial points.
* **Not wanted:** special cases (fixed n, trees, small entries), numerical evidence, reformulations, or descriptions
  of where an argument stops. If an approach leaves a case open, keep working on that case, then write up the
  complete argument.

## 1. Setting

* **Companion.** U is an n×n upper unitriangular integer matrix, β = max|U_ij|, and
  f(t) = det(U + tUᵀ), a monic palindromic integer polynomial of degree n. c_U = −U⁻¹Uᵀ, the Coxeter
  matrix; its characteristic polynomial is f.
* **Frames.** E is the Euler matrix of a connected acyclic quiver (upper unitriangular, entries ≤ 0 above the
  diagonal, its quiver connected), G_E = E + Eᵀ indefinite. A *frame* of U is a pair (E, L), L ∈ GL_n(ℤ), with
  LᵀEL = U and a sign condition on the columns of L (details irrelevant here; the frame exists in the cases we
  care about). Then f = det(E + tEᵀ) too.
* **Perron data [proved].** The largest real root ρ of f is simple and > 1. E + ρEᵀ has a right nullvector η and a
  left nullvector ξᵀ with all entries > 0. The rows a = ηᵀE and b = ξᵀE satisfy aΦ = ρa and bΦ = ρ⁻¹b, where
  Φ = c_E. For u > 0 the *height functional* is h_u = a + u·b (a row), and a *wall* is a value u at which h_u
  vanishes on some real root. The walls are exactly the numbers ρ^{2k−2}θ_i (k ∈ ℤ, 1 ≤ i ≤ n), with
  θ_i = η_i/ξ_i (suitably normalized). Between two consecutive walls there is a simple basis (the columns of
  some L′⁻¹, L′ a frame matrix reached by sink/source reflections) on which h_u is strictly positive.
* **Computable rows [proved].** Let K(U) = −Uᵀ adj(U + ρUᵀ)U. Its first column, read as a row and suitably
  scaled, gives rows x and y in ℚ(ρ)ⁿ with x − t·y = κ·(h_{tq} transported to U-coordinates) for constants
  κ ≠ 0, q > 0. In the variable t, the interval (1, ρ²) contains at most n walls.
* **Hypothesis (H).** An integer row w satisfies (H) for U if U has a frame (E, L) and w = ψL or w = −ψL for a
  real row ψ with all entries > 0 (ψ = h_u for some non-wall u, or any positive row).

## 2. What the paper currently does (the step to improve)

* Constants: D = n!(β+2)ⁿ + 1, 𝓗 = (nD)^{2n²}, 𝓜 = 𝓗^{4n+4}.
* Trial points: ρ̂ ≤ ρ with ρ − ρ̂ ≤ 𝓗^{−n}/(2D), δ̂ = (ρ̂² − 1)/(2n+2), t_j = 1 + (2j−1)δ̂ for j = 1, …, n+1.
  The intervals (t_j − δ̂, t_j + δ̂) are disjoint and lie in (1, ρ²), so one of them contains no wall.
* Trial rows: any integer w_j with |w_j − 𝓜(x − t_j y)| ≤ 1 entrywise.
* **Theorem (heights) [proved].** Some w_j satisfies (H), and every entry of every w_j has O(n⁴ log(n β)) bits.
* The proof: on the wall-free interval, h_{t_j q} is positive on a simple basis with margin ≥ 𝓗^{−2n} relative to
  its size (Liouville bound: a nonzero element P(ρ) ∈ ℤ[ρ] with |P(ρ′)| ≤ 𝓗 at all conjugates has
  |P(ρ)| ≥ 𝓗^{1−n}); entries of L′⁻¹ are at most 𝓗^{2n+3}; so the rounding error 1 is absorbed once
  𝓜 ≥ 𝓗^{2n+4}·2n·(…).

The O(n⁴ log(nβ)) bit size of the heights is the dominant factor in the running time (it enters the descent as
Z = bit length of the heights, and the descent costs O(n⁵Z³) per crossing in the paper's accounting).

## 3. Theorem P (to prove)

> There are an absolute constant C and a choice of n+1 (or poly(n)) trial points t_j ∈ (1, ρ²), computable in
> polynomial time, such that for every U as in §1 that has a frame, some integer row w_j with
> |w_j − M(x − t_j y)| ≤ 1 entrywise satisfies (H), where M = 2^{C·n·log₂(n(β+2))}, i.e. the heights have
> O(n log(nβ)) bits.

Equivalently: one may take 𝓜 with log 𝓜 = O(n log(nβ)) instead of O(n⁴ log(nβ)).

A weaker statement is also wanted if Theorem P fails: the best exponent e with log 𝓜 = O(nᵉ log(nβ)), with a
proof, and an explicit family showing that e cannot be lowered further.

## 4. Data [exact computations]

* 17,602 random mutation-acyclic wild inputs, n = 3..6, with mutated entries up to about 2¹³⁰. With the
  algorithm's own trial rows rounded to b bits (b = 4, 8, 12, …), the smallest b at which the exact descent
  succeeded had median 12 (n=3), 16 (n=4), 20 (n=5), 20 (n=6). The maximum hit the search cap 196 on inputs with
  the largest entries (log₂β ≈ 130); how b grows with log β was not recorded.

## 5. Barriers and hints

* The margin argument loses in three places: (i) the Liouville bound for the distance from h_{tq} to zero on
  simple roots, (ii) the size of the simple basis L′⁻¹ (entries ≤ 𝓗^{2n+3}), (iii) the rounding to an integer row.
  A proof of Theorem P must improve (i) and (ii) simultaneously; (iii) is harmless.
* Possible routes: bound the entries of the frame L directly by heights (the descent's heights never increase, so
  the simple basis has entries bounded by the input heights); use that h is positive on all positive real roots,
  not just on one basis, and quantify via the arrow inequality θ_i < θ_j < ρ²θ_i along arrows i → j
  [proved]; separation of the at most n walls in (1, ρ²) by root-separation bounds for the polynomial whose
  roots are ρ^{2k}θ_i/θ_j.
* Root separation for integer polynomials of degree d and height H is at least about H^{−d} [cited: Mahler];
  any proof producing heights of O(n log(nβ)) bits must avoid using it for polynomials of degree ≫ n.

## 6. What to report

* **If true:** a complete proof, with exact statements of every cited result.
* **If false:** an explicit family with exact verification, and the best provable exponent.
