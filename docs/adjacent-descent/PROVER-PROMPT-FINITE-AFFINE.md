# Prover prompt: certificates for mutation-acyclicity in finite and affine type, without classifications

> **Status (2026-11-28): solved** by round 12 (`PROVER-INSIGHTS.md`), via the one-vertex extension algorithm.

You are asked to complete a **polynomial-time** decision procedure for one branch of a mutation-acyclicity
algorithm, with a proof that **avoids the classification of mutation-finite quivers, of Dynkin and affine
diagrams, and any block-decomposition algorithm**. The goal is a proof that can be formalized in the Lean proof
assistant with modest effort. This prompt is self-contained.
* **[proved]** marks facts with complete proofs, which you may use. Check rather than trust them.
* "Polynomial" means polynomial in `n` and `log β`, where `β = max |b_ij|`.

**Status.** The descent part is solved (§3). What remains is choosing the **order** and the **chamber** so that
the certificate check of Fact 2 passes. §4 gives two counterexamples showing that naive choices fail; please
do not spend effort on approaches they rule out.

## 1. Definitions

* A **quiver** is a skew-symmetric integer `n × n` matrix `B`. **Mutation** at `k`:
  `μ_k(B)_ij = −b_ij` if `k ∈ {i, j}`, and otherwise `b_ij + [b_ik]_+[b_kj]_+ − [−b_ik]_+[−b_kj]_+`.
  `B` is **mutation-acyclic** if some sequence of mutations and a relabelling makes `b_ij ≥ 0` for all `i < j`.
* For a linear order `σ` of the vertices, the **companion** `U = U(B, σ)` is upper unitriangular with
  `U_ab = −b_{σ_a σ_b}` for `a < b`. Put `χ_U(x, y) = xᵀUy`, `⟨x, y⟩_U = χ_U(x, y) + χ_U(y, x)` (Gram matrix
  `A = U + Uᵀ`), `c_U = −U⁻¹Uᵀ` (the Coxeter matrix), and `s_v(x) = x − ⟨v, x⟩_U v` for `χ_U(v, v) = 1`.
* For an acyclic `B⁰` (labelled with `b⁰_ij ≥ 0` for `i < j`), `U₀ = U(B⁰, id)`, `W = ⟨s_{e_1}, …, s_{e_n}⟩`,
  real roots `Δ = W·{e_i}`, positive roots `Δ⁺ = Δ ∩ Nⁿ`. Every real root is positive or negative.
  `Φ = s_{e_1} ⋯ s_{e_n} = c_{U₀}`.
* **StOk(U, ε)** for signs `ε ∈ {±1}ⁿ`: for all `a < b`, if `ε_a = ε_b` then `U_ab ≤ 0`, and if `ε_a = −1`,
  `ε_b = +1` then `U_ab = 0`.

## 2. Facts you may use [proved]

1. **Speyer–Thomas.** Vectors `v_1, …, v_n ∈ Zⁿ` are the `c`-vectors of some seed of the cluster pattern of
   `B⁰` iff:
   * each `v_i ∈ Δ`;
   * same-sign pairs have `⟨v_i, v_j⟩_{U₀} ≤ 0`;
   * ordered with positives first, the product of the reflections equals `s_{e_1} ⋯ s_{e_n}`.
2. **Certificates.** Data: an order `σ` with `U = U(B, σ)`; a unimodular integer matrix `G` with rows
   `γ_1, …, γ_n`; an order `π`; `m ∈ Z`; `g = ±1`; and `C = g(c_U^m)ᵀ G⁻¹`, whose row `k` holds the coordinates
   of `g·c_U^m e_k` in the basis `Γ`. Suppose:
   * (C1) `GUGᵀ`, reordered by `π`, is upper unitriangular with nonpositive off-diagonal entries; it is the
     companion of an acyclic quiver `Q_Γ`;
   * (C2) every row of `C` is nonzero and sign-coherent;
   * (C3) `StOk(U, ε)` holds for the row signs `ε`;
   * (C4) every row of `C` is a real root of `Q_Γ`. This is automatic when `Γ` was produced from `(±e_a)` by
     moves `γ_i ↦ ±s_{γ_j}(γ_i)`.

   Then `B` is mutation-equivalent to `Q_Γ`.
3. **Good orders, in every type.** A polynomial-time procedure either proves `B` is not mutation-acyclic or
   returns an order `λ₀`. If `B` is mutation-acyclic (with acyclic representative `B⁰`), then for
   `U = U(B, λ₀)` there is an integer isometry `L : (Zⁿ, χ_U) → (Zⁿ, χ_{U₀})` with `L c_U L⁻¹ = Φ`, `L e_a ∈ Δ`
   for all `a`, and the reflections `s_{L e_a}` generating `W`.
   * The proof transfers these properties from a seed order by wiggles (swapping adjacent non-neighbours) and
     rotations. A rotation uses the new basis `s_{v_1}v_2, …, s_{v_1}v_n, v_1`, where
     `s_{v_1}v_i = v_i − U_{1i}v_1`. No hypothesis on the type is needed.
   * **At a seed order itself** (the order of the noncrossing exceptional sequence of a seed whose exchange
     matrix is `B`), the vectors `L e_a` are the `c`-vectors of that seed, and `StOk(U, sgn(L e_a))` holds. So
     there a certificate exists with `Γ = L⁻¹(e_1, …, e_n)` (the standard chamber of `B⁰`) and `m = 0`. The
     algorithm cannot compute `B⁰`, `L` or a seed order directly.
4. **Tits cone and Dyer.** Let `φ` be a covector, nonzero on `Δ`, with finite inversion set
   `Inv(φ) = {β ∈ Δ⁺ : φ(β) < 0}`. Then `P_φ = {β ∈ Δ : φ(β) > 0} = wΔ⁺` for some `w ∈ W`, and its simple system
   is `Π_φ = w{e_i}`. A finite set `Γ ⊆ P_φ` with pairwise `⟨γ, γ'⟩ ≤ 0` whose reflections generate `W`
   equals `Π_φ`.
5. **Root count.** If `A` is positive definite, `{v ∈ Zⁿ : ⟨v, v⟩ = 2}` has at most `2·C(n+3, 3)` elements.
   Proof: distinct non-opposite such vectors pair in `{−1, 0, 1}`, so the cubics
   `⟨v,x⟩(⟨v,x⟩ − 1)(⟨v,x⟩ + 1)` are linearly independent.
6. **Type and rank.** On a mutation-acyclic input whose characteristic polynomial of `c_U` has all roots on
   the unit circle, the acyclic representative is connected and its form `A₀` is positive semidefinite of
   corank `0` (finite type) or `1` (affine type). In corank 1 the radical of `A₀` is spanned by a vector
   `δ₀ > 0` (Perron–Frobenius). So if `A` is not PSD, or has corank `> 1`, the answer is NO.

## 3. What is already solved: a polynomial descent to a simple system [proved]

In both cases below, integer functionals are used, the descent is the ordinary one (a move replaces `γ_i` by
`±(γ_i − ⟨γ_i, γ_j⟩γ_j)` when the height strictly drops), it is never stuck at a non-obtuse basis, and on a YES
input (with the right sign of `ψ`) the terminal basis is `L⁻¹Π_φ` for `φ = ψ∘L⁻¹`, a simple system.
* **Positive definite.** `ψ(x) = Σ_i N^{i−1} x_i`, with `N` above twice a polynomial-bit coordinate bound for
  norm-2 vectors. Every generic functional has finite inversion set. At most `2n·C(n+3, 3)` moves.
* **Corank 1.** Let `d` be a primitive radical vector and `j` a coordinate with `d_j ≠ 0`. Use
  `ψ(x) = M x_j + F(d_j x − x_j d)`, where `F` is a lexicographic encoding as above and `M` is large, and try
  both signs. With the sign making `φ(δ₀) > 0` the inversion set is finite. Every visited vector has
  `|x_j| ≤ 1`, which gives at most `O(n⁴)` moves. All numbers have polynomially many bits.

## 4. The two barriers (counterexamples) [checked]

Both occur already for the path quiver `1 → 2 → 3` (`b_12 = b_23 = 1`).
1. **An arbitrary chamber can violate (C1), and no `m` or `g` helps.** In the topological order
   (`U_12 = U_23 = −1`, `U_13 = 0`), the simple system `s_{e_2}(e_1, e_2, e_3) = (e_1 + e_2, −e_2, e_2 + e_3)`
   is reached by the descent toward any `ψ` positive on it, such as `ψ = (2, −1, 2)`. But
   `χ_U(e_1+e_2, e_2+e_3) = −1` and `χ_U(e_2+e_3, e_1+e_2) = 1`, so no order makes its Euler Gram triangular.
   For this basis no `m, g` satisfy (C3) either.
   * Lesson: **the symmetric form does not see the Euler form.** A simple system for `⟨ , ⟩` need not be
     adapted to `χ`. "Descend toward a generic functional, then try Coxeter powers" fails.
2. **An order with all the guarantees of Fact 3 can make (C3) unsatisfiable for every sign pattern.** The
   reverse order `(3, 2, 1)` has `U_12 = U_23 = +1`. StOk then forces `(ε_1, ε_2) = (+, −)` and
   `(ε_2, ε_3) = (+, −)`, a contradiction. Yet this order is reached from the topological order by rotations
   and a wiggle, so it satisfies Fact 3.
   * Lesson: **the order matters beyond its wiggle and rotation class.** Fact 3 alone does not give a
     sign-compatible order.

**How the wild branch avoids both** (for orientation). There `c_U` has a simple real root `ρ > 1` with
eigencovectors `λ₊, λ₋`.
* *Order:* a sign test on `X⁻ᵀλ₊` (for the frame matrix `X` of the order class) reverses the arrows between
  vertices of opposite sign, giving a class where StOk is satisfiable for the sign pattern `± sgn λ₊`.
* *Chamber:* the functionals `sλ₊ + s⁻¹λ₋` have chambers that are *slice chambers*: their simple systems are
  the simple objects of hearts `mod kQ_Σ` of axis slices. These are Euler-adapted, so (C1) holds, and the
  Perron asymptotics of `c^m e_k` give (C2)–(C3) for large `m`.

Both rely on `ρ > 1`. Analogues are needed when `c_U` has all eigenvalues on the unit circle.

## 5. The task

Give a **polynomial-time, classification-free** procedure that decides mutation-acyclicity for every connected
quiver `B` with `n ≥ 3` in this branch (`A` positive semidefinite of corank `≤ 1`, and the characteristic
polynomial of `c_U` cyclotomic), **in both finite and affine type**, together with a complete proof.
* **YES answers carry a certificate checkable in polynomial time:** either data passing Fact 2, or an explicit
  mutation sequence of polynomial length from `B` to an acyclic quiver.
* **Completeness:** prove that on every mutation-acyclic input the procedure finds such a certificate. NO answers
  are then correct.
* **Concretely,** this means computing an order `σ` and a chamber (a terminal basis `Γ`) together, so that
  (C1)–(C4) hold for some `m, g`, and proving that this works on every YES input. The barriers of §4 show that
  neither the order nor the chamber can be chosen independently of the other.
* **No classifications:** do not use the classification of mutation-finite quivers, the lists of Dynkin or
  affine diagrams, or block decompositions. Linear algebra, Perron–Frobenius, Facts 1–6, §3, and standard
  Coxeter-group facts with classification-free proofs are fine.

Possible directions (orientation only):
* **Affine type.** Replace the Perron data by the null root and the defect. The radical `d` is `c_U`-invariant
  and `∂(x) = χ_U(d, x)` is a `c_U`-invariant covector. `c_U^m x` grows linearly along `d` with slope governed
  by `∂(x)`, which separates "preprojective" (`∂ < 0`), "regular" (`∂ = 0`) and "preinjective" (`∂ > 0`) roots.
  Is there a sign test on `∂` (or on a generalized eigenvector of `c_U` at eigenvalue 1) that selects a
  StOk-compatible order, and a functional built from `d` and `∂` whose chamber is Euler-adapted?
* **Finite type.** `c_U` has finite order. Is there a canonical chamber attached to `c_U`, for example one
  whose simple system is ordered by a Coxeter-element orbit structure, that is Euler-adapted and sign-compatible?
* **Euler-adapted chambers in general.** Characterize, checkably, when an obtuse simple system `Γ` satisfies
  (C1): when the antisymmetric form `χ_U(x, y) − χ_U(y, x)` restricted to `Γ` is "acyclic". Then steer the
  descent so that its terminal basis has this property.

## 6. What to report

* The procedure, exactly, with its running time.
* A complete proof of soundness and completeness for both finite and affine type, with exact statements of any
  cited theorems. State clearly which parts are complete and which rely on unproved claims.
