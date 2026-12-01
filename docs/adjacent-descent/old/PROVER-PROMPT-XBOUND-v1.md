# Prover prompt: the height range of the beacon's simple system is O(n·s)

This prompt is self-contained.
* **[cited]** marks a published theorem you may use without proof.
* **[proved]** marks a statement whose proof is complete (machine-checked); you may use it.
* **[data]** marks computations.

## 0. The task

**Prove Theorem X (§2).**

**Only a complete proof is wanted.** It must cover every rank n and every connected mutation-acyclic quiver of wild
type, with an explicit absolute constant C.

**Not wanted:**
* bounds for special families (fixed rank, small entries, trees, paths);
* bounds that are not linear in s for fixed n, or worse than n·s;
* numerical evidence;
* reformulations;
* descriptions of where an argument stops.

If an approach leaves a case open, keep working on that case, then write up the complete argument.

**Why it matters.** A polynomial-time decision procedure for mutation-acyclicity runs a descent whose number of steps
is at most 3·10⁷·n⁵·(X+1), where X is the height range below. Its correctness and that step bound are proved.
* The current proved bound is X ≤ 103·(n+1)⁵·(s+1). It is built from worst-case algebraic (Liouville-type) estimates,
  and it makes the total O(n¹⁰·s).
* Theorem X would make the total O(n⁶·s).
* The data (§4) suggest X is much smaller still.

## 1. Definitions

**Quivers.** A quiver on n vertices is a skew-symmetric B ∈ ℤ^{n×n}. Put β = max|b_ij| and s = ⌈log₂(1+β)⌉.
* Mutation μ_k: b′_ij = −b_ij if k ∈ {i,j}, and otherwise b′_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊.
* B is *mutation-acyclic* if some mutation sequence makes it acyclic (upper triangular nonnegative after relabelling).
* A connected mutation-acyclic B is *of wild type* if the Coxeter matrix of an acyclic quiver in its class has an
  eigenvalue of modulus > 1.

**Companion, form, roots.** For a linear order σ of the vertices, U = U(B,σ) is upper unitriangular with
U_ab = −b_{σ(a)σ(b)} for a < b.
* ⟨x,y⟩_U = xᵀ(U+Uᵀ)y, and s_v(x) = x − ⟨x,v⟩_U·v for ⟨v,v⟩_U = 2.
* W_U = ⟨s_{e_1}, …, s_{e_n}⟩, and the *roots* of U are Δ_U = W_U·{e_1, …, e_n}.
* c = −U⁻¹Uᵀ = s_{e_1}⋯s_{e_n}. In the wild case below it has a simple real eigenvalue ρ > 1 of maximal modulus, and
  ρ⁻¹ is also simple.

**The Perron order class O⁺.**
* Λ(B) is the set of orders in which every chordless cycle has winding number 1 if it is oriented and 0 otherwise.
  The winding number of a cycle w_0 − ⋯ − w_k = w_0 under < is
  #{i : w_i → w_{i+1}, w_i > w_{i+1}} − #{i : w_i ← w_{i+1}, w_i < w_{i+1}}.
* O⁺ is the set of σ ∈ Λ(B) such that some left ρ-eigenvector λ of c has no zero entry and StOk(U, ±sgn λ) holds.
  Here StOk(U,ε) means: for a < b, U_ab ≤ 0 if ε_a = ε_b, and U_ab = 0 if ε_a = −1, ε_b = +1.

**The beacon grid.**
* For r ∈ {1, …, n}, let λ₊^{(r)} be row r of adj(ρI − c) and λ₋^{(r)} row r of adj(ρ⁻¹I − c). Nonzero rows are left
  eigenvectors for ρ^{±1}.
* For rows r₊, r₋, signs g, ε ∈ {±1}, and j ∈ {0, …, 2n}, put s_j = ρ^{j/(2n+1)} and
  ψ = g·(s_j·λ₊^{(r₊)} + ε·s_j⁻¹·λ₋^{(r₋)}).
* These 4n²(2n+1) functionals form the *grid*.

**The ψ-simple system and the height range.** Call ψ *admissible* if ψ(x) ≠ 0 for every x ∈ Δ_U and the ψ-positive
roots Δ_U^ψ = {x ∈ Δ_U : ψ(x) > 0} have a *simple system*: a basis Π_ψ = (γ_1, …, γ_n) of ℤⁿ inside Δ_U^ψ such that
every element of Δ_U^ψ is a nonnegative integer combination of Π_ψ. For admissible ψ, define
X(U,ψ) = log₂( max_a |ψ(e_a)| / min_k ψ(γ_k) ).
This quantity is invariant under ψ ↦ tψ for t > 0.

## 2. Theorem X (the goal)

> There is an absolute constant C such that, for every connected mutation-acyclic quiver B of wild type and every
> σ ∈ O⁺, some grid functional ψ for U = U(B,σ) is admissible and satisfies X(U,ψ) ≤ C·n·(s+1).

## 3. Known results

**[cited]**
* **Speyer–Thomas.** For an acyclic upper-labelled B⁰, with U₀ = U(B⁰, id) and real roots Δ₀ = W₀·{e_i}: vectors
  v_1, …, v_n are the c-vectors of a seed iff:
  1. each v_i is a real root;
  2. same-sign pairs have ⟨v_i,v_j⟩₀ ≤ 0;
  3. ordered with the positive ones first, their reflections multiply to s_1⋯s_n.

  At the seed's noncrossing order, the c-vector matrix L satisfies LᵀU₀L = U(B^t, σ_t).
* **Kac:** real roots are positive or negative.
* **Ringel:** for a connected wild acyclic quiver, the Coxeter matrix Φ has a simple real eigenvalue ρ > 1 of maximal
  modulus, with entrywise positive right eigenvectors y^± for ρ^{±1}.

**[proved]**
* **(P1) Frames and transport.** For B mutation-acyclic of wild type and σ ∈ O⁺, there are an acyclic connected wild
  upper-labelled B⁰ and L ∈ GL_n(ℤ) such that:
  * LᵀU₀L = U, with columns of L that are real roots of B⁰ (the c-vectors of a seed);
  * L c L⁻¹ = Φ, and L maps Δ_U onto Δ₀;
  * every nonzero left ρ^{±1}-eigenvector λ± of c satisfies λ±∘L⁻¹ = κ±·ℓ^±, where ℓ⁺ = χ₀(y⁻, ·),
    ℓ⁻ = χ₀(y⁺, ·), χ₀(x,y) = xᵀU₀y, and κ± ≠ 0.
* **(P2) Slice chambers.** Put p = −ℓ⁺, q = −ℓ⁻, φ_u = u·q − p, θ_i = y⁻_i/y⁺_i, and t_{j,i} = ρ^{2j−2}θ_i. For every
  u > 0 with u ∉ {t_{j,i}}:
  * the φ_u-positive real roots of B⁰ are exactly the nonnegative combinations of a basis Γ (exceptional, of the type
    of an acyclic quiver Q_κ obtained from B⁰ by sink/source mutations), with φ_u(γ) > 0 on Γ;
  * κ_i = min{j : t_{j,i} > u}, and the projective classes of Γ are Φ^{κ_i−1}P_i, where P_i = U₀^{−T}e_i.
  * Hence, if ψ∘L⁻¹ = κ·φ_u with κ > 0, then ψ is admissible and Π_ψ = L⁻¹Γ.
* **(P3) Arrow inequality.** For every arrow k → l of B⁰: θ_k < θ_l < ρ²θ_k.
* **(P4) Perron identities.**
  * p(Φx) = ρ·p(x) and q(Φx) = ρ⁻¹·q(x).
  * p(Φ^jP_i) = ρ^{j−1}y⁻_i and q(Φ^jP_i) = ρ^{1−j}y⁺_i.
  * ℓ⁺(y⁺) > 0, and χ₀(y⁺,y⁻) = −ρ·ℓ⁺(y⁺).
  * ℓ^± ≠ 0 on real roots.
* **(P5) A good grid point exists.** For σ ∈ O⁺, some grid functional ψ satisfies ψ∘L⁻¹ = κ·φ_u with κ > 0 and u
  *δ-good*: |log u − log t_{j,i}| ≥ δ := log ρ/(2(2n+1)) for all j, i.
  * Reason: the grid values u_j = A/s_j² step through one wall period ρ² in 2n+1 equal logarithmic steps, and there
    are only n walls per period.
* **(P6) The current bound.** At such a grid point, X(U,ψ) ≤ log₂(n·BnC) ≤ 103·(n+1)⁵·(s+1). Its ingredients:
  * Liouville-type lower bounds for nonzero entries of the adjugate rows: with X₁ = n(1+β)ⁿ, upper bounds
    |λ±^{(r)}(e_a)| ≤ X₁ and lower bounds ≥ X₁^{1−n};
  * the invariant K(x) = |ℓ⁺(x)ℓ⁻(x)|/ℓ⁺(y⁺), which satisfies K(Le_a) = K_U(e_a) and is bounded polynomially in the
    entries of U;
  * the δ-goodness margin of u;
  * a height bound |φ_u(x)| ≤ √u·√(ℓ⁺(y⁺))·√K·(r^{−1/2} + r^{1/2}), with r = u·|ℓ⁻(x)|/|ℓ⁺(x)|.
* **(P7) Coordinates.** Every e_a is ± a nonnegative integer combination of Π_ψ. So max_a|ψ(e_a)| ≤ N·max_k ψ(γ_k),
  where N is the largest coordinate sum. Hence X ≤ log₂ N + log₂(max_k ψ(γ_k)/min_k ψ(γ_k)).

## 4. Data [data]

The data use exact or adaptive-precision arithmetic, at the order O⁺, with the grid point j such that s_j² is closest
to 2^{1/(n+1)} and the adjugate normalization with J = ψU⁻¹ψᵀ > 0. X was measured at the end of a descent that reaches
Π_ψ.

| family | runs | n | s range | max X/s | mean X/s |
|---|---|---|---|---|---|
| deep random mutations of random connected wild acyclic quivers (multiplicities 1–3) | 6,832 | 3–8 | 2–275 | 1.69 | 0.70 |
| deep mutations of paths (multiplicities 1–3) | 390 | 6, 8, 10, 12 | 16–257 | 1.17, 1.54, 1.89, 2.23 | 0.75–0.92 |
| U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]], k = 2^j | 6 | 3 | 5–101 | 1.42 | X ≈ s + 2 |

* Random families show no growth in n.
* On paths the maximum ratio grows mildly with n. This is consistent with an additive term of order n, or with an n·s
  term from long paths with large multiplicities.

## 5. Barriers and dead ends

* **Liouville is too weak.** Algebraic separation bounds for the adjugate entries are the source of the n⁵ in (P6).
  Theorem X needs an argument that controls the heights of Π_ψ relative to the start vectors directly, not through
  lower bounds on individual eigenvector entries.
* **Normalization matters.** Rescaling λ₋ relative to λ₊ by a factor 2^{−h} moves u, and hence the target slice, about
  h/(2·log₂ρ) Coxeter periods along the axis, which changes X by up to a multiple of h. The grid, with s_j ∈ [1, ρ]
  and adjugate rows, is part of the statement, and the proof must use it.
* **u near a wall.** As u → t_{j,i}, some simple root of the slice has φ_u-height → 0, so X → ∞. The proof must use
  that some grid point keeps u away from the walls (P5).
* **Long paths.** Perron vectors of a path-like B⁰ with large multiplicities can have entry ratios exponential in n,
  so an n·s term may be genuine.
* **Frames do not enter X.** X(U,ψ) is intrinsic to (U,ψ): Coxeter shifts of the frame are absorbed into κ and u.
  Bounds that track the sizes of c-vectors (exponential in the shift) are the wrong route.

## 6. What to report

A complete proof of Theorem X, with the constant C explicit. Say which results of §3 you use, and where.
