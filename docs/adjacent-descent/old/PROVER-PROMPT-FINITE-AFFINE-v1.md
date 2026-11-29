# Prover prompt: deciding mutation-acyclicity in finite and affine type without classifications

You are asked to design and prove a **polynomial-time** decision procedure for one branch of a
mutation-acyclicity algorithm, using a proof that **avoids the classification of mutation-finite quivers,
of Dynkin and affine diagrams, and any block-decomposition algorithm**. The goal is a proof that can be
formalized in the Lean proof assistant with modest effort. This prompt is self-contained.
* **[proved]** marks facts with complete proofs, which you may use. Check rather than trust them.
* "Polynomial" means polynomial in `n` and `log β`, where `β = max |b_ij|`.

## 1. Definitions

* A **quiver** is a skew-symmetric integer `n × n` matrix `B`. **Mutation** at `k`:
  `μ_k(B)_ij = −b_ij` if `k ∈ {i, j}`, and otherwise `b_ij + [b_ik]_+[b_kj]_+ − [−b_ik]_+[−b_kj]_+`.
  `B` is **mutation-acyclic** if some sequence of mutations (and a relabelling) makes it acyclic, i.e. makes
  `b_ij ≥ 0` for all `i < j` after relabelling.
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
2. **Certificates (Theorem A).** Data: an order `σ` with `U = U(B, σ)`; a unimodular integer matrix `G`
   with rows `γ_1, …, γ_n`; an order `π`; `m ∈ Z`; `g = ±1`; and `C = g(c_U^m)ᵀ G⁻¹`, whose row `k` holds the
   coordinates of `g·c_U^m e_k` in the basis `Γ`. Suppose:
   * (C1) `GUGᵀ`, reordered by `π`, is upper unitriangular with nonpositive off-diagonal entries; it is the
     companion of an acyclic quiver `Q_Γ`;
   * (C2) every row of `C` is nonzero and sign-coherent;
   * (C3) `StOk(U, ε)` holds for the row signs `ε`;
   * (C4) every row of `C` is a real root of `Q_Γ`. This is automatic when `Γ` was produced from `(±e_a)` by
     moves `γ_i ↦ ±s_{γ_j}(γ_i)`.

   Then `B` is mutation-equivalent to `Q_Γ`. All checks are exact integer arithmetic.
3. **A good order is computable.** There is a polynomial-time procedure that either proves `B` is not
   mutation-acyclic, or returns an order `λ₀`. If `B` is mutation-acyclic, mutation-equivalent to an
   acyclic `B⁰`, then for `U = U(B, λ₀)` there is a linear isometry `L : (Zⁿ, χ_U) → (Zⁿ, χ_{U₀})` with
   `L c_U L⁻¹ = Φ`, `L e_a ∈ Δ` for all `a`, and the reflections `s_{L e_a}` generating `W`. This is proved
   for wild `B⁰`; the proof (wiggle equivalence of orders with the same winding numbers, and rotations
   acting by reflections) does not use wildness, but please confirm.
4. **Tits cone and Dyer.** Let `φ` be a covector, nonzero on `Δ` ("generic"), with finite inversion set
   `Inv(φ) = {β ∈ Δ⁺ : φ(β) < 0}`. Then `P_φ = {β ∈ Δ : φ(β) > 0} = wΔ⁺` for some `w ∈ W`, its simple system
   `Π_φ = w{e_i}` consists of the indecomposable elements of `P_φ`, and `{β ∈ P_φ : φ(β) ≤ C}` is finite
   for every `C`. Moreover, a finite set `Γ ⊆ P_φ` with pairwise `⟨γ, γ'⟩ ≤ 0` whose reflections generate
   `W` equals `Π_φ`.
5. **The descent.** A *state* is a basis `(γ_1, …, γ_n)` of `Zⁿ` with `ψ(γ_i) > 0`. A *move* replaces
   `γ_i` by `±(γ_i − ⟨γ_i, γ_j⟩_U γ_j)`, signed to keep the height positive, provided the height strictly
   drops. Start from `(±e_a)`. If `ψ∘L⁻¹` is generic with finite inversion set (Fact 4), every descent
   terminates, and every terminal state has all pairings `≤ 0` ("obtuse") and satisfies `LΓ = Π_{ψ∘L⁻¹}`.
   The "never stuck at a non-obtuse state" part is proved for the functionals of the wild case; its proof
   uses the positive system `P_φ` and finiteness of inversion sets, but please check it in your setting.
6. **Wild type is handled.** If `B` is mutation-equivalent to a connected wild acyclic quiver (one whose
   form `⟨ , ⟩_{U₀}` is indefinite), the existing algorithm decides it in polynomial time. In that case the
   characteristic polynomial of `c_U` has a simple real root `ρ > 1`. If instead `B` is mutation-equivalent to
   an acyclic quiver whose form is positive semidefinite, then `c_U` has all eigenvalues on the unit circle,
   and `A = U + Uᵀ` is positive semidefinite (it is congruent to `A₀` via `L`).
7. **A classification-free root count.** If `A` is positive definite, the set
   `S = {v ∈ Zⁿ : ⟨v, v⟩ = 2}` has at most `2·C(n+3, 3)` elements. Proof: for `v, w ∈ S` with `w ≠ ±v`,
   `⟨v ∓ w, v ∓ w⟩ = 4 ∓ 2⟨v, w⟩ > 0` gives `⟨v, w⟩ ∈ {−1, 0, 1}`. Keep one vector from each pair `±v`; the
   cubics `F_v(x) = ⟨v,x⟩(⟨v,x⟩ − 1)(⟨v,x⟩ + 1)` satisfy `F_v(w) = 6δ_vw` on the kept vectors, so they are
   linearly independent in the space of polynomials of degree `≤ 3`.
8. **Accelerated descent.** There is a variant of the descent (ACCEL-R) with Euclidean-division macro-moves
   on pairs with `⟨x, y⟩ = 2`, and closed-form plays on affine subdiagrams. When `ψ∘L⁻¹` is generic with
   finite inversion set it reaches `Π` within `poly(n)·(X + 1)²` macro-steps, where
   `X = log₂(max initial height / min height of Π)`.

## 3. The task

Give an algorithm and a complete proof for the following. Input: a connected quiver `B` with `n ≥ 3` such
that the characteristic polynomial of `c_U`, `U = U(B, λ₀)`, has all its roots on the unit circle (the
"cyclotomic branch"). Decide, in polynomial time, whether `B` is mutation-acyclic.
* **YES answers must come with a certificate in the sense of Fact 2.** Alternatively, give an explicit
  mutation sequence to an acyclic quiver, of polynomial length.
* **NO answers must be proved correct.** This means a completeness proof: every mutation-acyclic `B` in this
  branch gets a YES.
* **No classifications.** Do not use the classification of mutation-finite quivers, the lists of Dynkin or
  affine diagrams, or block decompositions. Linear algebra, Perron–Frobenius, Facts 1–8 and standard
  Coxeter-group facts with classification-free proofs are fine.

## 4. A suggested route (you may use it or not)

* If `A = U + Uᵀ` is not positive semidefinite, answer NO (Fact 6). Otherwise either `A` is positive definite
  (finite type) or `A` is singular, with a radical spanned by a primitive integer vector `δ_U`.
* **Positive definite.** Every generic `ψ` has finite inversion set, since `Δ` is finite. Choose a rational
  generic `ψ` (for example `ψ = (1, N, N², …)` with `N` exceeding twice every coordinate of every norm-2
  vector, which Fact 7 and positive definiteness bound) and run the descent. Its length is at most
  `n·|Δ⁺|`, polynomial by Fact 7.
* **Singular.** For an affine Weyl group, `Inv(φ)` is finite iff `φ(δ) > 0`, where `δ = L δ_U` up to sign
  is the positive null root. So try `ψ` with `ψ(δ_U) > 0` and with `ψ(δ_U) < 0`, using ACCEL-R (Fact 8) to
  keep the length polynomial. You will need a polynomial-bit lower bound on the simple heights.
* **The certificate is the main open point.** In the wild case its existence comes from Perron asymptotics
  of `c^m e_k` along the dominant eigenvector, which gives sign patterns `±sgn λ₊` satisfying StOk. In
  finite type `c_U` has finite order. In affine type `c_U` is unipotent-like, and `c^m e_k` grows linearly
  along `δ`, with sign governed by the defect `χ(δ, ·)`.
* So: is there always an `m` (and `g`) for which (C2)–(C3) hold at the order `λ₀`? If not, can another
  computable order, or a different certificate (for example an explicit mutation sequence read off from the
  descent), be used?

## 5. What to report

* The algorithm, exactly, with its running time.
* A complete proof of soundness and completeness, stating clearly which parts are complete and which rely
  on unproved claims, with exact statements of any cited theorems.
* If the general case is out of reach, say exactly what you proved and which step blocks the rest.
