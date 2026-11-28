# Why the descent is correct: an elementary account

This note explains why the user's program `is_mutation_acyclic` (adjacent descent with the beacon,
`user-impl/is_mutation_acyclic_adj.sage`) gives correct answers. Everything is proved with linear
algebra and the combinatorics of roots and reflections. The heavy theorems of the writeup
(`writeup/acyclicity.tex`) are each mapped to the elementary replacement used in the Lean development,
which has no axioms beyond Lean's standard ones.

**What is claimed.**
1. **YES answers are correct** (Theorem A). If the program says YES, the quiver is mutation-acyclic.
2. **Mutation-acyclic inputs get YES** (Theorem B), at the orders the program uses.
3. **NO inputs never get YES** (by 1). Usually the descent gets stuck within a few moves and answers NO.
   Rarely it would run forever; the stopping rules added on 2026-11-28 (PATCH-PROPOSAL.md) stop such
   runs and answer NO, and they never change a YES.

## 1. Setting

* `B` is a skew-symmetric integer matrix (the quiver), with its vertices in some linear order. Its
  **unipotent companion** is the upper unitriangular `U` with `U_ab = −b_ab` for `a < b`, so that
  `B = Uᵀ − U`.
* `χ(x,y) = xᵀUy` is the Euler form, and `A = U + Uᵀ` is its symmetrization. The diagonal of `A` is
  2.
* For `v` with `A(v,v) = 2`, the **reflection** is `s_v(x) = x − A(x,v)v`. It preserves `A`, and
  `s_v = s_{−v}`.
* `W = ⟨s_{e₁}, …, s_{eₙ}⟩`, and the **real roots** are `Δ = W·{e₁, …, eₙ}`.
* `c = −U⁻¹Uᵀ` is the **Coxeter transformation**.
* A **state** is an ordered basis `Γ = (γ₁, …, γₙ)` whose `χ`-Gram matrix `G_ab = χ(γ_a, γ_b)` is upper
  unitriangular. The start is `±e_i`.
* A **move** replaces one vector of a wiggle-adjacent pair `a < b` with `G_ab > 0` by
  `±(γ − G_ab γ')` and reorders the pair. The reordering only passes vectors over vectors they are
  `χ`-orthogonal to. See PROVER-PROMPT-LOOPING.md §1 for the exact rule.

## 2. Three elementary lemmas

**Lemma 1 (Coxeter product).** For any upper unitriangular `U` with `A = U + Uᵀ`,

`s_{e₁} s_{e₂} ⋯ s_{eₙ} = −U⁻¹Uᵀ = c`.

More generally, for any state `Γ`, `s_{γ₁} ⋯ s_{γₙ} = c`.

*Proof.*
1. **Matrix form.** On column vectors `s_{e_i} = I − E_iA`, where `E_i = e_ie_iᵀ`. Put
   `P_k = (I − E₁A) ⋯ (I − E_kA)`.
2. **Induction.** We claim `P_k = I − Y_kA`, where `Y_k` has nonzero columns only in positions `≤ k`.
   * `P_k = P_{k−1} − P_{k−1}E_kA = I − [Y_{k−1} + (I − Y_{k−1}A)E_k]A`.
   * So column `k` of `Y_k` is `y_k = e_k − Σ_{j<k} A_{jk} y_j = e_k − Σ_{j<k} U_{jk} y_j`, and the other
     columns are unchanged.
   * This says exactly `Y_n U = I`. Hence `P_n = I − U⁻¹A = I − U⁻¹(U + Uᵀ) = −U⁻¹Uᵀ`.
3. **Any state.** Let `Θ` be the matrix with columns `γ_a`. Then `ΘᵀUΘ = G`, and the same computation
   in `γ`-coordinates gives `−G⁻¹Gᵀ`. Also `Θ⁻¹cΘ = −(ΘᵀUΘ)⁻¹(ΘᵀUᵀΘ) = −G⁻¹Gᵀ`. ∎

**Lemma 2 (invariants of a run).** Along any run:
* every `γ_a` is a real root;
* `⟨s_{γ₁}, …, s_{γₙ}⟩ = W`;
* the Gram matrix stays upper unitriangular;
* `s_{γ₁} ⋯ s_{γₙ} = c`.

*Proof.*
1. **Reflections stay in `W`.** A move replaces `γ` by `±s_{γ'}(γ)`, and
   `s_{s_{γ'}(γ)} = s_{γ'} s_γ s_{γ'}`. So the generated group is unchanged, and the new vector is in
   `W·(old vectors) ⊆ Δ`.
2. **The product is unchanged.** For an adjacent pair, `s_{γ'} s_γ = s_{s_{γ'}(γ)} s_{γ'}`. A wiggle
   passes a vector `r` over a vector `γ` with `χ(r,γ) = χ(γ,r) = 0`, i.e. `A(r,γ) = 0`, and then
   `s_r s_γ = s_γ s_r`.
3. **Unitriangularity.** This is a direct check from exceptionality: the new pair `(γ'', γ')` has
   `χ(γ', γ'') = 0`. ∎

**Lemma 3 (heights).** For any fixed covector `ψ`, the height `ψ(γ)` of a vector does not depend on the
state containing it. A move strictly lowers the height of the vector it changes, so the total height
strictly decreases. ∎

## 3. Theorem A: YES answers are correct

The program answers YES only if two conditions hold:
* **(obtuse)** the final state has `G_ab ≤ 0` for all `a < b`;
* **(certify)** for some `m`, the rows of the matrix `(c^m)ᵀ Γ⁻¹` are each sign-coherent (all entries
  `≥ 0` or all `≤ 0`), and their signs `ε_k` pass the test `st_ok`:
  * `U_ab ≤ 0` whenever `ε_a = ε_b`;
  * `U_ab = 0` whenever `ε_a = −1` and `ε_b = +1` with `a < b`.

**Theorem A.** If both hold, then `B` is mutation equivalent to the acyclic quiver `Q_Γ` whose Euler
matrix is the final `G`.

*Proof.* (writeup Thm 4.1)
1. **Change of coordinates.** Let `θ` send a vector to its coordinates in the final basis `Γ`. Then
   `χ(x,y) = χ₀(θx, θy)`, where `χ₀` has Gram `U₀ = G`, the Euler matrix of the acyclic quiver `Q_Γ`.
   So `θ s_v θ⁻¹ = s_{θv}`. By Lemma 1 applied to both forms, `θcθ⁻¹ = c₀ = s₁ ⋯ sₙ`.
2. **The candidate c-vectors.** The certify rows are `r_k = ε_k θ(c^m e_k)`. Check the three conditions
   of the Speyer–Thomas criterion (below) for the cluster pattern of `Q_Γ`:
   * **(1) Real roots.** By Lemma 2, `e_k ∈ W·{±γ_a}`, and `c ∈ W`. After applying `θ`,
     `r_k ∈ W₀·{±e_a} = Δ₀`.
   * **(2) Same-sign pairs.** If `r_a, r_b` have the same sign, then
     `A₀(r_a, r_b) = A(e_a, e_b) = U_ab ≤ 0` by `st_ok`, since `c` preserves `A`.
   * **(3) Product of reflections.** `s_{r₁} ⋯ s_{rₙ} = θ cᵐ(s_{e₁} ⋯ s_{eₙ})c⁻ᵐ θ⁻¹ = θcθ⁻¹ = s₁ ⋯ sₙ`.
     Reorder so the positive `r`'s come first. Each swap moves a negative `r_a` past a positive `r_b`
     with `a < b`; by `st_ok`, `U_ab = 0`, so the two reflections commute.
3. **Speyer–Thomas criterion.** `n` vectors are the `c`-vectors of some seed in the cluster pattern of
   an acyclic `B⁰` iff conditions (1), (2) and (3) hold.
4. **Recovering `B`.** For that seed `t`, the Nakanishi–Zelevinsky formula `Bᵗ = Cᵀ B⁰ C` gives
   `bᵗ = χ₀(r_b, r_a) − χ₀(r_a, r_b) = χ(e_b, e_a) − χ(e_a, e_b) = U_ba − U_ab = b_ab`.
   So the seed's exchange matrix is `B`, and `B` is mutation equivalent to `Q_Γ`. ∎

**Where it is elementary.** Steps 1–2 use only Lemmas 1–2 and integer arithmetic. The only outside
inputs are the Speyer–Thomas criterion and the Nakanishi–Zelevinsky formula. In the Lean development
both are **theorems**, proved combinatorially; §5 describes how.

## 4. Theorem B: mutation-acyclic inputs get YES

**What is proved** (Lean `adj_no_best_class`, `UserImpl/AdjNo.lean`). Assume:
* `B` is mutation equivalent to a **connected wild** acyclic quiver `B⁰`;
* the program runs at an order `σ` in the "best class": `σ ∈ Λ(B)`, meaning every chordless cycle winds
  `±1` if oriented and `0` otherwise, and `σ` passes the selection (`SageSelected`).

Then for any `n + 1` distinct positive rationals, one of them, used as `s`, makes the descent halt and
answer YES.

**The chain.** Write `Φ` for the Coxeter matrix of `B⁰` and `χ₀` for its Euler form.
1. **Perron–Frobenius (the spectral package).** `Φ` has a simple real eigenvalue `ρ > 1` that strictly
   dominates the others, with positive eigenvectors `y^±` for `ρ^{±1}`.
   * The proof follows Ringel's "grip" argument: Perron–Frobenius on a cone where `Φ⁻¹` is primitive.
     A'Campo's bipartite trick covers the remaining tree-like case.
   * Only linear algebra is used.
2. **Transport to the program's order.** At the orders in question, `L c_U L⁻¹ = Φ` for a change of basis
   `L` whose columns are real roots generating `W`.
   * The `c`-vectors of a seed, in a suitable order, have Gram matrix `U(Bᵗ, σ)`. A small linear-algebra
     lemma does this, and replaces Igusa–Schiffler.
   * Each new `c`-vector is `c_j`, `s_{c_k}c_j` or `−c_k`, so the reflection group never changes.
   * Orders in `Λ(B)` are handled by Seven's chordless-cycle argument and rotations.
3. **The clock.** The Perron covectors `p = −χ₀(y⁻, ·)` and `q = −χ₀(y⁺, ·)` satisfy `p∘Φ = ρp` and
   `q∘Φ = ρ⁻¹q`. So `u = p/q` is multiplied by `ρ²` at each `Φ`-step: a clock on the `Φ`-orbits of the
   projectives.
4. **Theorem M, arrow version.** Along every arrow `k → l` of `B⁰`, the ratio `r = y⁻/y⁺` satisfies
   `r_k < r_l < ρ²r_k`.
   * *Proof:* `f(k,l) = y⁻_k (ρN + Nᵀ)_{kl} y⁺_l` is a circulation (inflow = outflow at every vertex).
   * At an edge where the ratio of the two flows is maximal, conservation gives the ratio `≤ ρ`.
   * Equality would force every vertex to have weighted degree 2, which is impossible for a wild quiver.
   * It is a flow argument of about 500 Lean lines.
5. **Sections replace slices.** For any section `k` (a cut of the clock), there is a frame `w ∈ W` whose
   vectors `w e_b` are dual to the classes `Φ^{k_a}[P_a]`.
   * Their Gram matrix is an acyclic Euler matrix.
   * The quiver is reached from `B⁰` by sink and source mutations.
   * Moving the cut by one step is a BGP-type reflection, checked with the mesh identity
     `Φx + x = Σ b·(neighbours)`.
   * The beacon's positive cone is exactly the frame's chamber (`axis_chamber`).
6. **Tits, Kac and Dyer.**
   * **Kac sign lemma:** every real root is all `≥ 0` or all `≤ 0`, via word lengths in `W`.
   * **Tits:** a generic functional with finitely many inversions has a positive system `wΔ⁺` with finite
     windows.
   * **Dyer** (case of a basis generating `W`): `n` pairwise obtuse positive real roots that form a basis
     and generate `W` are the simple roots `w e_i`.
   * All three are about 1,200 Lean lines.
7. **The descent.**
   * **Termination:** heights stay positive, the total strictly drops, and windows are finite.
   * **No stall** (full descent): if `α = A(γ, γ') > 0` and neither move lowers a height, then
     * for `α = 2`, `γ + 2k(γ − γ')` are infinitely many roots of one height;
     * for `α ≥ 3`, Chebyshev combinations give infinitely many inversions.
     Either way, a contradiction.
   * **No stall** (adjacent descent): a closest positive pair is wiggle-adjacent. This uses
     exceptional sequences of quiver representations over `ℚ` and the acyclicity of the Hom–Ext quiver.
   * **The end:** obtuse, so by Dyer it is the simple system of the beacon's chamber, i.e. the section
     frame of step 5. The certify window then succeeds.

**Where it is not elementary.** Two steps use the representation theory of quivers, built from scratch
over `ℚ` (Hom and Ext¹ as the kernel and cokernel of Ringel's map; Euler's formula by rank–nullity):
* the Speyer–Thomas criterion (§3);
* the no-stall step of the adjacent descent (step 7).

No derived categories, cluster categories or AR theory are used anywhere: "c acts as τ" is replaced by
explicit class-level formulas. Everything else is linear algebra and the combinatorics of roots,
reflections and flows.

## 5. Map to the Lean proofs

| step | Lean (in `lean/QuiverMutation/`) | elementary idea | size |
|---|---|---|---|
| Lemma 1 (Coxeter product) | `Coxeter.lean` (`companion_mul_coxeter`), `ST/Prelim.lean` (`reflProd_eq_coxeter_of_gram`) | row recursion; conjugation | ~200 lines |
| Lemma 2 (moves) | `Moves.lean`, `ST/HurwitzBasic.lean` | `s_{s_x y} = s_x s_y s_x` | ~700 |
| Speyer–Thomas | `ST/Main.lean` (`speyerThomas'`), `ST/OnlyIf.lean`, `ST/Reach.lean`, `ST/Descent.lean` | representations over `ℚ`, exceptional sequences, Hurwitz transitivity (Coxeter words), a new descent lemma for connectivity | 9,246 (18 files) |
| Nakanishi–Zelevinsky | `NZ.lean` (`exchange_eq_cT_mul_mul_c`) | induction on mutations, `μ_k(B) = FᵀBF`, sign-coherence from Speyer–Thomas + Kac | 116 |
| Theorem A | `TheoremA.lean` (`theoremA`), `UserImpl/AdjYes.lean` (`adj_yes`) | §3 | ~570 |
| Perron–Frobenius package | `SpectralExists.lean`, `RingelCone.lean`, `PerronFrobenius.lean`, `BipartiteSpec.lean` | Ringel grips, A'Campo | ~4,000 |
| transport / seed orders | `SeedOrder.lean`, `IgusaSchiffler.lean`, `SevenCycles.lean`, `ProperOrders.lean` | linear algebra; chordless cycles | ~2,500 |
| Theorem M (arrows) | `ArrowIneq.lean` (`arrow_ineq`), `GenSection.lean` (`tu_arrow`) | circulation / flow | ~550 |
| sections, `axis_chamber` | `GenSection.lean`, `GenPSet.lean`, `DescentT.lean` | mesh identity, BGP steps | ~1,900 |
| Kac, Tits, Dyer | `Kac.lean`, `Functional.lean`, `Axioms/Dyer.lean` (no axioms inside) | word length, rank-2 recurrences | ~1,200 |
| descent and no-stall | `Descent.lean`, `NoStuck.lean`, `AdjDescent/*` (`adj_descent_correct`) | finite windows; Chebyshev; Hom–Ext acyclicity | ~2,750 |
| final | `UserImpl/AdjNo.lean` (`adj_no_best_class`, `adj_no_best_class_capped`) | assembly | ~650 |

All final theorems depend only on Lean's three standard axioms (checked with `#print axioms`).

## 6. Scope: what is and is not covered

* **YES answers** (`adj_yes`): proved for **every** input, every functional `ψ` and every window, and
  with or without a cap. This is the whole of claim 1.
* **Mutation-acyclic inputs get YES** (`adj_no_best_class`) is proved with these restrictions:
  * connected wild classes only. Dynkin and affine classes are handled by a separate finite search in
    the writeup, which is not part of this Lean statement.
  * the order is assumed to be in the best class (`SageSelected`). That such an order exists is a
    separate theorem.
  * the parameter `s` is one of any `n + 1` rationals. **The program's default `s = 2^{1/(2(n+1))}` is
    not covered on this side yet.** The degree argument that would cover it (WHY-THE-BEACON-WORKS §5)
    is not formalized.
  * for the **capped** program, the entry bound (`EntryBoundOK`, CAP.md) is assumed, not proved. Its
    formalization is planned in CAP-LEAN-BLUEPRINT.md.
* **How elementary.** About 25,000 lines of Lean in total. The two representation-theoretic steps
  (Speyer–Thomas, adjacent no-stall) are the only places where anything beyond linear algebra,
  Perron–Frobenius and root combinatorics appears, and even there it is built from first principles.
  No one has yet written a short human-readable version; this note is the outline for one.
