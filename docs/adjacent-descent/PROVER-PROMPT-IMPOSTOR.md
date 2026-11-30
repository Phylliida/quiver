# Prover prompt: impostors at proper orders

This prompt is self-contained.
* **[cited]** marks a published theorem you may use without proof.
* **[proved]** marks a statement we have proved (machine-checked in Lean); you may use it.
* **[data]** marks exact computations.

## 0. The task

**Resolve Conjecture I (§2):** either prove it for all quivers, or give an explicit counterexample with a complete,
exact verification.

**Only a complete resolution is wanted.**
* **A proof** must cover every rank `n` and every connected quiver satisfying the hypotheses.
* **A counterexample** must give `B`, the order `σ`, the sign choice, and the model `(N, S)`, verified in exact
  arithmetic. It must also contain a rigorous proof that `B` is not mutation-acyclic, for example a full subquiver
  of rank 3 that is mutation-cyclic by the criterion of Beineke–Brüstle–Hille (§4).
* **Not wanted:**
  * proofs for special classes (fixed rank, trees, small entries);
  * reformulations or partial reductions;
  * numerical evidence;
  * descriptions of where an argument stops.
* If an approach leaves a case open, keep working on that case until the question is resolved, then write up the
  complete argument.

## 1. Definitions

* **Quivers.** A quiver on `n` vertices is a skew-symmetric `B ∈ ℤ^{n×n}`, with `b_ij` arrows `i → j` when
  `b_ij > 0`.
  * *Mutation* `μ_k`: `b'_ij = −b_ij` if `k ∈ {i, j}`, and otherwise
    `b'_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊`.
  * `B` is *acyclic* if some relabelling has `b_ij ≥ 0` for all `i < j` (*upper labelled*).
  * `B` is *mutation-acyclic* if some finite sequence of mutations makes it acyclic.
* **Companion.** For a linear order `σ` of the vertices (position `a` holds vertex `σ(a)`), `U = U(B, σ)` is the
  upper unitriangular matrix with `U_ab = −b_{σ(a)σ(b)}` for `a < b`.
  * `χ_U(x, y) = xᵀUy` and `⟨x, y⟩_U = χ_U(x, y) + χ_U(y, x)`.
  * `s_v(x) = x − ⟨x, v⟩_U v` for `⟨v, v⟩_U = 2`.
  * `c = c_U = −U⁻¹Uᵀ = s_{e_1}⋯s_{e_n}`, the *Coxeter matrix*. It preserves `χ_U`. If `SᵀVS = U` with
    `S ∈ GL_n(ℤ)` and `V` upper unitriangular, then `S c_U = c_V S`.
* **Proper orders `Λ(B)`.** For a cycle `w_0 − w_1 − ⋯ − w_k = w_0` of the underlying simple graph and a linear
  order `<`, the *winding number* is
  `#{i : w_i → w_{i+1}, w_i > w_{i+1}} − #{i : w_i ← w_{i+1}, w_i < w_{i+1}}`.
  `Λ(B)` is the set of linear orders in which every chordless cycle has winding number 1 if it is oriented
  (traversed along its arrows), and 0 otherwise.
* **Beacon.** Assume:
  * **(Sp)** `c` has a simple real eigenvalue `ρ` with `|ρ| > 1` and `|μ| < |ρ|` for all other complex eigenvalues
    `μ`. (Then `ρ⁻¹` is also a simple eigenvalue, since the characteristic polynomial `det(tU + Uᵀ)` is
    reciprocal.)

  Let `λ_±` be left eigenvectors for `ρ^{±1}` with entries in `ℚ(ρ)`, and assume `λ_+` has no zero entry. Fix
  `s > 0` with `s² ∉ ℚ(ρ)`, for example `s² = 2^{1/(n+1)}`. The beacon is `ψ = s λ_+ + s⁻¹ λ_-`, for either
  relative sign of `λ_-`.
  * Then `ψ(e_a) ≠ 0` for all `a`.
  * Put `ε_a = sgn ψ(e_a)`, `C_0 = diag(ε)`, and `h_a = |ψ(e_a)| > 0` (the *start heights*).
* **Acyclic model.** An *acyclic model* of `(U, ψ)` is a pair `(N, S)` of integer matrices with:
  * **(M1)** `N ≥ 0` entrywise and strictly upper triangular. Then `1 − N` is the Euler matrix of the acyclic
    quiver `Q_N` with `N_ab` arrows `a → b`.
  * **(M2)** `S ∈ GL_n(ℤ)` and `Sᵀ(1 − N)S = U`.
  * **(M3)** `d := ψS⁻¹` has all entries `> 0`. That is, `ψ` is positive on the columns of `S⁻¹`, the would-be
    simple roots.
  * **(M4)** `T := S C_0` has all entries `≥ 0`. Each sign-normalized start vector `ε_a e_a` has nonnegative
    coordinates in that basis.

## 2. Conjecture I (no impostors at proper orders)

> Let `B` be a connected quiver and `σ ∈ Λ(B)`. Suppose `c_{U(B,σ)}` satisfies (Sp), `λ_+` has no zero entry, and,
> for one of the two relative signs of `λ_-`, `(U(B,σ), ψ)` has an acyclic model. Then `B` is mutation-acyclic.

**Why it matters.** Together with the proved facts of §3, Conjecture I gives the following.
* **For wild classes:** a connected `B` whose acyclic seeds are wild is mutation-acyclic iff some `σ ∈ Λ(B)`, with
  one of the two signs, has an acyclic model.
* **It is a finite check:** there are finitely many models (F2 below).
* **What it would remove:** the Speyer–Thomas certificate, the Coxeter-shift search and the τ-shift argument
  currently needed for soundness. The decidability proof would become "finitely many acyclic models, and any model
  at a proper order is genuine".

## 3. Known results

**[cited]**
* **Speyer–Thomas** (*Acyclic cluster algebras revisited*). Let `B⁰` be acyclic and upper labelled, with
  `U_0 = U(B⁰, id)`, `χ_0 = χ_{U_0}`, and real roots `Δ = W·{e_i}`, where `W = ⟨s_{e_i}⟩` is taken with respect
  to `⟨ , ⟩_{U_0}`.
  * Vectors `v_1, …, v_n` are the c-vectors of some seed of the cluster pattern of `B⁰` iff:
    1. each `v_i ∈ Δ`;
    2. same-sign pairs have `⟨v_i, v_j⟩_0 ≤ 0`;
    3. ordered with the positive ones first, the product of reflections is `s_{e_1}⋯s_{e_n}`.
  * The c-vectors of a seed are the classes of a noncrossing complete exceptional sequence in
    `mod kQ₀ ∪ (mod kQ₀)[−1]`, and `B^t = C_tᵀ B⁰ C_t` (Nakanishi–Zelevinsky).
* **Kac:** every real root is positive or negative.
* **Ringel:** a connected wild acyclic quiver's Coxeter matrix has a simple real eigenvalue `ρ > 1`, of maximal
  modulus, with positive right eigenvectors for `ρ^{±1}`.
* **Neville / Fomin–Neville:** every mutation-acyclic quiver has a totally proper cyclic ordering, unique up to
  wiggles.
* **Beineke–Brüstle–Hille:** a cyclic triangle with weights `a, b, c ≥ 2` is mutation-cyclic iff
  `a² + b² + c² − abc ≤ 4`.
* **Buan–Marsh–Reiten:** full subquivers of mutation-acyclic quivers are mutation-acyclic.

**[proved]**
* **(F1) Certificates.** Let `U = U(B, σ)` and let `(N, S)` satisfy (M1), (M2). Suppose that for some `m ∈ ℤ` and
  `g = ±1` the vectors `r_k = g S c^m e_k` are real roots of `Q_N`, each positive or negative, and satisfy
  `StOk(U, sgn r)`. (`StOk` means: for `a < b`, `U_ab ≤ 0` if the signs agree, and `U_ab = 0` if `r_a` is
  negative and `r_b` positive.) Then `B` is mutation equivalent to `Q_N`.
* **(F2) Finiteness.** `(U, ψ)` has only finitely many acyclic models, and they can be listed.
  * The trace bound gives `Σ N_ij² ≤ n + tr c`.
  * `J = ψU⁻¹ψᵀ = d(1−N)⁻¹dᵀ` bounds `max d` from below, and hence the row of `T` belonging to the largest `d_j`.
  * That row determines `d`, through the positive Perron eigenvectors of `c_{1−N}`.
  * The other rows satisfy `T_ik ≤ h_k/d_i`.
  * Every model has `Q_N` connected and wild, with Coxeter characteristic polynomial equal to that of `c`.
* **(F3) Completeness.** If `B` is mutation equivalent to a connected wild acyclic quiver, then for some
  `σ ∈ Λ(B)` and one of the two signs, (Sp) holds, `λ_+` has no zero entry, and `(U(B,σ), ψ)` has an acyclic
  model. Two facts go into this:
  * seed orders lie in `Λ(B)`;
  * the beacon's chamber is the positive system of an acyclic seed reflection-equivalent to `B⁰` (a slice), whose
    simple roots give the model.
* **(F4) Seed orders.** For a seed `t` with noncrossing order `σ_t` and c-vector matrix `L = (c^t_{σ_t(1)} ⋯)`:
  * `LᵀU_0L = U(B^t, σ_t)`;
  * `StOk(U(B^t, σ_t), sgn of the c-vectors)` holds;
  * `σ_t ∈ Λ(B^t)`.

## 4. Data [exact computations]

* **The Fomin–Neville pair.** Use the encoding `(b12, b13, b14, b23, b24, b34)`.
  * `Q = (1, 2, −2, 0, −2, 2)` is **not** mutation-acyclic: its full subquiver on `{1, 3, 4}` is the Markov triangle.
  * It has a proper cyclic ordering whose companion lies in the signed braid orbit of the companion of the
    acyclic quiver `Q' = (−1, 2, 0, 0, −2, −2)` (Fomin–Neville). So congruence to an acyclic Euler form, even at a
    proper ordering, does **not** imply mutation-acyclicity.
  * `Λ(Q)` has 8 orders. At none of them, for either sign, does `(U(Q, σ), ψ)` have an acyclic model: the
    positivity conditions (M3), (M4) exclude the Fomin–Neville congruence.
  * At 12 of the 48 (order, sign) pairs **outside** `Λ(Q)`, models exist. For example, at `σ = (1, 2, 4, 3)` the
    sign-normalized companion `C_0UC_0` is itself an acyclic Euler form, with `T = I`. So properness is necessary.
* **Rank 3.** The mutation-cyclic triangles tested (`a, b, c ≥ 2`, `a² + b² + c² − abc ≤ 4`) fail (Sp) at all
  orders of `Λ`. The mutation-acyclic ones tested have models at all orders of `Λ`.
* **Random rank 4.** Connected, non-acyclic quivers with `|b_ij| ≤ 2`, checked against an exact decider:
  two random batches (seeds 1 and 2, 40 draws each, duplicates and decider timeouts discarded) gave 24 decided
  quivers.
  * **NO (18 quivers).** 6 have empty `Λ(Q)`. The other 12 have 4 or 8 proper orders, and none of these orders, for
    either sign, has an acyclic model.
  * **YES (6 quivers).** Each has an acyclic model at some order of `Λ(Q)`; the sampled `Λ` sizes were 4, 8 and 12.
  * **Discarded.** 11 draws hit the decider or model-search timeout.
  * No counterexample to Conjecture I was found. The quivers are listed in `impostor/batch1.log` and
    `impostor/batch2.log`.

## 5. Barriers and dead ends

* **Congruence alone fails.** Braid orbits of companions contain the Gram matrices of all complete exceptional
  sequences, not only of c-vector sequences (Fomin–Neville pair above). A proof must use positivity (M3)/(M4)
  together with properness.
* **Positivity alone fails** (the models outside `Λ(Q)` above).
* **Real roots don't distinguish.** The columns of `S⁻¹` and the vectors `S e_k` are automatically real roots of
  `Q_N` for models arising from exceptional sequences, so real-root conditions cannot tell an impostor from a
  genuine model.
* **The certificate condition is not implied directly.** Genuine models need not satisfy `StOk` at `m = 0`: the
  slice model's rows have the slice's signs, not the c-vector signs. A proof that goes through (F1) must find a
  Coxeter shift `m` that works. Any argument relating the beacon's sign pattern to `StOk` must handle the fact that
  the `λ_+` sign test passes at essentially one class of `Λ(B)`.
* **Total properness is not checkable here.** It is a property of the whole proper mutation class, not a finite
  test. The hypothesis `σ ∈ Λ(B)` only gives winding numbers on chordless cycles.

## 6. What to report

* **If true:** a complete proof, with exact statements of every cited result used.
* **If false:** an explicit counterexample `(B, σ, sign, N, S)`, with:
  * an exact verification of (M1)–(M4) and of `σ ∈ Λ(B)` and (Sp);
  * a rigorous proof that `B` is not mutation-acyclic.
