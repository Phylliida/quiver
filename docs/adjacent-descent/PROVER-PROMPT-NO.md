# Prover prompt: a complete, readable proof that non-mutation-acyclicity is semi-decidable

This prompt is self-contained.
* **[cited]** marks a published theorem you may use without proof. Only the theorems so marked may be cited.
* **[proved]** marks a statement we have proved (machine-checked), given with a proof or proof sketch. You may use
  it, but check it.

## 0. The task

A quiver on `n` vertices is a skew-symmetric `B ∈ ℤ^{n×n}`. It is **mutation-acyclic** if some finite sequence of
mutations makes it acyclic. Breadth-first search over mutation sequences halts on every mutation-acyclic input, so
mutation-acyclicity is semi-decidable.

**Prove the converse half:** give an explicit algorithm that, on input `B`, halts if and only if `B` is **not**
mutation-acyclic, and prove this completely. Together with breadth-first search this decides mutation-acyclicity.

**Only a complete proof is wanted.**
* **Citations.** Every step must be proved in your answer, or be a [cited] theorem of §2, or a [proved] statement
  of §3 that you have checked. You may **not** cite any decidability result, algorithm or size bound for
  mutation-acyclicity or mutation equivalence. In particular you may not cite Tang's decidability theorem, or any
  statement of the form "a mutation-acyclic quiver has an acyclic seed, certificate or c-vector set of bounded
  size".
* **Scope.** The proof must cover every `n` and every input, including inputs of finite and affine type.
* **Not wanted:**
  * proofs for special classes;
  * algorithms that are only claimed to halt;
  * lists of open steps.
* If a step of your argument is open, keep working on it until it is closed, then write up the complete proof.
* **What we are after.** The purpose is a proof a mathematician can read. Prefer short structural arguments to
  explicit numerical estimates. Explicit runtime bounds are not required.

## 1. Definitions

* **Mutation** `μ_k`: `b'_ij = −b_ij` if `k ∈ {i, j}`, and otherwise
  `b'_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊`.
* `B` is **acyclic** if some relabelling is upper labelled (`b_ij ≥ 0` for `i < j`).
* **Companion.** For a linear order `σ` (position `a` holds vertex `σ(a)`):
  * `U = U(B, σ)` is upper unitriangular with `U_ab = −b_{σ(a)σ(b)}` for `a < b`;
  * `χ_U(x, y) = xᵀUy`, and `⟨x, y⟩_U = χ_U(x, y) + χ_U(y, x)`;
  * `s_v(x) = x − ⟨x, v⟩_U v` for `⟨v, v⟩_U = 2`;
  * the **Coxeter matrix** is `c_U = −U⁻¹Uᵀ = s_{e₁}⋯s_{e_n}`.
* **Acyclic `B⁰`** (upper labelled):
  * `U₀ = U(B⁰, id)` is the Euler matrix of `kQ₀` in the basis of simple modules, and `Φ = c_{U₀}`;
  * the real roots are `Δ = W·{e_i}` with `W = ⟨s_{e_i}⟩`, and `Δ⁺ = Δ ∩ ℕⁿ`.
* **c-vectors.** Seeds are attached to the vertices of the `n`-regular tree starting from `(B⁰, I)`, with
  principal coefficients. The c-vectors of a seed `t` are the columns of the bottom half, `C_t`.

## 2. Cited theorems

* **[cited] Speyer–Thomas** (*Acyclic cluster algebras revisited*, Thm 1.4). Vectors `v_1, …, v_n ∈ ℤⁿ` are the
  c-vectors of some seed if and only if:
  1. each `v_i ∈ Δ`;
  2. same-sign `v_i, v_j` have `⟨v_i, v_j⟩₀ ≤ 0`;
  3. they can be ordered with the positive ones first so that the product of reflections is `s_{e₁}⋯s_{e_n}`.

  Moreover (Thms 1.1 and 7.2):
  * the c-vectors of a seed are the classes of a complete exceptional sequence `(V_a)` in
    `mod kQ₀ ∪ (mod kQ₀)[−1]`, which is noncrossing;
  * `b^t_{ℓ(a)ℓ(b)} = χ₀([V_b], [V_a]) − χ₀([V_a], [V_b])`, equivalently `B^t = C_tᵀB⁰C_t` (Nakanishi–Zelevinsky).
* **[cited] Neville–Thomas** (*A skew-symmetrizable extension of cyclically ordered quivers*).
  * Every mutation-acyclic `B` is totally linearly proper.
  * At each seed, `U(B^t, σ_t) = C_tᵀU₀C_t` for the noncrossing order `σ_t` (a *seed order*).
  * Proper mutations act on companions by signed braid words.
* **[cited] Kac.** Every real root of an acyclic quiver is positive or negative.
* **[cited] Ringel.** For a connected wild acyclic `Q₀` (some eigenvalue of `Φ` has modulus `> 1`):
  * `Φ` has a simple real eigenvalue `ρ > 1` with `|μ| < ρ` for all other eigenvalues `μ`;
  * the right eigenvectors `y⁺`, `y⁻` for `ρ`, `ρ⁻¹` can be taken with all entries `> 0`.
* **[cited] Coxeter groups (Tits; Deodhar, Dyer).**
  * Positive systems of `W` with finite inversion sets are `wΔ⁺`, with simple systems `w{e_i}`.
  * Every reflection subgroup has a canonical simple system with pairwise nonpositive pairings.
* **[cited] Hereditary algebras (Happel, Ringel; Crawley-Boevey).**
  * Indecomposables of `D^b(kQ₀)` are shifted modules.
  * Serre duality holds, with `[τX] = Φ[X]`.
  * The transjective component `T` is directed (preprojectives together with shifted preinjectives,
    `≅ ℤQ₀^op`).
  * Sections give tilting objects (APR tilts) whose hearts are `mod kQ_Σ` for `Q_Σ` reflection-equivalent to
    `Q₀`, with positive roots `{[X] : X ∈ T_{≥Σ}} ∪ {regular} ∪ {−[Y] : Y ∈ T_{<Σ}}`.
  * The braid group acts transitively on complete exceptional sequences.

## 3. Proved tools

**(T1) Certificates [proved].** Let `B⁰` be acyclic, and let `r_1, …, r_n` satisfy (1)–(3) of Speyer–Thomas, with
`b_{σ(a)σ(b)} = r_aᵀB⁰r_b` for all `a, b`. Then `B` is mutation-equivalent to `B⁰`.
*Proof:* Speyer–Thomas gives a seed with these c-vectors, and the NZ formula gives its exchange matrix.

In particular a family `Γ` obtained from `(e_a)` by moves `γ_i ↦ ±s_{γ_j}γ_i` is a certificate as follows:
* `Γ` has `⟨γ, γ'⟩ ≤ 0` throughout;
* its Euler Gram matrix is unitriangular in some order, which gives an acyclic `Q_Γ`;
* for some `m ∈ ℤ`, the `Γ`-coordinates of `c_U^m e_k` are strictly sign-coherent with signs `ε`, and `StOk(U, ε)`
  holds. `StOk` means: `U_ab ≤ 0` whenever `a < b` have equal signs, and `U_ab = 0` whenever `ε_a = −` and `ε_b = +`.

Then `B ~ Q_Γ`.

**(T2) Trace bound [proved].** For acyclic `Q` with `U = 1 − N`: `Σ_{i<j} b_ij² ≤ n + tr Φ_Q`.

**(T3) Beacon and descent [definitions].**
* **Beacon.** At an order with `c_U` having a simple real dominant eigenvalue `ρ`, `|ρ| > 1`, let `λ±` be left
  eigenvectors for `ρ^{±1}` and `ψ = sλ₊ + λ₋/s` with `s² = 2^{1/(n+1)}`.
* **Descent.** Start with `γ_a = ±e_a`, signed so that `ψ(γ_a) > 0`. A move replaces `γ_m` by
  `±(γ_m − αγ_p)` with `α = χ_U(γ_p, γ_m) > 0`, at an adjacent pair, when this lowers `ψ(γ_m)`; the sign keeps the
  height positive. It stops when no move lowers a height.
* **Properties.** Gram matrices stay unitriangular, and the total height strictly decreases.

**(T4) Search rule [proved].**
* **Candidates.** A candidate is `(N, S)`:
  * `N ≥ 0`, integral and strictly upper triangular;
  * `S ∈ GL_n(ℤ)` with `Sᵀ(1 − N)S = U`, `ψS⁻¹ > 0`, and `S·γ_a ≥ 0` for the start vectors.
* **Finiteness.** There are only finitely many candidates.
  * `b = n + tr c_U` bounds `N`, by (T2).
  * Candidates are connected and wild, so Ringel's positive `y⁺` exists for `c_{1−N}`.
  * `J = ψU⁻¹ψᵀ = dB⁻¹dᵀ` with `d = ψS⁻¹`. This gives `d_max ≥ √(J/(n²·max B⁻¹))`, which bounds the row `q` of
    `S·(start)` at an index of largest `d`.
  * `d` lies in the pencil of left eigenvectors of `c_{1−N}`, and `(N, q)` determines it through
    `S v = a y⁺` (`v` a right eigenvector of `c_U`), with `a = q·v/y⁺_j`.
  * The other rows are then bounded by `h_k/d_i`.
* **Halting.** Along any infinite sequence of distinct families with heights in `(0, H]`, every candidate
  eventually has some vector with a negative `S`-coordinate. (`S·γ ≥ 0` with `d·(Sγ) ≤ H` leaves finitely many
  values.) So descent together with the rule "stop when no candidate is compatible with every family so far"
  halts on every input.

**(T5) Arrow inequality and slice chambers [proved].** Let `Q₀` be connected and wild, and put `θ_i = y⁻_i/y⁺_i`.
* **Arrow inequality.** For every arrow `k → l`: `θ_k < θ_l < ρ²θ_k`.
  * *Proof (flow argument):* put `g(k,l) = y⁻_k(ρN + Nᵀ)_{kl}y⁺_l`. The eigen-equations give
    `Σ_l g(l,i) = Σ_l g(i,l) = (1+ρ)y⁺_iy⁻_i`. An extremal ratio `T = max g(j,i)/g(i,j) ≥ ρ` forces equality at
    every edge, hence every vertex has degree sum 2, which contradicts wildness.
* **Consequences.**
  * With directedness, the ratio `u = p/q` of the Perron functionals `p = −χ₀(y⁻, ·)`, `q = −χ₀(y⁺, ·)` strictly
    decreases along nonzero maps in `T`.
  * Hence, for every generic `u`, the set `{X ∈ T : u(X) < u}` is `T_{≥Σ}` for a section `Σ`, and the functional
    `uq − p` is positive exactly on the positive roots of `Q_Σ` (**slice chamber**).
* **At a seed order** with transport `L` (`Le_a` = the c-vectors), `ψ∘L⁻¹` is a positive multiple of `uq − p`
  for some `u`.

**(T6) Descent at a seed order [proved].** At a seed order with `ψ∘L⁻¹` generic, descent never gets stuck:
* if a pair had both moves non-lowering, the rank-2 reflection subgroup would contradict Dyer;
* descent terminates, because heights take finitely many values below any bound.

It ends at `L⁻¹(simples of Q_Σ)`, by (T5).

**(T7) Axis walk [proved for seed orders].** From the descent's final chamber, walk along the axis
`θ ↦ θλ₊ + λ₋` in both directions, crossing one wall at a time (`γ_i ↦ −γ_i`, `γ_j ↦ s_{γ_i}γ_j`), and in each
chamber test (T1) with `m = 0`.
* At a seed order of a seed `t` whose initial seed is the slice `Q₁` of some generic `u`, the walk reaches `Q₁`'s
  chamber. There the `Γ`-coordinates of `e_a` are the c-vectors of `t`, so (T1) succeeds.
* Walking `j` periods equals testing `c_U^{∓j}` in a fixed chamber.

## 4. What remains: the barriers

The algorithm suggested by §3 is:
1. **YES:** breadth-first search, or (T1).
2. **NO:** reject every order, where an order is rejected when:
   * the search rule fires; or
   * descent gets stuck; or
   * descent ends with a non-triangular Gram matrix; or
   * the axis walk ends without a certificate.

Steps that need a complete argument:

* **(B1) A stopping test for the axis walk, and its soundness at seed orders.**
  * At a seed order each `Γ`-coordinate row of `c^m e_a` comes from a τ-orbit, so its sign switches at most once
    in `m` (directedness). Hence "every row has reached its asymptotic sign `sgn λ±(e_a)`" is a valid stopping test
    there.
  * At other orders the test has to terminate, or the order has to be rejected by a structural test. A cleaner
    certificate-completeness argument than the axis walk is equally welcome.
* **(B2) Termination at non-seed orders of every stage.** The search rule covers descent. The walk needs its own
  argument, or a reduction to (T4).
* **(B3) Finite and affine type.** Here `ρ = 1`, so there is no beacon.
  * The class is finite, and every member has `|b_ij| ≤ 2` [this needs a proof or a valid citation].
  * Is there a direct NO certificate?
* **Dead ends:**
  * **Euler congruence alone is not enough.** A run can end obtuse and Euler-triangular without `B` being
    mutation-acyclic: braid orbits contain the companions of all complete exceptional sequences, not only of seeds.
    So some form of (T1) is needed.
  * **No normalization, no finiteness.** Without the beacon normalization the candidate set of (T4) is infinite
    (Coxeter powers act on it).
  * **Explicit size bounds** (Liouville-type separation) work but are long. Avoid them if possible.

## 5. What to report

A complete algorithm and a complete proof that it halts exactly on non-mutation-acyclic inputs. Mark every
citation, and check every [proved] tool you use. Keep the proof as short and structural as you can.
