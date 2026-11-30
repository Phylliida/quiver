# Prover prompt: polynomially many Euclid macro-steps in adjacent descent

This prompt is self-contained.
* **[cited]** marks a published theorem you may use without proof.
* **[proved]** marks a statement we have proved (machine-checked in Lean); you may use it.
* **[data]** marks exact computations.

## 0. The task

**Prove Theorem S (§2).**

**Only a complete proof is wanted.** It must cover every rank `n`, every connected mutation-acyclic quiver of wild
type, every order in the class `O⁺`, and every admissible choice of `λ±` (§1), with an explicit polynomial.

**Not wanted:**
* bounds for special families (fixed rank, small entries, trees, the families in §4);
* bounds on the number of plain moves (that number is exponential, see §5);
* statements about a modified move rule;
* potentials that are shown to drop only in some cases;
* numerical evidence;
* descriptions of where an argument stops.

If an approach leaves a case open, keep working on that case, then write up the complete argument.

**Why it matters.** Theorem S, together with the proved facts of §3, gives a short polynomial-time algorithm for
mutation-acyclicity of wild type:
1. compute the order class `O⁺` from one eigenvector;
2. check one sign condition;
3. run adjacent descent with Euclid jumps under a polynomial budget;
4. answer YES exactly when an acyclic Gram matrix is reached.

## 1. Definitions

**Quivers.** A quiver on `n` vertices is a skew-symmetric `B ∈ ℤ^{n×n}`, with `b_ij` arrows `i → j` when `b_ij > 0`.
Put `β = max |b_ij|`.
* *Mutation* `μ_k`: `b'_ij = −b_ij` if `k ∈ {i, j}`, and otherwise
  `b'_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊`.
* `B` is *acyclic* if some relabelling has `b_ij ≥ 0` for all `i < j` (*upper labelled*).
* `B` is *mutation-acyclic* if some finite sequence of mutations makes it acyclic.
* A connected mutation-acyclic `B` is *of wild type* if the Coxeter matrix of an acyclic quiver in its mutation class
  has an eigenvalue of modulus `> 1`. This does not depend on the choice of acyclic quiver.

**Companion and Coxeter matrix.** For a linear order `σ` of the vertices (position `a` holds vertex `σ(a)`),
`U = U(B, σ)` is the upper unitriangular matrix with `U_ab = −b_{σ(a)σ(b)}` for `a < b`.
* `χ_U(x, y) = xᵀUy` and `⟨x, y⟩_U = χ_U(x, y) + χ_U(y, x)`.
* `s_v(x) = x − ⟨x, v⟩_U v` for `⟨v, v⟩_U = 2`.
* `c = −U⁻¹Uᵀ = s_{e_1}⋯s_{e_n}` preserves `χ_U`. Its characteristic polynomial `det(tU + Uᵀ)` is reciprocal.

**Spectral data.** Assume:
* **(Sp)** `c` has a simple real eigenvalue `ρ > 1` with `|μ| < ρ` for all other eigenvalues `μ`.

Let `λ₊`, `λ₋` be nonzero left eigenvectors, `λ±c = ρ^{±1}λ±`, whose entries lie in `ℤ[ρ]`. Write each entry as
`Σ_{k<n} a_k ρ^k` with `a_k ∈ ℤ`, and let `h ≥ 1` be such that every coefficient `a_k` occurring has `|a_k| ≤ 2^h`
(the *bit height* of the normalization). Such `λ±` are *admissible*. An example: the first nonzero rows of the
adjugates of `c − ρ^{±1}I`, whose bit height is polynomial in `n` and `log(1 + β)`.
* Then `λ₊U⁻¹λ₊ᵀ = λ₋U⁻¹λ₋ᵀ = 0`.
* `J := λ₊U⁻¹λ₋ᵀ + λ₋U⁻¹λ₊ᵀ = (1 − ρ⁻¹)·λ₊U⁻¹λ₋ᵀ`.
* **Normalize the relative sign:** replace `λ₋` by `−λ₋` if necessary so that `J > 0`.
* The *beacon* is `ψ = s λ₊ + s⁻¹ λ₋`, with `s² = 2^{1/(n+1)}`.
* `J = ψU⁻¹ψᵀ`, whatever the value of `s`.

**Proper orders and the class `O⁺`.**
* For a cycle `w_0 − w_1 − ⋯ − w_k = w_0` of the underlying simple graph and a linear order `<`, the *winding number*
  is `#{i : w_i → w_{i+1}, w_i > w_{i+1}} − #{i : w_i ← w_{i+1}, w_i < w_{i+1}}`.
* `Λ(B)` is the set of orders in which every chordless cycle has winding number 1 if it is oriented (traversed along
  its arrows), and 0 otherwise.
* `O⁺` is the set of `σ ∈ Λ(B)` at which (Sp) holds, `λ₊` has no zero entry, and `StOk(U(B, σ), η·sgn λ₊)` for some
  `η = ±1`.
* Here `StOk(U, ε)` means: for all `a < b`, `U_ab ≤ 0` if `ε_a = ε_b`, and `U_ab = 0` if `ε_a = −1`, `ε_b = +1`.

**States.** A state is an ordered basis `w_1, …, w_n` of `ℤⁿ` whose Gram matrix `G_ab = χ_U(w_a, w_b)` is upper
unitriangular, with all heights `h_a = ψ(w_a) > 0`. The start state is `w_a = ±e_a`, signed so that `ψ(w_a) > 0`.
* For `a < b` write `a ⋖ b` if `G_ab ≠ 0`, and let `⪯` be the reflexive-transitive closure.
* A pair of positions `a < b` is *wiggle-adjacent* if no position `r` with `a < r < b` satisfies `a ⪯ r ⪯ b`.

**Moves.** Take a wiggle-adjacent pair `a < b` with `g = G_ab > 0`. There are two candidate moves.
* **Inverse** (moved `b`, pivot `a`): `r = w_b − g w_a`. It is *descending* if `|ψ(r)| < h_b`.
* **Forward** (moved `a`, pivot `b`): `r = w_a − g w_b`. It is *descending* if `|ψ(r)| < h_a`.

To perform a descending move:
1. Replace `r` by `−r` if `ψ(r) < 0`.
2. Move the vectors at the positions strictly between `a` and `b` that are `⪯ b` to just before `a`, and the others
   to just after `b`, keeping their relative order. The pair now sits at positions `(p, p+1)`.
3. Put `(r, w_a)` there for an inverse move, or `(w_b, r)` for a forward move.

The Gram matrix stays upper unitriangular. In terms of reflections:
* inverse is `(x, y) ↦ (s_x y, x)`;
* forward is `(x, y) ↦ (y, s_y x)`.

**First-found descent.** Repeat:
* scan the wiggle-adjacent pairs `(a, b)` with `G_ab > 0` in lexicographic order;
* for each pair, try inverse, then forward;
* perform the first descending move found.

**Stop** when `G` is *acyclic up to sign* (some `D = diag(±1)` has `(DGD)_ab ≤ 0` for all `a < b`), or when no
descending move exists.

**Macro-steps.** A *Euclid run* is a maximal sequence of consecutive moves, all with `g = 2`, such that each move
after the first acts on the two vectors produced by the previous move.
* The number of macro-steps of a descent is the number of Euclid runs plus the number of moves in no Euclid run.
* Along a Euclid run both vectors change by a fixed vector `t` with `⟨t, t⟩_U = 0`, and the heights form an arithmetic
  progression. So a run is computed with one division.

## 2. Theorem S (the goal)

> There is a polynomial `p` such that for every connected mutation-acyclic quiver `B` of wild type, every
> `σ ∈ O⁺`, and every admissible `λ±` of bit height `h` with `J > 0`, first-found descent at `U(B, σ)` stops after
> at most `p(n, log₂(1 + β), h)` macro-steps.

For the adjugate rows, `h` is polynomial in `n` and `log(1 + β)`, and by (P2) below the descent then stops at an
acyclic Gram matrix. The dependence on `h` cannot be dropped (§5).

## 3. Known results

**[cited]**
* **Speyer–Thomas** (*Acyclic cluster algebras revisited*). Let `B⁰` be acyclic and upper labelled, with
  `U_0 = U(B⁰, id)`, `χ_0 = χ_{U_0}`, and real roots `Δ = W·{e_i}`, where `W = ⟨s_{e_i}⟩` is taken with respect to
  `⟨ , ⟩_{U_0}`.
  * Vectors `v_1, …, v_n` are the c-vectors of some seed of the cluster pattern of `B⁰` iff:
    1. each `v_i ∈ Δ`;
    2. same-sign pairs have `⟨v_i, v_j⟩_0 ≤ 0`;
    3. ordered with the positive ones first, the product of reflections is `s_{e_1}⋯s_{e_n}`.
  * At the seed's noncrossing order `σ_t`, the c-vector matrix `L` satisfies `LᵀU_0L = U(B^t, σ_t)`.
* **Kac:** every real root is positive or negative.
* **Ringel:** the Coxeter matrix of a connected wild acyclic quiver has a simple real eigenvalue `ρ > 1`, of maximal
  modulus, with entrywise positive right eigenvectors `y^±` for `ρ^{±1}`.

**[proved]**
* **(P1) Soundness.** If `σ` passes the sign condition in the definition of `O⁺` and first-found descent at
  `U(B, σ)` reaches an acyclic Gram matrix, then `B` is mutation-acyclic.
  * Reason: the final basis gives a root frame (`LᵀVL = U` with `V` acyclic and the columns of `L` real roots).
    Coxeter powers turn it into a Speyer–Thomas certificate.
* **(P2) Completeness.** For every connected mutation-acyclic `B` of wild type, `O⁺` is nonempty, and any two of its
  orders differ by swaps of adjacent positions holding non-adjacent vertices. First-found descent at `U(B, σ)`,
  `σ ∈ O⁺`, reaches an acyclic Gram matrix after finitely many moves.
  * This is proved for the beacon above, with `λ±` the first nonzero rows of the adjugates of `c − ρ^{±1}I`.
* **(P3) Entry bound.** In the descent of (P2), every vector `w_a` that occurs has integer entries of absolute value
  at most `Ē = (n(1 + β))^{⌈c(n)⌉}`, where `c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4`.
  * Together with a Liouville bound for `ψ`, every height that occurs is at least `2^{−q(n, log(1+β))}` for an
    explicit polynomial `q`.
* **(P4) Slice chambers.** Let `B⁰` be connected, wild and upper labelled. Put `ℓ⁺ = χ_0(y⁻, ·)`,
  `ℓ⁻ = χ_0(y⁺, ·)`, and `φ_u = ℓ⁺ − u ℓ⁻` for `u > 0`.
  * For all but countably many `u`, `φ_u` is nonzero on `Δ`. Its positive roots are exactly the nonnegative
    combinations of a basis `γ_1, …, γ_n` of real roots.
  * That basis is exceptional of the type of an acyclic quiver `Q_κ` obtained from `B⁰` by sink and source
    mutations, and `φ_u(γ_a) > 0`.
  * In particular, the real roots with `|φ_u| ≤ H` are of the form `±Σ z_a γ_a` with `z ∈ ℕⁿ` and
    `Σ z_a ≤ H / min_a φ_u(γ_a)`.
* **(P5) Transport.** At an order of `O⁺` there are an acyclic upper-labelled `B⁰` in the mutation class and an
  integral `L` with `LᵀU_0L = U`, whose columns are real roots of `B⁰` (the c-vectors of a seed).
  * `L` conjugates `c` to the Coxeter matrix `Φ` of `B⁰`.
  * After replacing `L` by `−L` if necessary, `ψ∘L⁻¹ = κ·φ_u` with `κ > 0` and `u > 0`, where `u > 0` uses `J > 0`.
  * So `L` carries each state of the descent to a basis of real roots of `B⁰` whose `φ_u`-values are the heights
    divided by `κ`.
* **(P6) Inversion sets.** For a positive real root `x` of `B⁰`: `Φx` is negative iff `x = U_0^{−T}e_m` for some
  `m`; `Φ⁻¹x` is negative iff `x = U_0^{−1}e_m` for some `m`.
* **(P7) An invariant.** For every state, `J = h G⁻¹ hᵀ`, where `h = (h_1, …, h_n)`. It is constant along the descent
  and positive.

## 4. Data [exact computations]

The data covers 1401 instances with known truth (1146 mutation-acyclic of wild type), `n = 3, …, 7`, up to
`log₂ β = 3454`. Every sign was certified in exact or adaptive-precision arithmetic.

**Families**
1. `U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]` (`k` even). It needs `k/2 + 1` plain moves under any move
   sequence, and exactly 1 macro-step.
2. Deep random mutations of connected wild acyclic quivers.
3. Built `Ã₂` / `D̃₄` stretches of length up to `2⁶⁰`.
4. Composed stretches.

**Macro-steps**
* At most 53 macro-steps in every instance.
* Growth in `X = log₂ β` is roughly `log X` on deep mutations and flat on stretches. Up to `3.5·10¹⁸` plain moves
  were compressed.
* **Euclid runs suffice.** Inside every affine stretch tested (`Ã₁`, `Ã₂`, `Ã₃`, `D̃₄`, single or composed), the
  first-found rule meets a pair with `g = 2`, and one Euclid run covers the whole stretch. No longer periodic blocks
  of moves with `|g| = 1` occurred: the longest run of consecutive `|g| = 1` moves was 19, never more than `n²`.

**Potential**
* `Πh = Π_a h_a` never increases, since each move lowers one height and keeps the others.
* Over every window of `n` consecutive macro-steps it decreased by a factor of at least 1/0.62. Worst window ratios
  by rank:

  | n | 3 | 4 | 5 | 6 | 7 |
  |---|---|---|---|---|---|
  | worst ratio | 0.025 | 0.39 | 0.62 | 0.10 | 0.024 |

* Over every window of `2n` macro-steps the factor was at least 1/0.0022.
* A Euclid run always lowered `Πh` by a factor ≥ 1/0.30. The moved height is at least halved, as in Euclid's
  algorithm: the new height is `< min(h(t), H − h(t))`.
* **Endpoints:** `min h ≥ 10^{−2X}`, `Πh_end ≤ 1.17·J^{n/2}`, and `min h_end² ≤ J·10^{−0.57}`. `J` ranged from
  `10^{−1.23X}` to `10^{0.55X}`.

**Stalls.** A move with a tiny pivot (`g·h_pivot / h_moved` down to `10^{−107}`) leaves `Πh` essentially unchanged and
only reorders the pair. Within the next `n` macro-steps `Πh` always dropped by at least 1.7 decades.
* **Example 1** (`n = 4`):
  * heights (log₁₀) `(−8.71, 0, −7.95, 0)`;
  * `G = [[1, −50331648, 0, −50331650], [0, 1, 1, 1], [0, 0, 1, −1], [0, 0, 0, 1]]`;
  * a forward move with `g = 1` on positions `(1, 2)` changes `Πh` by a factor `1 − 10⁻⁸`;
  * the next macro-step is a Euclid run of length 25,165,822 that lowers `Πh` by 15.6 decades.
* **Example 2** (`n = 4`):
  * heights `(−5.77, −8.67, 0, −2.88)`;
  * `G = [[1, −1, −1533, −2], [0, 1, 586755, 766], [0, 0, 1, 766], [0, 0, 0, 1]]`;
  * an inverse move with `g = 586755` changes `Πh` by a factor of about `1 − 10^{−3.3}`;
  * the next macro-step lowers it by 5.3 decades.

## 5. Barriers and dead ends

* **Plain moves are exponential.** `U_k` needs `k/2 + 1` moves under every move sequence. The bound must count Euclid
  runs as single steps.
* **No per-step potential.** Stalls (§4) are genuine and necessary. Rules that forbid them (a Lovász-type condition:
  move only if the moved height shrinks by a factor ≤ 1/2 or ≤ 3/4) leave about half of the mutation-acyclic
  instances stuck. Any potential argument must work over windows of several macro-steps.
* **Position-weighted products fail.** `Σ_a c_a log h_a` with weights decreasing in position (LLL's potential)
  behaves as follows:
  * it drops by at least `log(3/2)` on forward moves with `g ≥ 3` and on Euclid runs;
  * it rises by up to `10^{336}` on inverse moves, and by up to `10^{17.8}` on wiggles.

  Mirror weights fail the other way round. Rules using only forward moves, or only inverse moves, leave about half
  of the instances stuck.
* **No lower bound from `J` alone.** `Πh_end` can be as small as `J^{n/2}·10^{−399}`. Lower bounds must come from
  integrality (P3) or the structure of the endpoint (P4).
* **The relative sign matters.** With `J < 0` (the opposite sign of `λ₋`) the descent gets stuck on 679 of the
  mutation-acyclic instances. A proof must use `J > 0`.
* **Higher-rank affine blocks.** `Ã₂` has no pair with `g = 2`. Stretches built inside `Ã₂`, `Ã₃` and `D̃₄` blocks
  were nevertheless always entered through a `g = 2` pair (§4). A proof must either explain why first-found descent
  does this, or bound such blocks another way.

* **The normalization matters, so the bound must depend on `h`.** Take `n = 4`, `β = 3` and the identity order, with
  `U = [[1, −1, −3, 2], [0, 1, 0, −1], [0, 0, 1, −1], [0, 0, 0, 1]]`.
  * This quiver is mutation-acyclic: mutating at 4 and then at 2 gives an acyclic quiver. The identity order lies in
    `O⁺`.
  * The Coxeter polynomial is `t⁴ − 4t³ − 6t² − 4t + 1`, with `ρ ≈ 5.2745`. Put
    `L(t) = (t³+t²+t+1, t²−2t−1, −t²−2t−3, 2−2t²)`. Then `λ₊ = L(ρ)` and `λ₋ = −ε·L(ρ⁻¹)` are left eigenvectors, and
    `J = ε(144(ρ+ρ⁻¹) + 192) > 0`.
  * **At `ε = 0`** (the boundary `J = 0`), first-found descent is exactly periodic: a block of 9 moves, 6 of them with
    `g ≠ 2`, repeats forever, with all heights multiplied by some `θ ∈ (1/16, 1)` per period.
  * **For `ε = 2^{−30M−30}`** the descent follows at least `M` periods, so it takes at least `6M` macro-steps, while
    the bit height of the normalization is about `30M`.
  * Measured on the same quiver: the number of macro-steps grows linearly in `log₂` of the normalization ratio,
    about 1.25 macro-steps per bit. It is 4 for the adjugate rows and 300 at ratio `2^{240}`.
* **`J/‖ψ‖²` alone does not control the count.** It tends to 0 in the example above, but deep instances with
  `J/‖ψ‖²_∞ ≈ 10^{−90}` finished in 15 macro-steps. An arbitrary real normalization could also place the beacon
  extremely close to a wall. Bit height rules out both effects, through Liouville-type lower bounds.

## 6. What to report

A complete proof of Theorem S, with the polynomial `p` explicit. State clearly which results of §3 are used and
where.
