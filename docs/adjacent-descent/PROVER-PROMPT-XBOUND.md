# Prover prompt: an a-priori bound O(n·(log ρ + s)) on the beacon's height range (end-to-end polynomial bound)

This prompt is self-contained.
* **[cited]** marks a published theorem you may use without proof.
* **[proved]** marks a statement whose proof is complete and machine-checked; use it freely and do not re-derive it.
* **[proof given]** marks a short statement whose complete proof is written out here; use it freely.
* **[data]** marks computations.

Everything in §3 is already established. The only new mathematics needed is Theorem X (§2).

## 0. The task

**Prove Theorem X (§2).**

**Only a complete proof is wanted.** It must cover every rank n and every connected mutation-acyclic quiver of wild
type, with an explicit absolute constant C.

**Not wanted:**
* bounds for special families (fixed rank, small entries, trees, paths, bounded seeds);
* bounds worse than C·n·(log₂(1+ρ) + s);
* numerical evidence;
* reformulations;
* re-proofs of §3;
* descriptions of where an argument stops.

If an approach leaves a case open, keep working on that case, then write up the complete argument.

**Why it matters (§3.1).** A decision procedure for mutation-acyclicity is proved correct. On wild inputs it runs a
descent that makes at most 3·10⁷·n⁵·(X̂+1) steps, where X̂ is any proved a-priori upper bound on the height range X of
§1.
* The bound is needed because a NO input has no chamber, so its descent need not stop: the procedure stops after the
  budget and answers NO.
* The only proved bound so far is X̂ = 103(n+1)⁵(s+1). It comes from worst-case Liouville estimates and makes the
  procedure O(n¹⁰·s) steps.
* Theorem X, together with log₂ρ ≤ n·(½log₂n + s) (§3.10), makes it O(n⁷·(s + log n)) steps.
* X̂ also sets every bit size. The height floor is Σ_a|ψ(e_a)|/DW with DW = n·2^{X̂}, and the vector entries are capped by
  EW = n!·DWⁿ, so query sizes, oracle precision and bisection lengths all scale with n·X̂. The current machine-checked
  cost is about (n+s+3)⁴⁰, and with Theorem X it would drop to about (n+s+3)²⁸.
* The target's shape matches the data: X ≈ ½·L·log₂ρ on families with a tail of length L, and X ≈ s + 2 on a family
  with constant ρ (§4, §5).

## 1. Definitions

**Quivers.** A quiver on n vertices is a skew-symmetric B ∈ ℤ^{n×n}. Put β = max|b_ij| and s = ⌈log₂(1+β)⌉.
* Mutation μ_k: b′_ij = −b_ij if k ∈ {i,j}, and otherwise b′_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊.
* B is *acyclic* if some relabelling is upper triangular with nonnegative entries (*upper labelled*), and
  *mutation-acyclic* if some mutation sequence makes it acyclic.
* A connected mutation-acyclic B is *of wild type* if the Coxeter matrix of an acyclic quiver in its class has an
  eigenvalue of modulus > 1.

**Companion, form, roots, Coxeter matrix.** For a linear order σ of the vertices, U = U(B,σ) is upper unitriangular
with U_ab = −b_{σ(a)σ(b)} for a < b.
* χ_U(x,y) = xᵀUy and ⟨x,y⟩_U = χ_U(x,y) + χ_U(y,x).
* s_v(x) = x − ⟨x,v⟩_U·v for ⟨v,v⟩_U = 2; W_U = ⟨s_{e_1}, …, s_{e_n}⟩.
* The *roots* of U are Δ_U = W_U·{e_a}.
* c = −U⁻¹Uᵀ = s_{e_1}⋯s_{e_n}. Its characteristic polynomial det(tU+Uᵀ) is reciprocal. In the wild cases below,
  c has a simple real eigenvalue ρ > 1 of maximal modulus.

**The Perron order class O⁺.**
* Λ(B) is the set of orders in which every chordless cycle has winding number 1 if it is oriented and 0 otherwise.
  The winding number of w_0 − ⋯ − w_k = w_0 under < is #{i : w_i → w_{i+1}, w_i > w_{i+1}} − #{i : w_i ← w_{i+1}, w_i < w_{i+1}}.
* O⁺ is the set of σ ∈ Λ(B) such that some left ρ-eigenvector λ of c has no zero entry and StOk(U, ±sgn λ) holds.
  StOk(U,ε) means: for a < b, U_ab ≤ 0 if ε_a = ε_b, and U_ab = 0 if (ε_a, ε_b) = (−1, +1).

**The beacon grid.**
* Write adj(xI − c) = Σ_{d=0}^{n−1} A_d·x^d, with integer matrices A_d. Put λ₊^{(r)} = row r of adj(ρI − c) =
  Σ_d A_d ρ^d, and λ₋^{(r)} = row r of ρ^{n−1}·adj(ρ⁻¹I − c) = Σ_d A_{n−1−d} ρ^d. Nonzero rows are left eigenvectors
  for ρ^{±1}.
  * This is the **balanced normalization**: both are integer polynomials in ρ with the same coefficients, in reversed
    order. The factor ρ^{n−1} is essential (§5).
* For rows r₊, r₋, signs g, ε ∈ {±1}, and j ∈ {0, …, 2n}, put s_j = ρ^{j/(2n+1)} and
  ψ = g·(s_j·λ₊^{(r₊)} + ε·s_j⁻¹·λ₋^{(r₋)}).
* These 4n²(2n+1) functionals form the *grid*.

**Admissibility, simple system, height range.** ψ is *admissible* if ψ(x) ≠ 0 for all x ∈ Δ_U and
Δ_U^ψ = {x ∈ Δ_U : ψ(x) > 0} has a simple system Π_ψ = (γ_1, …, γ_n): a ℤ-basis inside Δ_U^ψ such that Δ_U^ψ lies
in the nonnegative integer span of Π_ψ. Then
X(U,ψ) = log₂( max_a |ψ(e_a)| / min_k ψ(γ_k) ),
which is invariant under positive rescaling of ψ.

## 2. Theorem X (the goal)

> There is an absolute constant C such that, for every connected mutation-acyclic quiver B of wild type and every
> σ ∈ O⁺, some grid functional ψ for U = U(B,σ) is admissible, with ψ∘L⁻¹ a positive multiple of a δ-good φ_u (§3.8),
> and X(U,ψ) ≤ C·n·(log₂(1+ρ) + s).

The clause "with ψ∘L⁻¹ a positive multiple of a δ-good φ_u" is satisfied by the grid point of §3.8. You may also prove
the bound for that specific grid point.

## 3. Established results

### 3.1 The end-to-end procedure and its step bound [proved]

**The procedure YesN(B):**
* Split B into connected components. Mutation-acyclicity is the conjunction over components.
* A connected component is accepted if it is empty, or if a separate polynomial finite/affine-type decider accepts it.
* Otherwise (wild case) it is accepted iff, for some σ in a computable candidate list that meets O⁺ whenever B is
  mutation-acyclic of wild type, some grid ψ, a halted run of the batched descent (§3.2) from the start basis
  (±e_a, signed so ψ > 0) uses at most N counted steps and ends at a basis passing a certificate check.

**Theorems.**
* **Correctness:** YesN(B) ⟺ B is mutation-acyclic, for every skew-symmetric B.
* **Soundness:** uses only the certificate check, so it holds for any N.
* **Completeness:** for B mutation-acyclic, connected, of wild type, there are σ ∈ O⁺ and a grid ψ such that every
  descent run from the start basis makes ≤ 3·10⁷·n⁵·(X̂+1) counted steps and every halted run certifies. Here X̂ is
  any number with X(U,ψ) ≤ X̂ that is used to set the bin reference h_min = Σ_a|ψ(e_a)|/(n·2^{X̂}).
* With X̂ = log₂(n·BnC) ≤ 103(n+1)⁵(s+1) (§3.9), this gives N = O(n¹⁰·s).

**Normalization note.** The proved procedure, and the caps of §3.9, use the unbalanced rows λ₋ = adj(ρ⁻¹I − c) rows.
Correctness and the step bound in terms of X do not depend on the normalization. Using Theorem X means switching the
procedure's grid to the balanced normalization of §1. Its λ± have the same integer coefficients, hence the same bit
heights, and §3.8's good grid point exists for any normalization.

**Consequence of Theorem X:** take X̂ = C·n·(n·(½log₂n + s) + s) + log₂ n, using log₂(1+ρ) ≤ n·(½log₂n + s) (§3.10).
This is valid because max_a|ψ(e_a)|/2^X ≥ Σ_a|ψ(e_a)|/(n·2^{X̂}), and it gives N = O(n⁷·(s + log n)).

### 3.2 The descent and its n⁵ bound [proved]

**States.** Bases (γ_1, …, γ_n) of ℤⁿ consisting of roots with positive ψ-height (in the acyclic seed's coordinates:
real roots in the φ-positive system whose reflections generate W).

**The strategy.**
* Height bins B_i = ⌊log₂(h(γ_i)/h_min)⌋, processed from low to high.
* Each root of the current bin is folded over the obtuse set of lower-bin roots by *batched witnessed folding*: each
  round fires every currently positive pivot; if the fired set stays PSD, the set grows; otherwise there is a reset.
* Finite components fire one root at a time; affine components fire as a single closed-form macro.
* Blocked pairs and positive within-bin pairs get Euclidean macro-moves: a pair with pairing 2 is compressed in
  closed form; otherwise y ↦ ±(y − p·x).
* The epoch restarts whenever a bin drops.

**Theorem N (n⁵).** In the descent setting (a skew B, a functional φ in the open Tits cone, i.e. generic with finite
inversion set, and 0 < h_min ≤ φ on all φ-positive real roots), from any valid start state with heights ≤ H₀:
* every run makes at most 3·10⁷·n⁵·(log₂(H₀/h_min) + 1) counted steps;
* some run halts, and it halts exactly at the simple system Π_φ.

The strategy compares bins only with each other and detects bin drops. So the count depends on height *ratios*, and
with potentials measured relative to their final values it holds with X = log₂(H₀/min φ(Π_φ)).

### 3.3 Frames, transport, sign-stable seeds [proved]

Let B be mutation-acyclic, connected, of wild type, and σ ∈ O⁺. Then there are an upper-labelled, connected, wild
acyclic B⁰ in the class and L ∈ GL_n(ℤ) (the c-vector matrix of a seed, in its noncrossing order) with:
* **Transport.** LᵀU₀L = U, with U₀ = U(B⁰, id). The columns of L are real roots of B⁰, and their reflections
  generate W. L c L⁻¹ = Φ, the Coxeter matrix of B⁰, and L maps Δ_U bijectively onto the real roots Δ₀ of B⁰.
* **Sign stability.** StOk(U, sgn(ℓ⁺∘L)), where ℓ⁺ = χ₀(y⁻, ·), χ₀(x,y) = xᵀU₀y, and y^± are Ringel's positive
  eigenvectors.
* **The two Perron coefficients.** For nonzero left eigenvectors λ± of c, λ±∘L⁻¹ = κ±·ℓ^± with κ± ≠ 0, where
  ℓ⁻ = χ₀(y⁺, ·).
  * κ₊κ₋·χ₀(y⁺,y⁻) = λ₊U⁻¹λ₋ᵀ, and χ₀(y⁺,y⁻) = −ρ·ℓ⁺(y⁺) < 0.
  * Hence J := ψU⁻¹ψᵀ > 0 ⟺ κ₊κ₋ < 0 ⟺ ψ∘L⁻¹ = κ·φ_u with u > 0.
* **Two-test criterion.** B is mutation-acyclic of wild type ⟺ for some σ, the λ₊ sign test holds and U = LᵀVL for
  some acyclic V and L with real-root columns.

### 3.4 Slice chambers [proved]

Put p = −ℓ⁺, q = −ℓ⁻, φ_u = u·q − p for u > 0, θ_i = y⁻_i/y⁺_i, P_i = U₀^{−T}e_i (projective classes), and
t_{j,i} = ρ^{2j−2}θ_i. For u ∉ {t_{j,i}}:
* κ_i := min{j : t_{j,i} > u} is admissible: κ_l − κ_k ∈ {−1, 0} for each arrow k → l.
* There is a basis Γ = Γ^κ, obtained from the standard basis by sink/source rotations and reorderings. It is
  exceptional of the type of an acyclic quiver Q_κ (B⁰ with the arrows k → l having κ_l = κ_k − 1 reversed), and its
  projective classes are Φ^{κ_i−1}P_i.
* φ_u(γ) > 0 on Γ, and the φ_u-positive real roots are exactly the nonzero nonnegative combinations of Γ that are
  roots. Moreover θ_Γ(Δ₀) = Δ(Q_κ).
* **Rotation lemma.** If Γ is exceptional of type Q with projective classes π_a, then (−γ_n, s_{γ_n}γ_1, …,
  s_{γ_n}γ_{n−1}) is exceptional of type μ_n(Q), with projective classes (Φ⁻¹π_n, π_1, …, π_{n−1}).
* **Positivity on a section.** With Γ as above, ordered so that t(π_a) < t(π_b) along arrows: if
  t(π_a) < u < t(Φπ_a) for all a, then φ_u(γ_a) > 0. The proof uses γ_a = π_a − Σ_b N^Q_ab π_b and
  γ_a = ι_a − Σ_b N^Q_ba ι_b, with ι_a = −Φπ_a.
* **Consequently:** if ψ∘L⁻¹ = κ·φ_u with κ > 0, then ψ is admissible and Π_ψ = L⁻¹Γ, with ψ(L⁻¹γ) = κ·φ_u(γ).
  So X(U,ψ) = log₂( max_a |φ_u(L e_a)| / min_k φ_u(γ_k) ).

### 3.5 Perron facts [proved]

* p(Φx) = ρ·p(x) and q(Φx) = ρ⁻¹·q(x); p(Φ^jP_i) = ρ^{j−1}y⁻_i and q(Φ^jP_i) = ρ^{1−j}y⁺_i.
* **Arrow inequality.** θ_k < θ_l < ρ²θ_k for each arrow k → l of B⁰.
* ℓ⁺(y⁺) > 0, and ℓ^± ≠ 0 on every real root.
* **Classification by signs:** on positive real roots, p > 0 < q for preprojective classes, p < 0 < q for regular
  classes, and p < 0, q < 0 for preinjective classes.
* **Inversion sets:** for β ∈ Δ₀⁺, Φβ < 0 iff β = P_m, and Φ⁻¹β < 0 iff β = U₀⁻¹e_m.
* **Sign stability:** if x ∈ Δ₀ has sign ε and ε·p(x) < 0, then Φx has sign ε.
* **Perron limits:** ρ^{−m}Φ^m x → (ℓ⁺(x)/ℓ⁺(y⁺))·y⁺, and similarly for Φ⁻¹ with y⁻.

### 3.6 Frames modulo shift and an explicit height bound [proved]

A *frame* of (U, Q) is L with LᵀU(Q)L = U and real-root columns; Φ^jL is again a frame. For a frame, ℓ⁺∘L = a·λ₊
and ℓ⁻∘L = b·λ₋ with ab = κ_Q := χ_Q(y⁺,y⁻)/(λ₊U⁻¹λ₋ᵀ), independent of L. Call a frame *normalized* if
ρ⁻¹ < Σ_k|ℓ⁺(Le_k)| ≤ 1; every frame has exactly one normalized shift. Normalized frames satisfy
|φ_u(Le_k)| ≤ 1 + u·ρ·|κ_Q|·‖λ₊‖₁·|λ₋(e_k)|.

### 3.7 Roots of bounded height [proved]

With Γ as in §3.4 and h = min_a φ_u(γ_a) > 0, every real root is ±Σ_a z_aγ_a with z ∈ ℕⁿ ∖ {0}, and
|φ_u(x)| ≥ h·Σ_a z_a. In particular |φ_u| ≥ h on Δ₀.

### 3.8 A good grid point [proved]

With t = ρ^{1/(2n+1)}, the grid values u_j = A/t^{2j} (j = 0, …, 2n) step through one wall period ρ² in equal
logarithmic steps. Some j makes u_j *δ-good*: |log u_j − log t_{m,i}| ≥ δ := log ρ/(2(2n+1)) for all m and i. For
σ ∈ O⁺, a grid ψ realizes ψ∘L⁻¹ = κ·φ_u with κ > 0 and u δ-good.

### 3.9 The current caps: X ≤ 103(n+1)⁵(s+1) [proved]

* **Ratio inequality.** For real a, b ≠ 0, u > 0, E > 0:
  |a − u·b| ≤ √u·√E·√(|ab|/E)·(r^{−1/2} + r^{1/2}), with r = u·|b|/|a|.
  Applied with a = ℓ⁺(x), b = ℓ⁻(x), E = ℓ⁺(y⁺), this bounds |φ_u(x)|.
* **The invariant K.** K(x) = |ℓ⁺(x)ℓ⁻(x)|/ℓ⁺(y⁺) is transported exactly: K(L e_a) = K_U(e_a), computed with U's
  eigenvectors. It is bounded: |λ(a)·(y·U)(b)|/|λ·y| ≤ Kc(n,β) for the left/right ρ-eigenvectors of c, with
  Kc ≤ KcN = n(1+β)·cCN·(1 + n·cCN)^{n−1}.
* **Here** cBN = n(1+β)ⁿ + (1+β)ⁿ + 1 and cCN = n!·cBNⁿ.
* **r in input terms:** r_a = |λ₋(e_a)|/(s²|λ₊(e_a)|). With Θ = n(1+β)ⁿ (a bound for ρ), adjugate entries satisfy
  |λ±(e_a)| ≤ X₁ := (n−1)!·(2Θ)^{n−1}, and nonzero entries are ≥ X₁^{1−n} (Liouville). (An earlier version of this
  prompt misstated X₁ as n(1+β)ⁿ.)
* **Lower bounds** on min_k φ_u(γ_k) use the δ-goodness margin through KgInvN = (1 + n(1+β)·cCN)^{n−1}·(n·cCN).
* **The closed form:**
  BnC = (KcN+1)·(LamN²·cCNⁿ + cCNⁿ + 2)·(2(2n+1)·LamN·(LamN+1)^{n−1})·(KgInvN(n, wT(n, wT(n,β))) + 1),
  with LamN = n(1+β)ⁿ and wT(n,β) = n + n(1+β)ⁿ. So max_a|ψ(e_a)| ≤ n·BnC·min_k ψ(γ_k), i.e.
  X ≤ log₂(n·BnC) ≤ 103(n+1)⁵(s+1).

### 3.10 Other bounds [proved]

* **CAP.** In the descent from the start basis at σ ∈ O⁺ (adjugate beacon, s² = 2^{1/(n+1)}), every vector has integer
  entries of absolute value ≤ (n(1+β))^{⌈c(n)⌉}, with c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4.
* **Trace bound.** The target B⁰ (any upper-labelled acyclic quiver with a frame to U) satisfies
  Σ_{i<j} (b⁰_ij)² ≤ n + tr c.
* **Dominance.** If x, y are positive roots with h(y) > h(x) and ⟨x,y⟩ = p ≥ 2, then y ≥ μ_p·x in target
  coordinates, with μ_p = (p + √(p²−4))/2. Every descent step leaves target coordinates nonincreasing.
* **Root count.** A positive definite symmetric generalized Cartan matrix of rank r has ≤ 4r² positive roots.
* **Spectral radius [proof given].** log₂(1+ρ) ≤ n·(½log₂n + s).
  * Proof. det(xI − c) = det(U⁻¹)·det(xU + Uᵀ) = det(xU + Uᵀ) is monic with integer coefficients, so ρ ≤ M(p) ≤
    max_{|x|=1}|p(x)| (Mahler measure, Jensen).
  * For |x| = 1, row i of xU + Uᵀ has diagonal entry x + 1 and off-diagonal entries of modulus |b_ij| ≤ β. By Hadamard,
    ρ ≤ a^{n/2} with a = 4 + (n−1)β².
  * Since n(1+β)² − a = n − 4 + 2nβ + β² ≥ 1 and n/2 ≥ 1, we get 1 + ρ ≤ (a+1)^{n/2} ≤ (n(1+β)²)^{n/2}. As
    1 + β ≤ 2^s, this gives log₂(1+ρ) ≤ n·(½log₂n + s).

### 3.11 Two further tools [proof given]

* **Polynomial global imaginary witness.** Let G be a connected, not positive semidefinite, symmetric generalized
  Cartan matrix of rank r. There is an integer vector b with 1 ≤ b_i ≤ 231r² and (Gb)_i ≤ −1 for every i.
  * Proof. Take a connected pattern K with weights v as in the pattern lemma (|K| ≤ 10, 1 ≤ v_i ≤ 231,
    (G_K v)_j ≤ −1 on K).
  * For each vertex u, pick a shortest path K ∋ i₀, i₁, …, i_d = u. Put b^{(u)} = (d+1)²·v on K, (d−j+1)² at i_j,
    and 0 elsewhere. Interior path vertices pair to ≤ 2m² − (m+1)² − (m−1)² = −2, the endpoint to ≤ 2 − 4 = −2,
    pattern vertices to ≤ −(d+1)², and vertices outside the support to ≤ 0.
  * The entrywise maximum b of the b^{(u)} again satisfies Gb ≤ −1, since at each i a maximizing b^{(u)} dominates.
  * **Consequence:** for an obtuse set S of roots in P whose Gram matrix is connected and not PSD, z = Σ b_i σ_i lies in
    the imaginary cone. So φ(s_y z) > 0 for every real root y, i.e. ⟨y,z⟩·h(y) < h(z) ≤ 231r²·Σ_i h(σ_i).
* **Per-arrow Perron ratios.** With a = y⁺ and c = y⁻ (positive), the eigen-equations read
  (1+ρ)a_k = Σ_j N⁰_jk a_j + ρ·Σ_j N⁰_kj a_j and (1+ρ⁻¹)c_k = Σ_j N⁰_jk c_j + ρ⁻¹·Σ_j N⁰_kj c_j.
  For an arrow k → l (N⁰_kl ≥ 1) they give a_l ≤ 2a_k, a_k ≤ (1+ρ)a_l, c_k ≤ 2c_l and c_l ≤ (1+ρ)c_k.
  * Chaining along a spanning tree gives log₂(y^±_max/y^±_min) ≤ (n−1)·log₂(1+ρ), independently of β.
  * This order is attained by X itself (§4: core with a tail), so the term n·log₂(1+ρ) in Theorem X cannot be
    removed. ρ is not polynomial in (n, β): on complete acyclic quivers with all multiplicities β, log ρ = Θ(n·s).

## 4. Data [data]

All data use exact or adaptive-precision arithmetic, at O⁺, with the grid point closest to s² = 2^{1/(n+1)}, the
balanced normalization of §1, and J > 0. X was measured at the end of a descent reaching Π_ψ.

| family | runs | n | s range | max X/s | mean X/s |
|---|---|---|---|---|---|
| deep random mutations of random connected wild acyclic quivers (multiplicities 1–3) | 6,832 | 3–8 | 2–275 | 1.69 | 0.70 |
| deep mutations of paths (multiplicities 1–3) | 390 | 6, 8, 10, 12 | 16–257 | 1.17, 1.54, 1.89, 2.23 | 0.75–0.92 |
| U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]], k = 2^j | 6 | 3 | 5–101 | 1.42 | X ≈ s + 2 |
| complete acyclic seeds, multiplicities in [β/2, β] with β = 4 to 256, then 3 mutations | 60 | 4–8 | 6–40 | 1.42 | X/s ≈ 1.1 |

These random families contain no long tails hanging off a vertex of large spectral weight. Such tails dominate X:

| family (balanced grid; X measured after descent) | n | log₂ρ | X |
|---|---|---|---|
| complete core of size k = 3, multiplicities 16, alternating tail of length L = 4, 8 (multiplicity 1) | 7, 11 | 12.2 | 24.5, 49.0 |
| same, k = 4, L = 6 / k = 4 with multiplicities 4, L = 8 | 10 / 12 | 16.3 / 9.2 | 49.1 / 37.2 |
| same, k = 6, L = 4 | 10 | 24.5 | 49.1 |
| U_k (k = 2⁴, 2¹⁰) with an alternating tail of length L = 0, 2, 4, 6 at the first vertex | 3–9 | 2.5–2.7 | s + 2 + ≈ ½·L·log₂ρ |
| star with m leaves plus a path of length 2m at its center, bipartite orientation, β = 1 (m = 9, 12, 16) | 28, 37, 49 | 3.0, 3.5, 3.9 | ≥ 27.2, 41.7, 62.6 |

* **Each tail vertex adds ½·log₂ρ to X.** For the cores, X rises by 6.1, 8.2, 12.3 per tail vertex at k = 3, 4, 6, and
  log₂ρ ≈ 4.1·k at multiplicity 16. With k = L = n/2 this gives X ≈ n²·s/8.
* **U_k has constant ρ** (log₂ρ = 2.54 for every k) **but X ≈ s + 2.** So a term in s is needed besides n·log₂ρ.
* **Random check of the target shape.** 327 random connected quivers with heavy multiplicities (n = 4–8, β up to 256,
  half of them mutated twice) give max X/(n·log₂(1+ρ)) = 0.90.
* **X is decided by the start vectors.** Let X_start = log₂(max_a|ψ(e_a)| / min_a|ψ(e_a)|) ≤ X. In every run above,
  X − X_start ≤ 4.

* **Huge ρ alone does not make X large.** On complete acyclic quivers with all multiplicities β, ρ ≈ β^{n−1} (for
  example ρ ≈ 1.1·10²³ at n = 10, β = 200), yet X ≈ 1.1·s. The bound n·log₂(1+ρ) is attained only with long tails.

## 5. Barriers and dead ends

* **Liouville is too weak.** Separation bounds for individual adjugate entries are the source of the n⁵ in §3.9. A
  proof must control heights of Π_ψ relative to the start vectors more directly. Promising handles:
  * the explicit structure of Γ^κ (§3.4: projective classes Φ^{κ_i−1}P_i, the rotation lemma);
  * the Perron slopes t_{j,i} and the arrow inequality;
  * the frame-invariant K;
  * the normalized-frame bound of §3.6.
* **Normalization matters.** Rescaling λ₋ against λ₊ by 2^{−h} moves u, and hence the target slice, about h/(2·log₂ρ)
  wall periods along the axis, which changes X by up to a multiple of h. The grid (s_j ∈ [1, ρ], balanced rows) is
  part of the statement, and a proof must use it.
* **u near a wall.** As u → t_{m,i}, some γ ∈ Γ has φ_u(γ) → 0, so X → ∞. δ-goodness (§3.8) is essential.
* **The bound C·n·(s+1) is false: X can be Ω(n·log n) at β = 1.**
  * The quiver: a center v₀ with m leaves, plus a path v₀ − v₁ − ⋯ − v_{2m}. Orient every edge from even to odd distance,
    and order the even vertices E before the odd ones O. This lies in O⁺, with n = 3m + 1 and s = 1.
  * With A the adjacency matrix, λ = q + q⁻¹ its top eigenvalue and z > 0 its Perron vector: ρ = q², and the left
    ρ^{±1}-eigenvectors are (√t·z_Eᵀ, −t·z_Oᵀ) for t = ρ^{±1}. So every grid ψ restricts on E to a multiple of z_Eᵀ,
    whatever the coefficients.
  * Hence X ≥ log₂(z_{v₀}/z_{v_{2m}}) ≥ 2m·log₂(λ − 1), with λ > √m.
* **Tails make X ≈ ½·L·log₂ρ (data, §4).** A complete core of size k with multiplicities β, plus an alternating tail of
  length L, has log₂ρ = Θ(k·s) and X ≈ ½·L·log₂ρ. So X ≈ n²·s/8 occurs, and the term n·log₂(1+ρ) is needed.
* **A term in s is needed.** U_k has constant ρ and X ≈ s + 2 (§4).
* **The unbalanced normalization fails.** With λ₋^{(r)} = row r of adj(ρ⁻¹I − c) (no factor ρ^{n−1}), Theorem X is
  false. Take the complete upper-labelled acyclic quiver with all multiplicities 2, n ≥ 8, and the identity order,
  which lies in O⁺. Then ρ > 2ⁿ, and with F the coordinate reversal, adj(ρ⁻¹I − c) = −ρ^{2−n}·F·adj(ρI − c)·F. So
  ‖λ₋‖/‖λ₊‖ < ρ^{3−n}, which the multipliers s_j ∈ [1, ρ] cannot compensate. The root c^{−m}e_1 with m = ⌊(n−3)/2⌋ then
  forces X ≥ m·log₂ρ − 2 ≈ n²/2, while s = 2. With the balanced normalization of §1, the same quiver has
  ‖λ₋‖/‖λ₊‖ ≈ 3 and X ≈ 5.6 (n = 8) or 6.0 (n = 10).
* **Perron ratios bound the target-seed eigenvectors, not ψ on the start vectors.** The per-arrow ratios (§3.11) give
  (n−1)·log₂(1+ρ) for y^± in the coordinates of the acyclic target B⁰. X is measured on the start vectors e_a and on
  Π_ψ, where ψ mixes λ₊ and λ₋ with signs and can cancel. The δ-good slice (§3.4), the frame-invariant K (§3.9) and
  the global witness (§3.11) are the natural tools for controlling that cancellation.
* **Frames do not enter X.** X(U,ψ) is intrinsic to (U,ψ): Coxeter shifts of the frame are absorbed into κ and u.
  Bounds that track c-vector sizes (exponential in the shift) or CAP-type entry bounds (n⁶) are the wrong route.

## 6. What to report

A complete proof of Theorem X, with the constant C explicit. Say exactly which results of §3 you use, and where.
