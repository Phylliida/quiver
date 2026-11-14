# Completeness and termination without representation theory (modulo Speyer–Thomas)

Status (2026-11-14): written in one session. Not refereed. Every new statement was checked numerically (scripts in this directory). Section and lemma names refer to `writeup/acyclicity.tex`.

**What this replaces.** The writeup proves completeness of the axis walk (Theorem B′) and the computable halting bound (Theorem D) using:
- Theorem M, proved in the derived category;
- the slice-heart description (Proposition slice);
- the classification of real roots (H4, Kac);
- de la Peña–Takane, through Lemma perron(c),(e).

Below, all of these are replaced by elementary arguments. The new core is an inequality between the two Perron vectors of Φ, proved by a flow argument.

**Inputs that remain** (none of them is new representation theory):
- (ST) Speyer–Thomas, as used in the writeup: c-vectors are real roots, the key fact (Proposition seedorder(a)), the sign test (seedorder(b)), and Theorem ST. Also the Nakanishi–Zelevinsky formula.
- (H5) For connected wild acyclic Q, Φ has a simple, strictly dominant eigenvalue ρ > 1, with positive eigenvectors y^± for ρ^{±1}. This is Ringel's grip argument together with Perron–Frobenius, and it is formalized in Lean without representation theory.
- Coxeter-group combinatorics:
  - the Tits cone lemma (Lemma tits);
  - Dyer–Deodhar (Theorem dyer);
  - Hurwitz transitivity for reflection factorizations of Coxeter elements (Baumeister–Dyer–Stump–Wegener), used only for Proposition seedorder(c).

## 1. Notation

- Q is connected and acyclic, with b_{kl} arrows k→l. Write N for the strictly upper triangular arrow matrix, U = I − N, χ(x,y) = xᵀUy, and Φ = −U⁻¹Uᵀ.
- Q is wild: (H5) holds. Put a = y⁺ > 0 (Φa = ρa) and c = y⁻ > 0 (Φc = ρ⁻¹c).
- Let A = ρN + Nᵀ. The eigen-equations are equivalent to
  - (E⁺) A a = (ρ+1) a,  i.e. (ρ+1)a_k = ρ Σ_{k→l} b a_l + Σ_{i→k} b a_i,
  - (E⁻) Aᵀc = (ρ+1) c,  i.e. (ρ+1)c_k = Σ_{k→l} b c_l + ρ Σ_{i→k} b c_i.
- Put r = c/a (entrywise), L = ½ log ρ (so ρ+1 = 2√ρ cosh L), and, for an arrow e = k→l, δ_e = log_ρ(r_l/r_k) − 1.
- Perron functionals: p(x) = −χ(c,x) and q(x) = −χ(a,x), with φ_u = u q − p (the Coxeter axis).
- Projective vectors p_i = U^{−T}e_i, characterized by χ(p_i, z) = z_i. Injective vectors ι_i = U⁻¹e_i, and Φp_i = −ι_i.
- Linear algebra identities:
  - χ(Φx,Φy) = χ(x,y) and χ(x,y) = −χ(y,Φx);
  - p∘Φ = ρp and q∘Φ = ρ⁻¹q;
  - p(p_i) = ρ⁻¹c_i and q(p_i) = ρa_i, so u(p_i) := p(p_i)/q(p_i) = ρ⁻²r_i.

## 2. The arrow inequality

**Theorem 1.** Suppose every arrow multiplicity is ≥ 1 (real multiplicities are allowed; (H5) is assumed). Then for every arrow k→l,

  r_k < r_l < ρ² r_k,  equivalently |δ_e| < 1.

*Proof.*
- **Flows.** For A_{kl} > 0 put f(k,l) = c_k A_{kl} a_l. By (E⁺) and (E⁻):
  - Out(k) = Σ_l f(k,l) = c_k (Aa)_k = (ρ+1) a_k c_k;
  - In(k) = Σ_l f(l,k) = a_k (Aᵀc)_k = (ρ+1) a_k c_k.
  
  For an arrow e = k→l with weight b, write F_e = f(k,l) = ρ b c_k a_l and G_e = f(l,k) = b a_k c_l. With w_k = √(a_k c_k):
  - F_e = √ρ b w_k w_l e^{−Lδ_e} and G_e = √ρ b w_k w_l e^{+Lδ_e};
  - at either endpoint, (inflow along e)/(outflow along e) = e^{±2Lδ_e}.
- **Setup.** Let D = max_e |δ_e|. If D = 0 there is nothing to prove. Otherwise pick e₀ = i→j with |δ_{e₀}| = D, and let b₀ ≥ 1 be its multiplicity. Assume δ_{e₀} = D, so G₀ > F₀. The case −D is the same argument with F and G interchanged, and with inflow and outflow interchanged.
- **At i.** In(i) = G₀ + X and Out(i) = F₀ + Y, where X and Y are the inflow and outflow along the other edges at i.
  - Since |δ_e| ≤ D for every edge, X ≥ e^{−2LD} Y.
  - Conservation gives Y − X = G₀ − F₀.
  - Hence X ≥ (G₀ − F₀)/(e^{2LD} − 1) = √ρ b₀ w_i w_j e^{−LD}.
  - So (ρ+1) w_i² = In(i) ≥ 2√ρ b₀ w_i w_j cosh(LD).
- **At j.** Out(j) = G₀ + X' and In(j) = F₀ + Y'. As at i, X' ≥ e^{−2LD} Y' and Y' − X' = G₀ − F₀. So (ρ+1) w_j² = Out(j) ≥ 2√ρ b₀ w_i w_j cosh(LD).
- **Conclusion.** Multiplying the two bounds gives ρ+1 ≥ 2√ρ b₀ cosh(LD), that is, cosh L ≥ b₀ cosh(LD) ≥ cosh(LD). Hence D ≤ 1.
- **Equality.** If D = 1, every inequality above is an equality.
  - So b₀ = 1 and w_i = w_j.
  - Also X = e^{−2L} Y, so every other edge at i (and at j) also has |δ| = 1, and the argument applies to it.
  - By connectivity, every edge has b = 1, |δ| = 1, and w is constant.
  - Then In(k) + Out(k) = deg(k) · 2√ρ w² cosh L must equal 2(ρ+1)w² = 4√ρ w² cosh L, so every vertex has degree 2. Thus Q is a cycle with single arrows.
  - For such a cycle the symmetric form ½Σ(x_k − x_{k+1})² is positive semidefinite. An eigenvector of Φ with eigenvalue ρ ≠ ±1 is isotropic, hence lies in the radical, hence is fixed by Φ. This contradicts ρ > 1. ∎

**Remarks on Theorem 1.**
- The hypothesis b ≥ 1 enters only in the last step, and it is sharp: with real weights < 1 the inequality fails often (`test_real.py`).
- The bounds are approached, for example by a weak arrow parallel to a long heavy path (`tight.py`).
- At t ≠ ρ the analogous inequality for M(t) = tN + Nᵀ is false (`test_sym.py`), so the Coxeter equation λ = ρ + 1 is essential.
- Numerically: 16k random integer quivers and 12k real-weight quivers showed no violations. The two inequalities in the proof were checked on 2304 more (`test_slice.py`).

**Corollary 1.1** (replaces Lemma perron(c)). χ(c,a) = ℓ⁺(y⁺) > 0.

*Proof.* Summing flows, (ρ+1)cᵀa = Σ_e (F_e + G_e), with Σ_e F_e = ρ cᵀNa and Σ_e G_e = cᵀNᵀa. Hence χ(c,a) = cᵀa − cᵀNa = (Σ G_e − Σ F_e/ρ)/(ρ+1). This is positive because F_e < ρ G_e, which is the statement δ_e > −1. ∎

## 3. The transjective translation quiver and sections

- T is the set of vertices (m,i) ∈ Z × Q₀, identified with the vectors Φ^{−m}p_i. For each arrow i→j of Q there are b_{ij} arrows (m,j)→(m,i) and (m,i)→(m+1,j).
- Put u(m,i) = u(Φ^{−m}p_i) = ρ^{−2m}u(p_i). Since p, q > 0 on p_i and p∘Φ = ρp, q∘Φ = ρ⁻¹q, we have p, q > 0 on all of T.

**Corollary 1.2** (Theorem M for arrows). u strictly decreases along every arrow of T.

*Proof.* The ratios are u(m,i)/u(m,j) = r_i/r_j < 1 and u(m+1,j)/u(m,i) = ρ⁻² r_j/r_i < 1, both by Theorem 1. ∎

**Lemma 3.1** (mesh identity). p_i + Φ⁻¹p_i = Σ_{k→i} b p_k + Σ_{i→j} b Φ⁻¹p_j.

*Proof.* Apply Uᵀ, using UᵀΦ⁻¹ = −U. The identity becomes U(p_i − Σ_{i→j} b p_j) = e_i − Σ_{k→i} b e_k. Now p_i − Σ_{i→j} b p_j = e_i, because Uᵀ of both sides is e_i − Σ_{i→j} b e_j. And Ue_i = e_i − Σ_{k→i} b e_k. ∎

**Sections and reflected quivers.**
- A section is a choice x_k = Φ^{−m_k}p_k (k ∈ Q₀) with m_l − m_k ∈ {0,1} for every arrow k→l.
- Q_Σ has an arrow k→l whenever T has an arrow x_l → x_k. The projective section has Q_{Σ₀} = Q.
- Let Γ_Σ = (γ_1, …, γ_n) be the χ-dual basis, defined by χ(x_k, γ_l) = δ_{kl}.

**Lemma 3.2** (reflections on the root level). For every section Σ:
- (a) Γ_Σ = wΓ₀ for some w ∈ W, where Γ₀ = (e_k). So the γ_k are real roots, and they are the simple system of the chamber wC₀.
- (b) The Gram matrix (χ(γ_k, γ_l)) is the Euler matrix of the acyclic quiver Q_Σ.
- (c) γ_k = x_k − Σ_{k→l ∈ Q_Σ} b x_l = −Φx_k + Σ_{i→k ∈ Q_Σ} b Φx_i.

*Proof.*
- **Base case.** For Σ₀ these are the definitions, together with ι = −Φp.
- **Reachability.** Every section is reached from Σ₀ by moving one x_k at a time to Φ^{∓1}x_k. The move to Φ⁻¹x_k is allowed exactly when every T-arrow between x_k and Σ leaves x_k, so k is a sink of Q_Σ. This is the "Reachability" paragraph after Proposition slice, and it is purely combinatorial.
- **Inductive step.** At such a move, the successors of x_k are exactly the x_l, so Lemma 3.1 (shifted by Φ^{−m}) gives Φ⁻¹x_k = Σ_l b_{kl} x_l − x_k.
  - The new dual basis is γ'_k = −γ_k, γ'_l = γ_l + b_{kl}γ_k for neighbours l, and γ'_l = γ_l otherwise. This is a direct check of χ(x'_a, γ'_b) = δ_{ab}.
  - By (b) for Σ, ⟨γ_k, γ_l⟩ = −b_{kl}. So Γ' = s_{γ_k}Γ_Σ, which gives (a).
  - The Gram matrix changes as for a BGP reflection at the sink k: only the arrows at k reverse. A four-line computation (in the notes) gives (b) for Σ'.
- **(c).** In Γ_Σ coordinates the Euler form is the Euler matrix of Q_Σ and the x_k are its χ-dual vectors. Φ is intrinsic, so (c) is the base-case identity for Q_Σ. ∎

**Lemma 3.3** (writeup, Lemma section; purely combinatorial). Let S ⊆ T be closed under successors, and suppose it meets every τ-orbit in a nonempty proper tail. Then S = {Φ^{−r}x_k : r ≥ 0} for a section Σ.

## 4. Axis chambers are slice chambers

**Theorem 2** (replaces Corollary slicechamber, Lemma axis(b), and the use of H4). Let u > 0 with u ∉ u(T). Let x_k be the first element of the k-th orbit with u(x_k) < u. Then:
- Σ_u = {x_k} is a section;
- φ_u > 0 on Γ_{Σ_u};
- so φ_u lies in the open chamber with simple system Γ_{Σ_u}, whose Euler Gram matrix is that of the acyclic quiver Q_{Σ_u}.

*Proof.*
- S = {X ∈ T : u(X) < u} is closed under successors by Corollary 1.2, so Lemma 3.3 makes Σ_u a section.
- For each k, f_k(t) := φ_t(γ_k) is affine in t. Put A_k = u(x_k) and B_k = u(Φx_k) = ρ²A_k.
- By the first expression in Lemma 3.2(c), f_k(A_k) = Σ_{k→l ∈ Q_Σ} b q(x_l)(u(x_l) − A_k) ≥ 0. Each term is positive, because an arrow k→l of Q_Σ is a T-arrow x_l → x_k, so u(x_l) > u(x_k).
- By the second expression, f_k(B_k) = Σ_{i→k ∈ Q_Σ} b q(Φx_i)(B_k − u(Φx_i)) ≥ 0, again termwise positive.
- Not both sums are empty, so f_k > 0 on (A_k, B_k).
- Finally x_k ∈ S and Φx_k ∉ S give A_k < u < B_k. ∎

**Corollary 2.1** (genericity). For u ∉ u(T), φ_u(β) ≠ 0 for every real root β, and Inv(φ_u) is finite. So Lemma tits and Theorem dyer apply. In particular, δ-good values of u are generic.

**Corollary 2.2** (coinciding walls; replaces Corollary intermediate, which used the Hom version of Theorem M). Let u* ∈ u(T), and let E = {X ∈ T : u(X) = u*}; E has at most one element per orbit.
- For each J ⊆ E, the set {u(X) < u*} ∪ J is closed under successors (no arrow joins two elements of E), so it defines a section Σ_J.
- Removing one j ∈ J is a sink move, so the chambers of Σ_J and Σ_{J∖j} differ by the reflection in ±[x_j] (Lemma 3.2).
- Hence the walk crosses coinciding walls one at a time, through slice chambers.

**Corollary 2.3** (replaces Lemma perron(e) wherever it is used). p(β) ≠ 0 and q(β) ≠ 0 for every real root β.

*Proof.* Fix u ∉ u(T). By Theorem 2, every real root is ± a nonnegative integer combination of Γ_{Σ_u}, so |φ_u(β')| ≥ h := min_k φ_u(γ_k) > 0 for every real root β'.
- If q(β) = 0, then Φ^{−m}β is a real root with φ_u(Φ^{−m}β) = −ρ^{−m}p(β) → 0 as m → ∞, a contradiction.
- If p(β) = 0, then φ_u(Φ^mβ) = uρ^{−m}q(β) → 0, a contradiction. ∎

**Corollary 2.4** (the dichotomy behind Lemma heights). Let π be a simple root of the chamber of a generic φ_u. Then either:
- p(π)q(π) > 0 and u(π) ∈ u(T), because φ_{u(π)}(π) = 0 forces u(π) to be non-generic; or
- q(π) > 0 > p(π).

## 5. Assembling completeness and termination

| Writeup step | Old input | New justification |
|---|---|---|
| Proposition seedorder(a),(b) | Speyer–Thomas | unchanged (ST) |
| Proposition seedorder(c): the s_{w_a} generate W | braid-group transitivity on exceptional sequences | ST condition (3) plus Hurwitz transitivity (BDSW) |
| Lemma transport(a): κ₊κ₋ < 0 | Lemma perron(c) | Corollary 1.1 |
| Lemma nostuck, Proposition descent | Lemma axis, Corollary slicechamber | Corollary 2.1, Theorem 2, Tits, Dyer |
| Theorem B′ (axis walk), "derived equivalence preserves χ, Φ, T, eigenlines" | Proposition slice | Lemma 3.2: the change of basis Γ_Σ is an isometry of Euler forms; it intertwines the Coxeter maps and sends the x_k to the projectives of Q_Σ, so p and q go to positive multiples of those of Q_Σ |
| walk through coinciding walls | Hom version of Theorem M | Corollary 2.2 |
| Lemma gstar, goods, δ-good ⇒ generic | Lemma axis(b) | Corollary 2.1 |
| Lemma heights | classification of simple roots | Corollary 2.4 (and the same computation) |
| Lemma lower(d): χ'(y'^∓, e_v) ≠ 0 | Lemma perron(e) | Corollary 2.3, applied to Q_Σ |
| bounded algorithm: λ_±(e_k) ≠ 0 at the certifying order | Lemma perron(e) | Corollary 2.3, since λ_± = κ_± ℓ^± on c-vectors, which are real roots |
| certificate window | (H5) for Q_Γ | unchanged |
| soundness (Theorem A) | ST + NZ | unchanged |

Other dependencies:
- Sink and source reflections are mutations, so B is mutation-equivalent to every Q_Σ.
- Speyer–Thomas is applied to the cluster pattern with initial quiver Q_Σ, exactly as in the writeup's proof of Theorem B′.
- The remaining lemmas of the explicit-bound section (trace bound, candidates, scale, Liouville, sizes, caps, explicit runtime) are linear algebra and number theory on top of the items above.

**Conclusion.** Three results hold with only ST/NZ, (H5) and Coxeter-group combinatorics as inputs:
- soundness (Theorem A);
- completeness of the axis walk (Theorem B′);
- the bounded algorithm halts with the correct answer within a computable bound (Theorem D).

The Hom version of Theorem M, the derived category, Kac's theorem and de la Peña–Takane are no longer used.

**Not covered here.**
- Completeness of the sign-test algorithm (Theorem B, via the τ-shift lemma) and Selection (Lemma D) still use Fu–Keller cluster categories.
- The polynomial-time results inherit that.

## 6. To check

- Lemma 3.2(b): the inductive Gram computation is summarized, not written out. `test_slice.py` checks (a), (b) and Theorem 2 numerically on 9216 (quiver, u) pairs with no failure.
- The exact statement and hypotheses of the Hurwitz-transitivity theorem should be confirmed against the source (Baumeister–Dyer–Stump–Wegener, Proc. AMS Ser. B, 2014).
- Constants: Corollary 2.4 feeds the same inequalities into Lemma heights, so the explicit bound T(B) should not change. This was not re-derived line by line.
