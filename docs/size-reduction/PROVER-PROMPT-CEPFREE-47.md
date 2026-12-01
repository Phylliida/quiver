# Make the relator-packing reduction explicit, using classical small cancellation instead of Ol'shanskii's theorem

## 0. The task, and what counts as an answer

Section 3 below states one theorem, (★). Prove it **completely**: give explicit words, a finite certificate that can
be checked mechanically, and a full proof that uses only the classical small-cancellation embedding theorem for free
products (Section 2) and elementary combinatorial group theory.

Not wanted:
- any use of Ol'shanskii's congruence-extension or SQ-universality theorems, or any other "choose a free subgroup with
  CEP" step;
- existence proofs that don't produce the words;
- words without a checkable certificate;
- proofs of only one direction of (★), or of special cases (a particular t, a particular presented group, finitely
  many inputs u);
- reports of where an argument stops.

If a step is open, keep working on it.

## 1. Setting

**Matrices.** T = [[1,−2],[0,1]], J = [[0,1],[−1,0]], and G = J T J⁻¹ T⁻¹ = [[1,2],[2,5]] in SL₂(ℤ).
- The group F = ⟨T, G⟩ is free of rank 2.
- θ is the automorphism of F with θ(T) = T⁻¹ and θ(G) = G⁻¹.
- For an integer j, write G_j = T^j G T^{−j}.

**The computational quotient.** For a finite list 𝓗 of words in F (the *helpers*), let N(𝓗) be the normal closure in F
of these elements:
- G²;
- for every g ∈ 𝓗: θ(g)g, [g, G₋₁], [g, G₀] and [g, G₁].

Write E(𝓗) = F / N(𝓗). For background: each helper is realized by one 4-vertex batch of a quiver whose mutation
reachability problem is equivalent to the word problem of E(𝓗). This prompt is only about the group theory.

**The undecidable group.** U = ⟨y₁, y₂, y₃ | R₁, …, R₉⟩ is a fixed finitely presented group with undecidable word problem
(Kegel–Li–Ren 2026: 3 generators and 9 relators). The relators may be *astronomically long*: one has about 5·10²¹
letters. So **no certificate may depend on the relators**. Certificates may only involve words you choose, never the
R_i.

**Relator packing, with t = 3.**
- Choose words a, b, ℓ₁, ℓ₂, ℓ₃, x ∈ F.
- For a word w in y₁, y₂, y₃, write w̃ = w(ℓ₁, ℓ₂, ℓ₃) ∈ F.
- The helpers are the six words
  - a⁶, [b, a b a⁻¹], [b, a² b a⁻²] (the infrastructure), and
  - g_k = R̃_{3k−2} · (a R̃_{3k−1} a⁻¹) · (a² R̃_{3k} a⁻²) for k = 1, 2, 3 (the packed relators),
  
  together with the identity helper I.
- For an input word u, set z_u = [x, ũ]. The intended reduction is u = 1 in U ⟺ z_u² = 1 in E(𝓗).

**The current proof** (to be replaced) uses Ol'shanskii's theorem twice.
1. It picks K = ⟨a, b⟩ free with the congruence extension property in the virtually free group
   𝒥 = F₀ ⋊_θ C₂, where F₀ = F/⟨⟨G²⟩⟩ ≅ ℤ * C₂. Imposing a^{2t} = 1 and [b, aⁱ b a⁻ⁱ] = 1 (0 < i < t) then gives
   exactly (F₂)^t ⋊ C_{2t}, with copies D_j = F(b_j, b_{j+t}) where b_i = aⁱ b a⁻ⁱ.
2. It picks L = ⟨ℓ₁, ℓ₂, ℓ₃, x⟩ free with CEP inside [D₀, D₀], in D₀ ⋊_σ C₂, where σ swaps b₀ and b_t. Imposing the
   R̃_i (and their images under the cyclic symmetry and σ) then adds no relations inside L, so U * ⟨x⟩ embeds.

## 2. What you may use

**Free-product small cancellation** (Lyndon–Schupp V.9; weak form).
- Let Π_i A_i be a free product and R a symmetrized set of cyclically reduced words of syllable length > 6 satisfying
  C′(1/6): every piece has length < |r|/6.
- Then each factor A_i embeds in (Π_i A_i)/⟨⟨R⟩⟩.
- Here a *piece* is a common semi-reduced initial segment of two distinct elements of R.

**Window certificate.**
- For identifying relators of the form h·g⁻¹ (h a word in one free factor, g a generator of another factor), C′(1/6)
  follows from a mechanical check: all cyclic windows of length L in the h-words and their inverses are distinct, and
  6(L + 1) < |h| + 1.
- Example that already works: 6 reduced words of length 66 in the free product C₂ * C₂ * C₂, with windows of
  length 10, identifying them with the generators of an arbitrary group K. This proves that K embeds in
  (C₂ * C₂ * C₂ * K)/⟨⟨h_g g⁻¹⟩⟩.

**Elementary facts.** You may use free products, amalgamated products and HNN normal forms (Britton's lemma), and the
Reidemeister–Schreier method.

## 3. The theorem to prove

**(★)** Give explicit words a, b, ℓ₁, ℓ₂, ℓ₃, x ∈ F, as reduced words in T^{±1} and G^{±1}, together with a finite
certificate of the window type, such that for every finitely presented group U = ⟨y₁, y₂, y₃ | R₁, …, R₉⟩ and every
word u in the y_i:

  **u = 1 in U ⟺ z_u² = 1 in E(𝓗)**, with 𝓗 the seven helpers of Section 1.

The proof must use only Section 2. Both CEP steps must be replaced by small-cancellation embeddings, or by any other
explicit argument, that handle all three symmetries:
- the cyclic shift a;
- the exchange a^t (that is, σ);
- θ.

## 4. Known facts and barriers

- **Forward direction.** It's routine and has a known proof. If u = 1, then ũ is a product of conjugates of the
  R̃_i. The helper constraints make every packed helper central in the relevant subgroup, and the infrastructure
  makes the three conjugated copies commute. Only the reverse direction needs the embeddings.
- **CEP is more than needed.** The proof only ever imposes specific relators, so what's needed is: the specific
  quotients displayed in Section 1 embed, *equivariantly* under a, a^t and θ. A small-cancellation quotient of a
  suitable free product, with the symmetries built into the symmetrized relator set, is the natural candidate.
- **Where the symmetries bite.** The relators of the auxiliary quotient include all images of R̃_i under the cyclic
  shift, the exchange and θ. A naive "factor embeds" statement for one copy doesn't see the others. Either the
  relator set must be closed under the symmetries while still satisfying C′(1/6), or the symmetries must be absorbed
  into an amalgam or HNN structure before small cancellation is applied.
- **F₀ = ℤ * C₂ has torsion.** G has image of order 2, so syllables of the C₂ factor must be handled as in the C₂ * C₂ *
  C₂ example.
- **Shorter is better.** Word lengths determine the quiver's entry sizes. Words of length about 50–110 are feasible
  for window certificates; aim short.
- **Already settled; don't resubmit:**
  - the window-certificate lemma;
  - free-group small cancellation;
  - the 3(r+1)-normal compression for an unpacked list (identifying a free generating set of C₂ * C₂ * C₂ with
    G * ⟨x⟩).
