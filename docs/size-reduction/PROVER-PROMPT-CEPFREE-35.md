# Make a one-embedding word-problem reduction explicit, using classical small cancellation instead of Ol'shanskii's theorem

## 0. The task, and what counts as an answer

Section 3 states one theorem, (★). Prove it **completely**: give explicit words, a finite certificate that can be
checked mechanically, and a full proof that uses only the classical small-cancellation embedding theorem for free
products (Section 2) and elementary combinatorial group theory.

Not wanted:
- any use of Ol'shanskii's congruence-extension or SQ-universality theorems, or any other "choose a free subgroup with
  the congruence extension property" step;
- existence proofs that don't produce the words;
- words without a checkable certificate;
- proofs of only one direction of (★);
- special cases (particular groups U, finitely many inputs u);
- reports of where an argument stops.

If a step is open, keep working on it.

## 1. Setting

**Matrices.** T = [[1,−2],[0,1]], J = [[0,1],[−1,0]] and G = J T J⁻¹ T⁻¹ = [[1,2],[2,5]] in SL₂(ℤ).
- The group F = ⟨T, G⟩ is free of rank 2.
- θ is the automorphism of F with θ(T) = T⁻¹ and θ(G) = G⁻¹.
- Write G_j = T^j G T^{−j}.
- Let F₀ = F/⟨⟨G²⟩⟩ ≅ ℤ * C₂ = ⟨T⟩ * ⟨G | G²⟩. θ descends to F₀.
- In F₀, H = ⟨G₋₁, G₀, G₁⟩ ≅ C₂ * C₂ * C₂.

**The computational quotient.** For words g₁, …, g_r ∈ F (the *helpers*), let N be the normal closure in F of:
- G²;
- for each i: θ(g_i)g_i, [g_i, G₋₁], [g_i, G₀] and [g_i, G₁].

Write E = F/N. For background: each helper is one 4-vertex batch of a quiver whose mutation-reachability problem is
equivalent to the word problem of E. This prompt is purely group-theoretic.

**The undecidable group.** U = ⟨y₁, y₂ | R₁, R₂, R₃⟩ is a fixed group with undecidable word problem on 2 generators and
3 relators (a recently announced "three-relator universal group"). Its relators may be extremely long, so **no
certificate may depend on the relators**. Certificates may only involve words you choose.

**The reduction.**
- Choose words ℓ₁, ℓ₂, x ∈ F.
- For a word w in y₁, y₂, write w̃ = w(ℓ₁, ℓ₂).
- The helpers are g_i = R̃_i (i = 1, 2, 3).
- For an input word u, set z_u = [x, ũ].
- The intended equivalence is u = 1 in U ⟺ z_u² ∈ N.

**The current proof** (to be replaced). The forward direction is elementary:
- If u = 1, then ũ is a product of conjugates of the R̃_i.
- The helper constraints make each R̃_i commute with H, and ℓ₁, ℓ₂, x are chosen in H.
- So ũ commutes with x, giving z_u ∈ N.

The reverse direction uses Ol'shanskii's theorem **once**:
- It picks L = ⟨ℓ₁, ℓ₂, x⟩ in the even-length subgroup of H, free of rank 3 with the congruence extension property
  in the virtually free group 𝒥 = F₀ ⋊_θ C₂.
- Then E surjects onto E′ = F₀/⟨⟨R̃_i, θ(R̃_i) : i⟩⟩.
- The CEP gives U * ⟨x⟩ ↪ E′, so z_u has infinite order in E′ whenever u ≠ 1.

## 2. What you may use

**Free-product small cancellation** (Lyndon–Schupp V.9; weak form).
- Let Π_i A_i be a free product and R a symmetrized set of cyclically reduced words of syllable length > 6 satisfying
  C′(1/6): every piece (a common semi-reduced initial segment of two distinct elements of R) has length < |r|/6.
- Then each factor A_i embeds in (Π_i A_i)/⟨⟨R⟩⟩.

**Window certificate.**
- For identifying relators of the form h·k⁻¹ (h a word in one free factor, k a generator of another factor), C′(1/6)
  follows from a mechanical check: all cyclic windows of length L in the h-words and their inverses are distinct, and
  6(L + 1) < |h| + 1.
- Example that already works: 6 reduced words of length 66 in C₂ * C₂ * C₂ (windows of length 10), identified with
  the generators of an arbitrary group K. This proves K ↪ (C₂ * C₂ * C₂ * K)/⟨⟨h_k k⁻¹⟩⟩, with no assumption on K.

**Elementary facts.** You may use free products, amalgamated products, HNN normal forms (Britton's lemma) and
Reidemeister–Schreier.

## 3. The theorem to prove

**(★)** Give explicit words ℓ₁, ℓ₂, x ∈ F, as reduced words in T^{±1} and G^{±1} lying in the even-length subgroup
of ⟨G₋₁, G₀, G₁⟩, together with a finite certificate of the window type, such that for **every** group
U = ⟨y₁, y₂ | R₁, R₂, R₃⟩ and every word u in y₁, y₂:

  **u = 1 in U ⟺ z_u² ∈ N**, with N built from the helpers g_i = R̃_i as in Section 1.

The proof must use only Section 2. The θ-symmetry must be handled explicitly, since E′ also kills the θ(R̃_i).

## 4. Known facts and barriers

- **Only the reverse direction needs work**, and only the statement U * ⟨x⟩ ↪ E′ (or any explicit quotient between E
  and E′ in which z_u still has infinite order when u ≠ 1). CEP for *all* normal subgroups is much more than needed.
- **A natural route for θ.** θ maps a word in ℓ₁, ℓ₂, x to the same word in θ(ℓ₁), θ(ℓ₂), θ(x). So one could
  consider the free product F₀ * K * K′, where K = U * ⟨x⟩ and K′ is a second copy, with identifying relators
  ℓ_j k_j⁻¹ and θ(ℓ_j) k′_j⁻¹. If those satisfy C′(1/6) over the free product, then K embeds after eliminating K, K′.
  Check that eliminating the generators of K, K′ gives exactly E′, or a quotient sitting between E and E′.
- **F₀ = ℤ * C₂ has torsion.** The image of G has order 2, so C₂ syllables must be handled as in the C₂ * C₂ * C₂
  example. θ fixes G (since G = G⁻¹ in F₀) and inverts T.
- **The even-length and mod-4 requirement.** ℓ₁, ℓ₂, x must lie in the even-length subgroup of ⟨G₋₁, G₀, G₁⟩. A
  side condition elsewhere in the construction needs lifts to F that are ≡ I (mod 4); even length in the G_j ensures
  this.
- **Shorter is better.** Word lengths set the quiver's entry sizes; aim for words of length about 50–110.
- **Already settled; don't resubmit:**
  - the window-certificate lemma;
  - free-group small cancellation;
  - the forward direction;
  - the commutator detector: [x, u] has infinite order in U * ⟨x⟩ when u ≠ 1, even if u has finite order.
