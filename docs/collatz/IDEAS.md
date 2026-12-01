# Collatz: further ideas from the prover log (`collatz quiver.txt`, lines 1331–1877), coordinator review 2026-11-30

- **Four-reflection compiler lemma (checked by hand).**
  - Setup: `r_g(X) = −g adj(X) g`, and a pair (a,b) denotes the map `X ↦ aXb⁻¹`.
  - Composition: `r_h ∘ r_g = (hg⁻¹, h⁻¹g)`.
  - Hence `r_R, r_I, r_q, r_{qR}`, applied in that order, act as `X ↦ [q,R] X`.
  - Every relator-centralization step is therefore four reflections.
- **Certificate compiler.**
  - In G_C/⟨central Rᵢ⟩: `t⁻¹u_{2k}t = u_k` and `s⁻¹u_{2k+1}s = u_{6k+4}` for `u_n = [c, b_n]`. So a trajectory gives
    `u_n = v u_1 v⁻¹ = R₇`, which reduces to `[x, R₇] = 1`.
  - The prover built straight-line-program certificates for its own (unverified) 98-vertex quiver: 1,728 mutations
    for n = 1, replayed; 3.4·10¹¹ for n = 27, checked in compressed form only.
  - For OUR verified quiver this would need a constructive derivation. `IsTrivial` is Prop-valued, so no witness can
    be extracted from the Lean proof. A Lean-checked SLP verifier is a possible future project.
- **Binary spelling.** `t a t⁻¹ = a²`, so `d_j = t^j a t^{-j} = a^{2^j}` and `W(n) = ∏ d_j^{ε_j} = aⁿ` in G_C, with
  length O(log n) instead of n. The target entries then have O(log n) bits instead of O(n).
  → Assigned to the exporter agent as `collatzWordBin` / `collatz_quiverBinSC2_iff`.
- **No final relabelling.** By a parity argument the certificate's permutation is the identity, so the forward
  direction holds even for labelled equivalence. Plausible; not needed, since `MutEquiv` allows the permutation.
- **Research questions.** Compare `T(n)` (stopping time), `A(n)` (minimal proof area) and `D(n)` (minimal mutation
  distance), and whether algebraic certificates can be much shorter than trajectories.

## Third batch (`collatz quiver.txt` lines 1878–2297), coordinator review 2026-11-30
- **Lower bound for unary targets** in the prover's architecture: the word length is `600n + 706` and each reflection adds at most 1,041 letters, so certificates need Ω(n) mutations. This is why it moved to compressed spellings.
- **Ternary group G_tern.** Add `p` with `p a p⁻¹ = a³` and `[p,t] = [p,s] = 1`, for 6 generators and 10 relators.
  - Soundness: the same HNN argument over the base `BS(1,3) * ⟨b⟩`, with `BS(1,3) ≅ ℤ[1/3] ⋊ ℤ`. I checked that the associated maps are subgroup isomorphisms. Note `⟨a⁶, p⟩ = ⟨a², p⟩` since `p⁻¹a⁶p = a²`, and `a p a⁻¹ = a⁻²p`. The induced index action on the slice j = 0 is extended Collatz on ℤ[1/3], whose component of 1 meets ℤ in exactly the integers that reach 1.
  - It would be a straightforward generalization of `Collatz/Base` and `Collatz/Group`: the base becomes `FreeGroup A ⋊ A` with `A = ℤ[1/3] ⋊ ℤ`.
  - The point is short **certificates**: `O(𝒮²)` mutations, where 𝒮 is the total digit count along the trajectory. Entry size doesn't need it: our binary spelling already gives O(log n)-digit entries without extra relators.
  - Cost for us: N = 24·10 + 28 = **268** (the prover's count is 134).
- **Certificate compiler (prover, unverified quiver):** 1.1·10¹⁰ mutations for n = 27. A Lean-checked compiler and verifier for our verified quiver remains a possible project.
