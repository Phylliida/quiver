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
