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

## Fourth batch (`collatz quiver.txt` lines 2298–2695), coordinator review 2026-11-30
- **Telescoping identity** `E_i = D_i · g_i E_{i+1} g_i⁻¹ · [g_i, R]`, with `E_i = u_{n_i}R⁻¹` and
  `D_i = u_{n_i}(g_i u_{n_{i+1}} g_i⁻¹)⁻¹`. Checked: it is a free-group identity. It gives local-edge certificates of
  size O(Σ L_i²); for n = 27 the count is 4.1·10⁹, on the prover's 134-vertex quiver.
- **Central-extension lifting lemma.** Every G = ⟨d | r⟩ embeds in some P = ⟨d+5 | r+5d⟩ so that the embedding lifts
  to every central extension of P. Construction:
  - HNN with `e⁻¹z_i e = g_i z_i` puts G in [K,K];
  - a commuting copy G′ via stable letters y and d₀;
  - lift `f(g) = d̃₀⁻¹ g̃ d̃₀ (ỹ⁻¹ g̃ ỹ)⁻¹`.

  The proof checks out: lifted commutators with a fixed g′ give a homomorphism K → (central kernel) that kills [K,K].
  Use: pure-left relator macros, hence **linear** certificates O(𝒮). The prover gets 494 vertices for this, using
  Ol'shanskii. Our pipeline without Ol'shanskii would give 11 generators, 40 relators, 24·40 + 28 = 988 vertices.
  Not a priority; only relevant if we build certificates.

## Fifth batch (`collatz quiver.txt` lines 2696–3041), coordinator review 2026-11-30
- **Macro library.** 36 cross-commutation macros and 10 lifted relator macros, implemented by the prover in Python,
  for a 494-vertex quiver; 5.7·10¹⁰ mutations for n = 27. Unverified by us. The 134-vertex compiler is still shorter
  in practice.
- **The commutator identity** `[UA,VB]k⁻¹ = U[A,V]U⁻¹·[UV,k]·k[U,VB]k⁻¹`, with k = [A,B], U = [Y,A], V = [Y,B], holds
  in the free group, and its inverse is [[A,B],Y]. Checked in `docs/kernel-descent/corank_checks.py`.
- **Improved lifting.** Embed G in [K,K] for a 2-generator K with r relators, then add 6 relations, giving 4
  generators and r + 6 relators, so N ≤ 12r + 86 (206 for ternary Collatz). This needs Ol'shanskii's CEP for the first
  step, so it's out of scope for our verified pipeline.

## Sixth batch (`collatz quiver.txt` lines 3042–4222), coordinator review 2026-11-30
- **18-vertex exact distance d_μ = 16mn** (normals I, U, V, UV; two data rows; target W = [U^m, V^n]).
  - **Upper bound verified** (`distance18_check.py`): the word `(K^{m−1} H A₀^{m−1})^n B₀^n` (16mn mutations) reaches
    the target exactly, with no relabelling, for (m, n) = (1,1), (1,2), (2,1), (2,2), (3,2).
  - **Lower bound** has two halves:
    - a group half, the lattice-area count (≥ 4mn reflections). **Confirmed by BFS**: the shortest reflection word is
      exactly 4, 8, 8 for (m, n) = (1,1), (1,2), (2,1); (2,2) is too large to brute-force;
    - the *metric extraction theorem* (any mutation word yields a reflection word of a quarter of its length). This
      rests on the two-data-row "isotropic-plane rigidity", which is exactly the step our stage-3 audit found
      unproven (the flag argument fails; see SELF-CANCEL.md, stage 3).

    So the exact-distance claim is **conditional**. A 4-data-row version on our verified SC architecture (20 vertices)
    might make it unconditional. That's a possible formal target.
- **Stopping-time lower bounds (group level).**
  - `|b_n|_H = 2δ(n)+1`, by Britton tracking.
  - The exact acceptance-relator cost `2δ+1` (resp. `4δ+2` for `[x,[c,b_n]]`), via an affine isometric action on
    bounded functions.
  - Weighted version: `A_joint(u_n) = 2Δ(n) + 2δ(n) + 1`, with BS(1,3) word lengths λ(k) and an explicit λ formula
    (balanced ternary).
  - All plausible.
- **Quiver transfer** to the prover's 134-vertex quiver: `d_μ ≥ 8δ+4`, then `≥ 8Δ+8δ+4 = Ω(𝒮(n))` (24,004 for
  n = 27). It uses a new norm-preserving 2-generator coding and the same conditional metric extraction theorem.

## Seventh batch (`collatz quiver.txt` lines 4223–5718), coordinator review 2026-11-30
- **Θ(𝒮) matching bounds on a 206-vertex family**, and a "universal complexity-preserving quiver" for two-stack
  machines: d_μ = Θ(space-time volume), N ≤ 72R + 172. Both are conditional on Ol'shanskii/small-cancellation
  compression and on the global extraction lemmas. Not verified.
- **Mutation space complexity** σ_μ = minimum peak bit length.
  - Counting gives d_μ + 1 ≤ 2^{C(N,2)(σ+1)}.
  - "Space-preserving normalization": commutations and cancellations keep magnitudes ≤ (2L+1)M. Plausible.
  - Filling-length correspondence σ_μ = Θ(1 + FL_G(w)), stated for the *four-data-row* architecture. That's the one
    our verified SC2 uses, so it's potentially formalizable.
- **18-vertex family:** time 16mn with space Θ(log(m+n)).
- **Clean corollary of plain undecidability** (correct, cheap): bounded-space (or bounded-length) reachability is
  decidable by finite search. So for a fixed undecidable source, neither the needed mutation length nor the needed
  peak arrow weight is bounded by any computable function of the target size.
  - **Easy formal target:** from `klrSource_undecidable` (or `collatz…`/`std_halts_iff…`), prove that no computable
    f bounds the mutation distance to `klrSource` in terms of target size.

## Eighth batch (`collatz quiver.txt` lines 5641–6713), coordinator review 2026-11-30 (outline level)
- **New "one-row / movable-basepoint" architecture.** It stores a single matrix instead of a 4-frame, and claims
  mutation space = Θ(free filling length). The prover itself flags the soundness of the one-row architecture as open:
  incomplete reflection blocks might leave the encoded subspace and return.
- **Partial rigidity results:**
  - an "escape lemma" (large symmetric weights L_ij push incomplete reflections far away);
  - exact parametric rigidity with a formal parameter;
  - a memory-protection theorem (bounded firing ⇒ bounded data displacement);
  - an unconditional special case (at most one block uses both signed generators).
- None of it is needed for our formal distance project, which uses the verified 4-row SC2 architecture.

## Ninth batch (`collatz quiver.txt` lines 6714–7247), coordinator review 2026-11-30
- **Claim: bounded mutation reachability is PSPACE-complete at fixed quiver order.** Given B, B′ and a weight bound M
  in binary, decide whether some connecting path keeps every |entry| ≤ M.
  - **Membership in PSPACE is easy and correct:** nondeterministic walk through matrices of poly(log M) bits, and
    Savitch's theorem.
  - **Hardness** uses the prover's memory-protection mechanism (bounded weights forbid incomplete reflection blocks)
    and a direct two-generator embedding with no central-extension overhead. It's unverified. Plausible as a
    statement, since unrestricted reachability is undecidable.
- **Related, already formalized:** bounded reachability is *decidable* (`KDesc/BusyBeaver.lean`,
  `computablePred_within`, `within_of_bounded`), and the needed bound isn't computable from an undecidable source.

## Tenth batch (`collatz quiver.txt` lines 7248–7937), coordinator review 2026-11-30 (paper-level)
- **Triple-control architecture** (3 coordinates per block plus a control channel; 6m+6 vertices with one Tang
  gadget). The control row v = (1,−2,1) has nonzero sum on every nonempty proper subset, so any *incomplete* reflection
  syllable is detected and pushes the row permanently away ("incomplete operations cannot return"). That's a clean
  rigidity mechanism for one-row designs.
- **PSPACE-completeness with one fixed source:** bounded-weight reachability to B(C), with polynomial weight bounds,
  via free filling length O(S) of the machine's acceptance words. Unverified.
- **30-vertex numerical demonstration** (the prover's). Applied to Collatz this gives an upper-bound architecture; the
  matching Ω(S(n)) is open there.

## Eleventh batch (`collatz quiver.txt` lines 7938–8529), coordinator review 2026-11-30
- **Five-coordinate self-cancelling control block.** u = (2,−3,−1,4,−2) is the data channel, v = (−6,−4,2,3,5) the
  control channel.
  - **Verified:** Σu = Σv = u·v = Σu|v| = Σ|u|v = 0, and no proper subset of v sums to zero.
  - **Verified:** T (symmetric) satisfies T·u = u and T·v = 0.
  - **Verified:** the B_fg correction from a complete block cancels for every x and every control sign, so no repair
    gadget is needed.
  - Paper-level: 5 coordinates are the minimum, since with 4 the cancellations force opposite entries in v.
- **Architecture:** 10m + 2 vertices. Interaction blocks D_ij = −H_ij 𝟏𝟏ᵀ + 2I + (A_ij − 2)T; the escape invariant
  excludes incomplete blocks; the distinct entries of v identify the pairs.
- **Claimed exact distance theorem:** d_μ(B(X), B(Y)) = 10·ℓ_even(X, Y), with a 42-vertex example. Unverified.
- **Coordinator remark.** Our *verified* SC2 architecture should already give an exact metric correspondence with
  factor 4:
  - `MetricSC2.refl_len_of_mutateSeq` gives d ≥ 4ℓ (formalized);
  - SC2 completeness implements each reflection as one full 4-mutation move, giving d ≤ 4ℓ up to parity and
    relabelling details.
  
  So for the Collatz distance project, the upper bound reduces to a purely group-theoretic bound on ℓ_refl.

## Twelfth batch (`collatz quiver.txt` lines 8530–9798), coordinator review 2026-11-30
- **Four-coordinate weighted controller, verified.** h = (1,3,2,4), u = (6,−2,6,−3), v = (1,3,−1,−2).
  - h·u = h·v = u·v = Σu|v| = Σ|u|v = 0.
  - The weighted control (1, 9, −2, −8) has no zero-sum proper subset.
  - T symmetric with T·u = u and T·v = 0.
  - The B_fg correction cancels.
  - 8 mutations per reflection; 4 coordinates is optimal with weights (5 with uniform weights). 34-vertex
    demonstration with a 16-mutation certificate (the prover's).
- **Memory lower bound** (paper): an alternating-quadruple invariant on a relative-position graph, the Bass–Serre
  tree, and a memory-preserving finite-coordinate embedding. Transfer to one fixed quiver claimed. Unverified.
