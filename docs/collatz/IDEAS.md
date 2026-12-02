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

## Thirteenth batch (`collatz quiver.txt` lines 9799–12599), coordinator review 2026-11-30 (read in full)
These lines had been summarized in the wiki only; this is the full review.

**Time-and-space group compiler** [paper].
- *Bounded-label decoding.* Large powers in the two-generator code are replaced by step functions R_i, with
  [[P, Q], R_i] supported at two coordinates.
  - Each compiler letter then puts O(1) original letters on any coordinate.
  - So decoding preserves relator count O(L) and word length O(S).
  - The prover ran 14,553 coordinate tests.
- *Lifting.* Combined with central-extension lifting (six relations, f(g) = d₀⁻¹gd₀(y⁻¹gy)⁻¹, using G ↪ [K, K]).
- *Result.* A general compiler on N = 24r + 170 vertices with:
  - d_μ = Ω(1 + |w| + A_G(w));
  - σ_μ = Θ(1 + FFL_G(w));
  - upper bounds achieved on one path.
  - Input padding ω_w = ŵ·z^{k_w} protects the |w| term.
- *Collatz.* **410 vertices**, with d = Θ(Σ digits) (cumulative storage) and σ = Θ(log max n_i).
- *Time vs memory.* A binary countdown gives d = 2^Θ(k) with σ = Θ(k).

**The nonlinear difference channel.**
- On opposite-column pairs, write q_{i,0} = x_i + y_i and q_{i,1} = x_i − y_i. Then
  y_j' = y_j + E_ij·Φ(x_i, y_i), with Φ(x, y) = sgn x · sgn y · min(|x|, |y|), and x evolves linearly.
- **[num, mine: `docs/collatz/checks/relu_gate_check.py`, 300 random cases, exact]**.

**Counter machine** [paper + the prover's checks].
- A 16m + 1 vertex directed conditional-counter network: r_j += ε·C_ij·sgn(r_i), 16 mutations per gate.
  **[mine, by hand]:** Lv = −2v and Sv₀ = Sᵀv₀ = 2·𝟏.
- Zero test in 32 mutations on 49 vertices, independent of the counter's size (tested to 10²⁰⁰).
- Guarded instructions from sign-shears: at most 18 shears, with one-hot state swap via F(g, b).
- **Phase controller:**
  - each instruction has a private cycle of phase bits;
  - legality polynomials χ_i·F_i are stored as phase monomials with η = (1, −1, 0), weights (3,1,2)/(2,2,2), and
    M₀ = [[0,0,1],[0,0,1],[1,1,−1]];
  - a complete-block control row prevents partial firings, and permanent escape applies.
- A *parity obstruction* rules out the simpler design where each instruction is enabled by a nonzero reflection
  coordinate.
- **All-mutable** via named markers 4(e_{s₀} − e_{s₁}), an arrow-reversed mirror, prime row gcds and freezing
  triangles: 11mb + 21 vertices.
- Claimed for counter machines: d_μ = Θ(T) and σ_μ = Θ(S) (339-vertex demo replayed by the prover).

**Obstructions** [paper; both arguments are sound as stated].
- *Bounded averages.* With bounded average coordinates, every gate moves difference coordinates by O(1), so no
  injective constant-cost binary push exists (O(k^d) states vs 2^k stacks).
- *Lipschitz.* A fixed mutation word acts on frozen rows as a Lipschitz PL map. It can't apply an unbounded conditional
  update when the program state differs only by a bounded coordinate.

**Clipped shears and stacks** [paper + the prover's checks].
- With average M, Φ(M, y) = clip_M(y).
- *Routing.* E = Hee^T + 2af𝟏^T + 2b𝟏f^T routes arbitrary coefficients a, b in fixed dimension, and J annihilates 𝟏
  and f (identity checked by hand).
- *Stacks.* P₀(x,y) = (x, y + 16x) and P₁(x,y) = (x + 16y, y), with Enc(2n + b) = P_b·Enc(n).
  - Conditional transfer: by = clip(y + M(1−b)) + clip(y − M(1−b)) − clip(y) (checked).
  - The two-push digit code 0 ↦ 01, 1 ↦ 10 makes bit-length Θ(k).
- *Capacity-bounded tape simulation:* d = Θ(T), σ = O(log M), on a capacity-dependent family.

**Tensor lanes (capacity-free, at circuit level)** [paper + the prover's checks].
- Logical pushes T₀ = [[257,16],[16,1]] and T₁ = [[1,16],[16,257]] keep x/y ∈ (16, 17).
- Storing Z = abᵀ gives every entry ≥ R/324. Guards like (x − 2y)(u + v) have margin ≥ (14/17)R; both bounds checked
  by hand.
- Each program state has its own 4-coordinate lane. This defeats the Lipschitz obstruction: changing state moves the
  data.
- G(Z) = clip(Z, H(Z)) is capacity-free; ReLU-shear counts are 208/220/216. The prover ran 10,830 tests with stacks up
  to 160 bits.

**Gates.**
- **11-vertex ReLU gate:** (d, ε) ↦ (d + ε·ReLU(λ), −ε) in 8 mutations.
  **[num, mine: 32 cases forward and inverse, |λ| up to 10²⁰⁰]**.
- **5-vertex capacity generator:** (M, N) ↦ (15M − 4N, 4M − N); follows from the pair formula.
- The **linear average-channel obstruction** blocks composition. Batch 14 (lines 12600+, recorded in the wiki
  COLLATZ page) resolves it with per-gate adaptive scales.

## Fourteenth batch (`collatz quiver.txt` lines 12600–14222), coordinator review 2026-11-30 (read in full)
**Composable arithmetic.**
- *Re-pairing obstruction:* within-class differences stay linear under any re-pairing of duplicate columns.
- *Routing:* L = H𝟏𝟏ᵀ + 2cffᵀ + 2akeᵀ + 2bekᵀ with E = (eeᵀ) ⊙ L gives |E| = L, Lf = 8cf, Eᵀf = 8a𝟏 and Ef = 8b𝟏
  (identities checked by hand).
- *Per-gate adaptive scales:* helper blocks with invariant A_i − 4A_u = 0 and growth 55M ≤ M′ ≤ 63M.
- *Six-block ReLU macro* (Load, Read, Evaluate, Load, Evaluate, Read) gives z_j += 64k·ReLU(ℓ(z)) and restores all
  scratch registers. With insufficient scale it computes 64k·min(a, ReLU) instead.
- *Mutation count:* 48L + 16k(6G + 2) mutations, so time O(T + S_max) and peak bits O(S_max).
- *Guarded instructions:* compute–update–uncompute with D = 64⁴ and D(z) = (F(z) − z)/D, using that F is an involution.
- *Prover's checks:* a 185-vertex replay of two chained gates, (6, −2, 4) → (6, 382, 23300).

**Capacity-safe stacks.**
- Length witness (M_n, N_n) = A^{2n}(8, 8) with A = [[t²−1, −t],[t, −1]], plus a digit register s += D·d·M.
- **Capacity detector** M_a(τ) = ψ_a(2(a − Lτ)) ∈ {0, a}: there is no partial case.
- Scale-safe guarded circuit G_j = Kψ_a(V_j − ΣP_i − Ka + M). It tests the *larger* endpoint, so F_a² = id.
- Negative scale levels are safe: JAJ = A⁻¹ gives M_{−k} = N_k.
- Prover: 15,668 cases, 0 errors.

**Scheduler.**
- Private occurrence tags t₁i₁t₂t₁i₂…, which give simple cycles in the phase hypercube.
- Degree-3 legality polynomials, with the 5-coordinate M₅ correction keeping arithmetic routing intact.
- Permanent-escape soundness; all-mutable via markers, mirror, prime gcds and freezing triangles.

**Claimed theorem.** For a fixed deterministic two-stack machine: B* ~ B(C) iff C accepts, with d_μ = Θ(T(C)) and
σ_μ = Θ(S_max + 1). The space lower bound is via deletion of repeated matrices and the increment-preserving
normalization. Size: ~5.9·10⁸ vertices for one push.

**Status:** [paper] plus the prover's demos (185 / 291 / 813 vertices). Not audited by us.

## Fifteenth batch (`collatz quiver.txt` lines 14223–15057), coordinator review 2026-11-30 (read in full)
Controller compression for one guarded push. Projected size went 5.9·10⁸ → 174,214 → **36,241** vertices, and
compiled length went 2.2·10⁸ → 536,928 → 132,976 mutations per push.

**Techniques** [paper; the two identities checked by hand].
1. **Selector + busy bit:** at most 91 phase terms per block, down from 5,053.
2. **Merged phase characters:** 2 coordinates each, with weights (W ± a). The coefficient lives in the weights.
3. **Unequal-sized blocks.**
   - Compatibility needs ‖c_i‖² = ‖c_j‖², which needs at most 4 extra coordinates (Lagrange four squares).
   - Anchor correction U = R + p_i e_jᵀ + e_i p_jᵀ − d·e_i e_jᵀ, with p_i = −2c_i − Rc_j and d = c_iᵀp_i. It gives
     Uc_j = −2c_i and Uᵀc_i = −2c_j (checked by hand; needs equal norms).
4. **Shared scale and reservoir:** the ReLU macro shrinks to 4 blocks (L V L V), giving 64k·ψ_a(λ) (checked case by
   case).
5. **Markers:** only enough to kill ker E (Pfaffian perfect matching among auxiliary coordinates), plus one dense label
   row: 757 + 1 markers.
6. **One shared freezing guard** replaces all freezing triangles.
   - Its kernel equation Σ 2Rp_f·v_f = 0 forces v_f = 0.
   - A mutation at the guard doesn't change the f–f entries (its arrows to the f's all have the same sign, so the
     corrections cancel) and commutes with everything else.
7. **Sliding instruction pointer** A B t_{j+1} A B t_j: L + 1 tags instead of 4L.
8. **Sparse phase separation.** A linear legality test exists iff no forbidden feature vector lies in the span of the
   allowed ones (a finite union of proper hyperplanes can't cover ℚⁿ). Result: 57 constant, 334 affine and 2 quadratic
   tests.

**Prover's checks:** 472,779 phase/gate checks with 0 errors; a 358-vertex all-mutable demo, (2,0,0) → (2,0,64),
replayed forward, inverse and raw.

**Open (the prover's):**
- reusable subroutines and a binary instruction pointer;
- which transition graphs admit purely affine legality tests.

## Sixteenth batch (`collatz quiver.txt` lines 15058–17756, plus controller notes in `improved-gadget-3.txt` ~19770–20060), coordinator review 2026-12-01 (read in full)
Controller compression for one guarded push, continued. Projected size went 36,241 → 21,457 → 9,946 → 5,324 → 3,913 →
3,213 → **2,824** vertices; compiled length 132,976 → **23,408** mutations per push. All [paper + the prover's checks].
1. **Reusable subroutines.**
   - The compiled word factors literally as UVU⁻¹WUVU⁻¹.
   - Open-path routines carry caller bits, so control can't return to the wrong caller.
   - Projection theorem: variable selection is a hitting set over legal/forbidden difference sets.
   - A Gray-code clock has fewer gates but heavier blocks.
2. **Vector-output gates.**
   - z += 64·d·ψ_a(ℓ(z)), reversible when ℓ(d) = 0, with coefficients a_ij = ℓ_j(d_i) (fan-out lemma).
   - Load/Output crossbar with p + 2q + 2 blocks; fused guard masks; only d − rank(R) readouts needed.
   - **Lipschitz obstruction:** a fixed finite set of words can't multiply two unbounded registers under an affine
     encoding.
3. **Mirror removal by deferred repair.**
   - Correction formula ΔB_qr = x·M(u,v) − u·M(x,y) + y·Φ(u,v) − v·Φ(x,y).
   - **Logarithmic correction theorem:** a fixed 18-vertex ice quiver (16 active vertices) shifts B_fg by 8n using
     O(log n) mutations and O(log n) peak bits. Denominations D_{k+1} = 4D_k − D_{k−1}: 1, 2, 7, 26, 97, …
     The prover did n = 10²⁰⁰ + 1 in 5,608 mutations. This is relevant to our original gadget question and worth
     verifying.
   - Shared correction rack (8r + 8 active vertices); 27 directions for the push.
   - Deferred repair preserves time O(T + S) and space O(S), because log T = O(S).
4. **Orthogonal character packing.**
   - u_{r+1} = (k_r, −1), norms 2, 3, 7, 43, 1807, …
   - Isotropic lower bound: d ≥ 2r if all norms share a prime.
   - Rectangular routing R^(S) = −2(u z′ᵀ + z u′ᵀ − n·z z′ᵀ).
5. **Reachable-phase compression.**
   - Merge characters by their legal firing signature; disagreement detector r_G = N_G·z_G − u_G.
   - Routing R = D Z′ᵀ + Z D′ᵀ − Z(UᵀD)Z′ᵀ, valid under the compatibility condition (checked by hand).
6. **Gram lifting.**
   - V = ZCᵀW + (U − ZG)D gives VC = U and UᵀV = CᵀW (checked by hand).
   - Legality is recovered with one extra coordinate.
   - Lower bound d ≥ r + 2 per block. Total 560 against a bound of 510; all 81 rank-2 blocks are optimal.

The demos shrink accordingly: 650 → 424 → 369 → 328 → 317 vertices, all replayed by the prover. The global
unrestricted soundness theorem is still unaudited.

## Seventeenth batch (`collatz quiver.txt` lines 17757–19542), coordinator review 2026-12-01 (read in full)
Controller compression continued: 2,824 → 2,273 → 2,053 → 1,889 → 1,758 → **1,598** vertices per guarded push, and
**11,988** mutations. All [paper + the prover's checks].
- **Independent block signs.** R_ij·c_j = 0 removes the common-norm padding (271 coordinates), with a new anchor
  formula. Repair coefficients drop from 297 to 122 bits.
- **Merged anchors.** One coordinate serves as both the legality detector and the control anchor (via
  V′ = V + t·c·f). The hub kernel is recovered by global charge balancing. Explicit 560 × 560 auxiliary-minor rank
  certificate.
- **Shared arithmetic and control.**
  - The arithmetic quartet's free direction w = 𝟏 carries the control.
  - Proper-subset protection reduces to an equal-sum partition test (52/53 blocks pass).
  - Readouts shrink to 2 coordinates.
  - Restricted lower bound: a uniform 1-way nonlinear route needs dimension ≥ 4.
- **Marker compression by a rank theorem.** dim ker E ≥ 2m − rank R − rank C = 82, attained exactly (rank 638/720
  certificate), so 81 coordinate markers plus 1 dense marker.
- **Correction lattice.**
  - Complete-instruction drift has rank 6 (out of 27 gate directions).
  - Reachable stack lattice B⊗B, with a natural basis making the benchmark repair 8 mutations.
  - Caveat (the prover's): repairing both orientations needs rank 13.
- **Shared 12-rule machine** (a two-stack eraser).
  - One arithmetic network (122 blocks instead of 652), 5,033 phase states.
  - The prover ran 38 complete runs, all exact and reversible.
  - The repair lattice has rank ≤ 37.
- **Extraction audit checklist.** Stage A: frozen vertices excluded via the guard. Stage B: rank(E; M) = N forces pair
  extraction. Stage C: scheduled instructions recovered.
- Both 1,598-vertex endpoints were instantiated, with a 720/720 augmented rank certificate. The full certificate was
  not replayed densely, and global soundness is still an unaudited paper argument.

## Eighteenth batch (`collatz quiver.txt` lines 19543–19988), coordinator review 2026-12-01 (read in full)
**First complete multi-instruction quiver computer** [paper + the prover's checks]: a two-stack eraser with 12 rules
and 5 states.
- **Size and structure.** 21,341 vertices, all mutable, with explicit factored entries (a dense matrix would have
  4.5·10⁸ entries).
- **Controller.** 615 blocks and 5,033 phase states. Legality functions from sparse interpolation: 222,598 → 12,597
  character incidences, 3.1M phase/gate checks.
- **Global factored routing** R_ij = −2(V_iZ_jᵀ + Z_iV_jᵀ − Z_iWZ_jᵀ).
- **Matching-sign kernel certificate** (nice, elementary): match auxiliary coordinates across blocks and flip the
  matching edges.
  - With one weighted block-sum marker per block, the kernel equation reduces to −2H·D_h·J·D_h·x + Rx = 0.
  - The max-coordinate argument then forces x = 0 once H > N_aux·R_max.
  - This needs 1,105 marker rows instead of about 10⁴, with no dense rank computation.
- **Certificate.** 458,296 mutations for the input (q₀, 10, 01), replayed by the prover in factored form.
  4,048 elementary mutations checked on 800 restrictions. Nonaccepting inputs are correctly separated.
- A consolidated soundness checklist for this explicit machine. Still paper-level; no formal proof.
- **Next (the prover's):** a stack-equality machine B(u,v) ~ B* ⟺ u = v, then a direct binary Collatz program.

## Nineteenth batch (`collatz quiver.txt` lines 19989–22101), coordinator review 2026-12-01 (read in full)
Checks: `docs/kernel-descent/batch19_checks.py`.
- **Stack-equality machine** (6 rules, 5 states).
  - The free-group invariant I(q,u,v) = [u]P(q)[v]⁻¹ is preserved by every transition, so undirected reachability of
    acceptance ⟺ u = v. Correct, and elegant.
  - 11,984-vertex quiver; certificate of 272,236 mutations; derived distance window 263,132–272,236.
- **Direct binary Collatz machine** (18 states, 28 rules).
  - Accelerated map; an odd step strips the LSB and runs a ×3 transducer with initial carry 2.
  - **[num, mine: the table d + 2c′ = 3b + c is exact, it computes (3n+1)/2 for all odd n < 20,000, and the
    instruction counts 4k + 3h − 1 reproduce their table for n = 1, 3, 7, 27, 97, 871, 6171 exactly.]**
  - Terminal-component lemma for partial deterministic maps: correct (the functional-graph argument).
- **Quiver sizes** [paper + their checks]: 94,298 → 71,058 (reachable-support quotient) → 50,118 (sparse nullspace
  separators) → **48,435** vertices (joint character elimination).
  - Inclusion-minimality certificates: 8,327 ≤ N_min ≤ 9,057 within the library.
  - Certificate for input 3: 21.1M → 7.37M mutations.
- **Affine halving impossibility** [checked by hand, correct]: for B(n) = B₀ + nC, only finitely many m have
  d(B(2m), B(m)) ≤ L. The proof uses polynomial entries eventually and gcd divisibility of the nonconstant
  coefficients.
- Rank of the reachable monomial algebra = number of designated phases (zeta matrix, det 1): correct.
- **Three-coordinate Gram criterion:**
  - ‖u × v‖² = ab, and primitivity ⟺ gcd(u × v) = 1.
  - Both norms even ⇒ impossible: **[num, mine: no two orthogonal even vectors in 𝔽₂³]**.
  - So the weight-2 characters block the compression. Their optimizer failed to run, so no new count.
- The soundness of all these machine quivers still rests on the unrestricted extraction argument (unformalized).
