# Flat mutations and weak-source decidability (prover log `improved-gadget-3.txt` lines 2192–3147)

Coordinator review, 2026-11-30. These results extend our formal kernel-descent theorem (`KDesc.kdDecide_iff`), which
decides mutation equivalence on the class of quivers equivalent to a **strict** source with one-dimensional kernel.
Our `Tang/Normalize.lean` already proves the **non-strict** Lemma 4.1 (`normalize`, weak budgets `Inc`), which is
the key input below.

**Setting.** All-even skew-symmetric P with a positive kernel vector v. A mutation at k is **flat** if
`S_k(P,v) = Σ_j [P_kj]₊ v_j = 2v_k`; the transported vector is then unchanged.

## Claims (paper-level: plausible)
1. **Invariant parity graph Γ.** Edges are the entries ≡ 2 (mod 4). Γ is mutation invariant: corrections are ≡ 0
   (mod 4), and negation preserves residues mod 4 of even numbers.
2. **Flat vertices cannot point up.** If `P_kj ≠ 0` then `v_j ≤ v_k`, with `|P_kj| = 2` when `v_j = v_k`.
   Consequences:
   - flat mutations at different weights commute (Theorem 1: block decomposition by weight);
   - within a weight level, the flat-eligible vertices form paths and cycles.
3. **Finite flat orbits (Theorem 2).** `|P′_ij| ≤ max(|P_ij|, C) + nC²` with `C = ⌈2v_max / v_min⌉`.
   For v = 𝟏 this is the sharper `max(|P⁰_ij|, 2) + 4c_ij`.
4. **Decidability for weak sources, corank one (Theorem 3).** Take P of corank 1 with primitive positive kernel
   generator v and `S_k(P,v) ≥ 2v_k` for all k. Then `P ~ P*` is decidable for an arbitrary P*:
   - normalize (non-strict Lemma 4.1);
   - the target's primitive positive kernel generator u bounds the number of strict steps by `Σu − Σv`;
   - between strict steps, the flat orbits are finite.

   This generalizes `KDesc` from strict to weak sources, and allows the source and target to have different kernel
   vectors.
5. **Higher corank (Theorem 4).** Suppose the source has a positive kernel vector with weak budgets, and the target is
   "universally nondecreasing on its nonnegative kernel" (an LP-checkable condition). Then a shortest connecting word is
   nondecreasing both forwards and backwards, so it is flat, and a finite search decides equivalence.
6. **Generalized Schur invariant.** If `Q = XP`, then `F − XPXᵀ` is invariant under active mutation. This is the same
   invariant as GadgetMin's `F + QP⁻¹Qᵀ`. Consequence: the frozen–frozen block cannot synchronize zero-charge Markov
   registers.

## Verified numerically (`docs/size-reduction/numerics/ig3_check3.py`)
- **Nonuniform register.** The 5-vertex P with `v = (2,2,1,1,1)` has budgets (4,4,6,6,2), so vertices 1, 2 and 5 are
  flat. Repeating the word `12` restores P and sends `q₀ = (2,0,−2,−2,0)` to `q_t = (2+4t, −4t, −2, −2, 0)`.
- Its labelled flat principal orbit has exactly 4 matrices.

## Formalization target (not scheduled)
Theorem 3, and then Theorem 4, on top of `Tang/Normalize.lean` (`normalize`) and `KDesc/`. The new ingredients are the
mod-4 invariance and the flat-orbit bound, then a bounded search with a soundness/completeness proof, in the style of
`kdDecide_iff`. Rough size: 1.5–3k lines.

## Coverage (coordinator, 2026-11-30; `flat_coverage.py`)
**Never mutation-acyclic.** A positive kernel vector with weak budgets survives every mutation: normalization gives
a nondecreasing representative with the same endpoint column. An acyclic quiver with at least one arrow has a source
vertex, whose row is ≥ 0 and nonzero, so it has no positive kernel vector. Hence Theorem 3/4 classes are never
mutation-acyclic, and the hypothesis is a **certificate of non-mutation-acyclicity**.

**Membership test.**
- Necessary condition: in a covered corank-1 class, every member's primitive kernel generator is positive.
- Descent: mutate at any k with `S_k < 2v_k` and transport v. The class is covered iff no coordinate ever drops to
  ≤ 0; descent then ends at a weak source.

**Measured coverage** (all-even entries):

| n | entries | covered |
|---|---|---|
| 3 | exhaustive, \|b\| ≤ 12 | 282/2196 = 12.8% |
| 5 | {0,±2,±4} | 1.4% |
| 5 | {±2,…,±8} | 5.1% |
| 7 | {0,±2,±4} | 0.7% |
| 7 | {±2,…,±8} | 1.7% |
| 9 | {±2,…,±8} | 0.4% |

- **n = 3:** covered ⇔ mutation-cyclic (BBH: weights ≥ 2 and C ≤ 4), which agrees on all 2196 quivers. So for even
  3-vertex quivers there is a complete dichotomy: mutation-acyclic, or covered by Theorem 3.
- **Even n:** corank 1 is impossible, so Theorem 3 covers nothing. Theorem 4 needs a singular matrix, which is rare.
- **Odd n:** coverage decays roughly like the chance that the kernel generator has constant sign.

## Corank and restoring groups (`improved-gadget-3.txt` lines 3148–4300), coordinator review 2026-11-30
Numerics: `corank_checks.py`, all pass.
- **Flat directed cycles.** For n = 5–9 the flat orbit sizes are 11, 18, 29, 47, 76, the Lucas numbers, as claimed.
  The 4-cycle has 6 states, restoring flat words are powers of Tang's word T = 1324, and the pair-sum matrix
  `[[3,2],[−2,−1]]` is right.
  - The zero-charge invariant `H_M` checks out (3000 random rows).
  - The drift is right too: Tang's rows give F_fg = 8n (40 after T⁵).
- **Markov register.** Anchor-row decidability, with the stabilizer of a nonzero row trivial or cyclic (uses the
  GadgetMin plateau classification). Plausible.
- **Initially flat systems.** The components are weight-2 directed cycles; flat-only reachability is decidable via
  integer lattice membership. Plausible.
- **Kernel determination (strict).** Restoring words that agree on v agree on every frozen extension, by strict
  normalization. Plausible; it's the same mechanism as KDesc. Hence the restoring group embeds in GL_r(ℤ), r = corank.
- **Corank 2: virtually cyclic restoring groups**, via the pointed orbit cone with two boundary rays. Plausible. The
  weight-4 4-cycle example is checked: `R_T = [[−1,4],[−4,15]]`, (1,1) → (3,11) → (41,153) → (571,2131) → (7953,29681).
- **Corank 3.** The Sym² representation of ⟨[[1,4],[0,1]], [[1,0],[4,1]]⟩ keeps `R_g v ≥ (1,1,2)` on 3000 random
  words. Context (coordinator): F₂ × F₂ needs GL₄. Subgroup membership is undecidable in SL(4,ℤ) (Mikhailova) and a
  long-standing open problem in SL(3,ℤ). So corank 3 sits exactly at a famous open problem.
- **Caveat.** These are statements about restoring words for a *fixed* principal matrix under strict or flat
  hypotheses, not about unrestricted mutation equivalence. The new facts are now in `PROVER-PROMPT-DECIDE.md`
  (F9–F11, D6).

## Corank-3 free-group register (`improved-gadget-3.txt` lines 4301–4797), coordinator review 2026-11-30
Numerics: `register5_check.py`, all pass.
- **The quiver.** `P = [[0,0,6,6,−6],[0,0,−6,−6,6],[−6,6,0,0,0],[−6,6,0,0,0],[6,−6,0,0,0]]`: corank 3, kernel
  `(x,x,y,z,y+z)`, `v₀ = (1,1,1,1,2)`, strict budgets.
- **The moves.** The pair moves A = 12, B = 35, C = 45, each followed by its swap, restore P. The labelled words
  `w_U = 12351235` and `w_V = 12451245` restore P and give exactly the `R_U`, `R_V` claimed, both of determinant 1.
  - Transported v₀: (379,379,2209,1,2210) and (379,379,1,2209,2210).
  - The Gram matrix of A, BAB, CAC is 2 on the diagonal and −34 off it.
  - The invariant form takes the value −16 at (1,1,1).
  - No identity among 3000 random reduced words.
- **Paper-level, plausible:**
  - freeness, by ping-pong on `p_i = α_iᵀDt`;
  - the full classification `𝒢(P) ≅ F₂` (labelled), with `(C₂*C₂*C₂) ⋊ S₃` when relabelling is allowed;
  - the family with k + 3 vertices, corank k + 1, realizing F_k.
- **Threshold.** Nonabelian strict restoring dynamics needs corank ≥ 3 (by the corank-2 theorem), and corank 3 is
  achieved with 5 vertices. Two disjoint copies give F₂ × F₂ at 10 vertices, corank 6.
- **Relevance.** This makes the undecidable direction of Target A in `PROVER-PROMPT-DECIDE.md` look more plausible.
  The prompt's D6 is updated.

## Target A resolved: undecidable even with strictly positive kernel vectors (`prover logs 33.txt`), review 2026-11-30
- **Claim.** There is a fixed all-even B with a strictly positive kernel vector and strict budgets at every vertex such
  that `{B* : B* ~ B}` is undecidable.
- **Construction.**
  - Tang's controls (two per site, opposite rows), with frame, marker and negative-copy coefficient rows, so all row
    sums are zero.
  - Scale each coefficient f by a distinct prime p_f.
  - Attach two heavy oriented triangles to each f, of weight 2p_f q_{fh}.
  - The kernel vector is `Λ⁻¹𝟏`, extended to the triangles.
- **Soundness.**
  - Row gcds fix every coefficient and each triangle's private pair.
  - In the normalized reverse word, the private-vertex kernel equations give `y_f = y_a = y_b`, so those vertices have
    budget ≥ H·y > 2y and never decrease: only controls mutate.
  - What's left is Tang's site extraction (markers) and the row lemma (Novikov–Boone → involution generators →
    Mikhailova subgroup → reflections on M₂ → block moves).
- **Checks (`targetA_check.py`, 40 random instances, all pass).**
  - Zero row sums.
  - A block move restores P, the markers, the negative copies and the coefficient block, and moves the frames by
    σ_{i+}σ_{i−}.
  - The scaled matrix with triangles has a positive integer kernel vector, strict budgets, and is all-even.
  - Coefficient gcds are exactly 2p_f.
  - Block moves lift with the triangles intact.
  - The paper argument mirrors our formalized Tang proof (Normalize, Prop 5.1 extraction, Frame/RowOrbit). Plausible.
- **Consequences.**
  - The frontier is corank: corank 1 is decidable (KDesc, Theorem 3); large corank is undecidable.
  - `PROVER-PROMPT-DECIDE.md` is updated: D7 records this, and Target A is now corank exactly 2.
- **FORMALIZED (2026-11-30, `KLR/StrictPos.lean`, `Tang/StrictPos*.lean`): `strictPos_undecidable` at N = 264 (one triangle per coefficient, weight 16p_f), `strictSource_undecidable` in KDesc language.** Original plan — a companion to `kdDecide_iff`:
  `∃ B₀ v, AllEven B₀ ∧ (∀ i, 0 < v i) ∧ B₀ *ᵥ v = 0 ∧ (∀ k, 2 v k < budget B₀ v k) ∧ ¬ ComputablePred (MutEquiv B₀ ·)`,
  built on SC2:
  - add negative copies of the 4 data rows. SC2's data–data block F is nonzero (entries ≈ 1.7·10⁸), so the copies
    need a compatible block, e.g. `[[F, −F], [−F, F]]`, which keeps the coefficient row sums at zero. Check that the
    SC2 soundness proof tolerates this;
  - add prime scaling, plus one or two heavy triangles per coefficient;
  - prove the triangle-exclusion lemma.
  This gives roughly 260–280 vertices for KLR.

## Resource laws (`improved-gadget-3.txt` lines 4798–6185), review 2026-11-30 (paper-level, plausible)
- **Integral-cone theorem.** A faithful F₂^t inside GL_d(ℤ) that preserves a proper cone has d ≥ 3t.
  - Key lemma: a non-virtually-solvable subgroup of SL₂ with discrete real traces has an element of trace < −2.
  - A dominant negative eigenvalue would contradict pointedness.
  - So corank ≥ 3t for strict restoring groups containing F₂^t.
- **Rank two.** The restoring group is π₁ of the graph of states and commuting panels, hence free. Subgroup membership
  is decidable (Stallings).
- **Cube complex.** The restoring group acts freely on a CAT(0) cube complex, so it is torsion-free; in corank 2 it is
  trivial or ℤ.
- **Rank theorem.** ℤ^t in the restoring group gives an induced matching of size t in some mutation-equivalent quiver,
  so rank ≥ 2t (Woodhouse's generalized axis theorem, plus the convex hull of a product and a flag-link lemma).
  Hence n_min(F₂^t) = 5t, attained by disjoint 5-vertex registers.
- The 5-vertex register words and kernel matrices were rechecked in `register5_check.py`. Added to
  `PROVER-PROMPT-DECIDE.md` as F12 and as a line in F10.

## Rank-four structure (`improved-gadget-3.txt` lines 6186–7206), review 2026-11-30
- **Connected 11-vertex F₂ × F₂ register, verified** (`register11_check.py`). Two copies of P₅ joined by a vertex with
  row r = (0,0,6,6,−6) to each. Rank 4, corank 7, connected.
  - v = (1,2,2,2,4,1,2,2,2,4,1) with strict budgets.
  - All four words (12351235, 12451245 and their shifted copies) restore P₁₁.
  - The kernel transport of U₁ is the expected R_U.
- **Paper-level, plausible:**
  - **Hyperplanes.** Rank-4 hyperplane stabilizers are free: motion along a k-hyperplane stays inside z_k^⊥, which
    has rank ≤ 2, so the rank-2 panel graph applies.
  - **ℤ² separation.** ℤ² subgroups separate onto orthogonal rank-2 supports, each restoring independently (a Schur
    complement argument).
  - **Local corank.** r_T ≥ 3 for a faithful F₂ supported on T.
  - **Label trees.** Collapse every hyperplane not labelled k to get a tree T_k. Edge stabilizers are free, so two
    commuting F₂ factors cannot both act hyperbolically on one T_k. A simultaneous reduction then gives a convex
    product with orthogonal supports.
  - **Consequences:** the connected minimum for F₂ × F₂ is exactly 11, and centralizers of finitely generated
    non-virtually-abelian subgroups are free.
- None of this changes the undecidability bounds; the prover lists "synchronization" (enforcing an undecidable
  subgroup) as still open.

## Synchronization obstructions (`improved-gadget-3.txt` lines 7207–8383), review 2026-11-30 (paper-level)
- **Passive controllers.** Registers can only write *additive* records (in Alt_C(ℤ)) into a non-mutated controller
  block, so a passive plane can't enforce nonabelian constraints.
- **Coxeter embedding.** Record each mutation as (index, its row mod sign). This embeds the strict restoring group in
  a right-angled Coxeter group, and the reachable words form a convex subgraph. That's consistent with
  Haglund–Wise-type specialness of the labelled cube complex.
- **Abelian coupling decomposition.** After a basepoint change, the group is {(g_j) ∈ ∏ G_j : Σ Δ_j(g_j) = 0}, with the
  G_j on disjoint supports.
- **Fiber-product obstruction.** A fiber product M = {(a,b) : π(a) = π(b)} with E = F₂/N nonabelian cannot be the
  *entire* labelled restoring group of any all-even strict matrix, at any rank.
  - Undecidability therefore has to come from a *non-faithful* action on data rows: an invisible kernel. That is what
    Tang's construction and the Target-A construction do, so it's consistent.
- **Connected minimum.** n_min^connected(F₂^t) = 5t + 1 for t ≥ 2.

## Busy-Beaver corollary — FORMALIZED (2026-11-30, `KDesc/BusyBeaver.lean`, `KLR/BusyBeaver.lean`)
`not_computable_length_bound` / `not_computable_weight_bound` (generic, any B₀ with undecidable class);
`klr_mutation_distance_not_computably_bounded`, `klr_mutation_weight_not_computably_bounded` (klrSource, 244);
`strictSource_264_not_computably_bounded` (strict source, 264). Proof: bounded-length search is computable
(`computablePred_within`); boxed paths shorten to length ≤ (2M+1)^(n²) by pigeonhole (`shorten`, `within_of_bounded`).

## Invisible kernels and spectra (`improved-gadget-3.txt` lines 8384–9946), review 2026-11-30
- **Verified numerically:**
  - **Polygon-area invariant** (`polygon_check.py`, 5,639/5,639 random rank-2 instances, n = 3..7, arbitrary
    rational kernel vectors). Realize P_ij = det(z_i, z_j); then Q_P(u) = Σu_i² − Σ_{i≺j (angular)} P_ij u_i u_j is
    invariant under mutation with kernel transport. For n = 3 this is the Markov constant a² + b² + c² − abc.
    (A first run showed failures; they came from a bug in the test, which drew non-kernel vectors. Fixed.)
  - **12-vertex rank-4 quiver P₃ = [[0, A⊗D], [−Aᵀ⊗D, 0]]** (`rank4_spectral_check.py`), with A_ij = 4(i−j): corank 8,
    P𝟏 = 0, strict budgets.
    - T = (all left)(all right) restores P. Its characteristic polynomial on the pair-constant subspace is
      (λ²−62λ+1)(λ⁴−124λ³+774λ²−124λ+1), exactly as claimed: 3 expanding eigenvalues at rank 4.
    - The 24-mutation pair word w = (1,2,5,6,2,3,6,4,3,1,4,5) restores P, with characteristic polynomial
      λ⁶−69766λ⁵−125283825λ⁴−268337940λ³−… exactly as claimed: two *negative* expanding eigenvalues.
- **Paper-level, plausible:**
  - **Invisible-kernel law:** a positive, cone-preserving lift of the irreducible fiber-product action needs a
    faithful hidden part, giving 7 dimensions abstractly.
  - Q_P is positive definite on a subspace of dimension ≥ r − 1, so a rank-2 restoring transport has at most one
    expanding eigenvalue. Hence rank-2 supports (and two orthogonal ones at rank 4) can't realize the fiber-product
    quotient.
  - The family P_m (4m vertices, rank 4) has m expanding eigenvalues, so spectral complexity is not bounded by rank.

## Toward a compact invisible-kernel register (`improved-gadget-3.txt` lines 9947–10970), review 2026-11-30
- **14-vertex amplified register, verified** (`register14_check.py`). P = [[0, A⊗D], [−Aᵀ⊗D, 0]] with
  A = [[0,−10,6,8],[10,0,−6,−8],[−10,10,0,0]]: rank 4, corank 10, all even, P𝟏 = 0, minimum budget 12.
  - The word 1..14 restores P.
  - On the 7-dimensional pair-constant space its characteristic polynomial is (λ+1)(λ²−398λ+1)(λ²−98λ+1)², exactly as
    claimed: a dominant "hidden" mode and a repeated "visible" expanding eigenvalue 49 + 20√6.
- **Paper-level:**
  - **Neutral-dimension obstruction:** effective dimensions need opposite-column pairs.
  - **Parity-rank theorem:** Tang's signed doubling can't be compressed (mod 2).
  - **Finite-index irreducibility.**
  - **Anisotropy obstruction.** The register's visible quadratic form is anisotropic over ℚ (infinite descent), so it
    has no unipotent isometries. The prover then gives a repaired 14-vertex quiver whose visible space is 2×2 matrices.
- **Still open:** the repeated eigenvalue has to be *negative* inside the invariant quotient. So no new
  undecidability bound yet.

## Deliberate invisible relations (`improved-gadget-3.txt` lines 10971–11970), review 2026-11-30
- **14-vertex three-batch quiver:** labelled restoring group exactly F₃, acting faithfully on the visible
  determinant-form space (paper-level).
- **16-vertex four-batch quiver, verified** (`register16_check.py`). P = E ⊗ [[1,−1],[−1,1]], where E is built from
  the rank-2 matrices A and B; rank 4, corank 12, P𝟏 = 0, minimum budget 24.
  - The word (1..8)(1..8) = 𝒜ℬ𝒜ℬ restores P, acts as the **identity on the visible space**, and sends hidden
    (1,1,1,1) to (5161, 61513, 1, 1), exactly as claimed. That's a genuine invisible relation, (𝒜ℬ)² = 1 visibly but
    not on the hidden space.
  - Paper-level:
    - independent left and right multiplication on 2×2 matrices;
    - hidden stabilizer F₉;
    - exact visible image F₃ ×_ℤ F₃, a fiber product over the abelian quotient ℤ, so still decidable.
- **24-vertex ordinary-quiver version** (4 data + 4 marker rows), verified: QP = 0, Q𝟏 = 0, full corank 4.
  Self-freezing argument as in SC2.
- **Significance.** This is the first compact mutation system that "forgets" relations in the way the
  undecidability strategy needs. What's missing is replacing the quotient ℤ by a group with undecidable word problem.

## Queue (user-approved 2026-11-30), in order
1. **C-matrix dichotomy.** For klrSource: ¬(seed membership decidable ∧ C-matrices computably bounded).
2. **Tropical orbit undecidability** for the cluster modular group acting on frozen (coefficient) rows of rectangular
   extended matrices, plus the "not computably bounded" twin. Reuses `Reach5` / `RowOrbit` and Tang's chain.
3. **Polygon-area invariant** for rank-2 quivers, after the novelty check.
4. **Stage-3 re-audit** of the two-row flag argument (see the 18-vertex section). If it holds, formalize stage 3 (4m + 2).

Held:
- the cone theorem (perhaps its t = 1 case first);
- the RACG embedding (via Tits' word-problem solution rather than CAT(0)).
- **Novelty check for the polygon invariant** (2026-11-30, two quick web searches): no hit.
  - The closest work is the BBH Markov invariant (3 vertices), Grabowski's gradings (our kernel vector *is* a grading,
    so Q_P is a mutation-invariant quadratic function of the grading), Casals' δ-invariant, Seven's quadratic forms
    over F₂, and Chen–Li's rank-2 cluster algebras (2 mutable vertices, a different meaning of "rank 2").
  - It's plausibly new, but cite these, and ideally ask an expert before claiming novelty.

## 18-vertex ordinary quiver; rank-4 batch obstruction (`improved-gadget-3.txt` lines 11971–12467), review 2026-11-30
- **Verified** (`register18_check.py`). det E = 429981696; corank P 8; full rank 12; v = (𝟏₁₆, 0, 0) ∈ ker B;
  minimum budget 72; all even.
  - 𝒜ℬ𝒜ℬ restores everything, data rows included (identity).
  - 𝒟𝒜ℬ𝒞 restores the principal and data–data blocks and sends the data rows to exactly the claimed
    pure-left-multiplication rows, (2,−2,4,−4,0,0,−10,10) and (4,−4,10,−10,2,−2,−24,24).
  - ℬ𝒜𝒟𝒞 also restores.
- **Paper-level:**
  - the rank-4 batch obstruction (m ≥ 5 normals impossible at rank 4, mod-2 types);
  - the **two-row rigidity lemma** (the flag argument);
  - self-freezing of the two data rows.
- **Coordinator note: re-audit the stage-3 flag argument.**
  - The lemma is the same flag argument our stage-3 agent rejected ("only works in dimension 4").
  - Re-reading it: if τ (+1 on W, −1 on V) is an isometry of an invariant form, W ⊥ V, the form is nondegenerate on
    V, and L ⊂ V ∩ h⁻¹V is maximal isotropic in both, then L^⊥ = W ⊕ L = h⁻¹W ⊕ L. Both τ and τ′ = h⁻¹τh then act as
    −1 on L, +1 on L^⊥/L and −1 on the top quotient, so g = τ′τ is unipotent *regardless of the dimension of W*.
  - If that is right in the stage-3 setting (U = Sym ⊕ f(V) with B = Λ⁻¹ ⊕ 2·bil), the stage-3 objection may have
    been mistaken. The remaining gap would be whether the two-row hypothesis really gives hL ⊆ S there.
  - **Queued: a careful re-audit** (could unblock 4m + 2).

## Selector theory, 18 → 19 → 23 vertices (`improved-gadget-3.txt` lines 12468–15190), read in full 2026-11-30
These lines had been summarized in the wiki only; this is the full review.

**Restrictions on selectors** [paper]. Setting: the 18-vertex register's hidden form H has signature (3,1); the visible
form is the determinant form, (2,2).
- *Single hidden direction.* Selector rows must be fixed by the accepted group. If its visible image contains F₂, then
  the nonzero hidden restrictions are all proportional to one **spacelike** covector:
  - fixing a timelike vector gives a finite group;
  - fixing a null vector gives a virtually solvable group;
  - fixing two independent vectors gives a virtually abelian group.
- *No visible selectors.* The fiber product M ⊇ N × N is Zariski dense in SL₂ × SL₂. So fixed visible covectors,
  invariant tensors and polynomial identities can't single it out.
- *No saturated selection.* Accepting all of ρ_v⁻¹(M) forces the invisible kernel N₀ to fix the selector, and the
  hidden representation is irreducible, so the hidden restriction is 0.
- *Zero-mean markers record nothing.* A marker row (c, −c) on each pair has frozen corrections that telescope:
  F_final − F_init = (d_final − d_init)·b with b = H_v⁻¹k, where k_i = |c_{i,+}| − |c_{i,−}|. So it's a function of
  the visible endpoint (prover: 200 exact tests). Recorded as invariant C11 in the wiki.

**Small selectors; 19-vertex cyclic selector** [paper + the prover's exact checks].
- If max|q_i| < 9·min_{q_i≠0}|q_i|, the stabilizer is generated by the zero coordinates.
- q = (1,0,−1,0) then gives the labelled group ⟨(BD)²⟩ ≅ ℤ, a 16-mutation word with visible block [[−3,4],[−4,5]].
- This covers all 83,520 selectors with entries in [−8, 8].

**Stabilizer algorithms.**
1. The first version is a Morse-lemma bound: correct, but the constant is impractical.
2. It was replaced by the **escape-state algorithm** (exact, integer-only):
   - escape states (one coordinate opposite in sign to all the others and strictly smaller in magnitude) never return;
   - for p = (1,1,1,1), every pw is an escape state with ratios in [17, 60];
   - the non-escape orbit therefore satisfies ‖qw‖∞ ≤ 61B, with B² = (541/10)(D + b²/d).

   Our `selector_graph_check.py` uses this criterion.

**Four-state selector q = (0, 1, −666, 0)** [paper].
- Stab ≅ C₂*C₂*C₂*C₂ (generators A, D, BACAB, BDCDB). Mod-18 parity makes it labelled F₉.
- The visible image is the graph of an automorphism of C₂ * ℤ: a nonabelian but fully synchronized computation.

**History lattice** [paper + the prover's exact checks].
- In the 19-vertex quiver with that selector, invisible loops shift the two data–selector entries.
- The complete lattice of shifts is exactly 32ℤ × 16ℤ, proved by a mod-4 commutation argument.
- So the register corrects itself with no gadget vertices. This is the first instance of the internal-correction idea
  used in the 35–59 constructions.

**Search for a selector with independent nonabelian factors** [num, the prover's; no counterexample].
- *Forward search.* 17,580 selectors, built from triples of conjugated normals, each with an exact stabilizer. Every
  one had at least one visible projection injective or abelian. This motivated the **single-selector rigidity
  conjecture** for these weights; it is still open.
- *Reverse search.* A one-sided word w (visible action (g, 1)) admits a selector iff det(S_w − I) = 0. Facts proved:
  - every such word uses all four batch labels (each 3-label subgroup has an automorphism-graph image);
  - every label occurs an even number of times (the off-diagonal entries of H are ≡ 0 mod 3, so S_w ≡ −I mod 3 for
    all-odd counts);
  - an exhaustive search through length 18 (145M words, 1.6M of them one-sided, exact mod-p test) found none, so any
    such word has length ≥ 20.
  - The test uses 2·det(S − I) = 4 − 4a + a² − b with a = tr S and b = tr S², which holds for reciprocal 4×4 char polys
    **[num, mine: `pfaffian_selector_check.py`]**.
- *One word gives ℤ².* A one-sided w with det(S_w − I) = 0 has a 2-dimensional fixed space, so there is a selector
  with q_A = 0 fixing both w and AwA. The conjecture is equivalent to "no selected group contains F₂ × F₂".

**Engineered weights: the Pfaffian trick.**
- For a 4-letter sweep, S_w = −(Uᵀ)⁻¹U where H = U + Uᵀ, so det(S_w + I) = Pf(Uᵀ − U)².
- For DABC: c_DA·c_BC − c_DB·c_AC + c_DC·c_AB = 0. The choice (18, 30, 24) works because 18² + 24² = 30².
- **[num, mine]:**
  - dim ker(S_w + I) = 2;
  - χ(S_w) = (λ+1)²(λ² − 242062λ + 1);
  - χ(S_{w²}) = (λ−1)²(λ² − 58594011842λ + 1);
  - q = (0, −1480, 77, 3) satisfies qS_w = −q;
  - the Pfaffian criterion agrees in 400/400 random weight choices.
- The resulting 19-vertex quiver has stabilizer C₂*C₂*ℤ (labelled F₃), with visible image exactly
  {X ↦ GᵃXGᵇ : a ≡ b mod 2} ≅ ℤ². This refutes the *spectral* conjecture for redesigned weights.
- Another 9,918 Pfaffian weight choices (39,672 selectors) gave no independent nonabelian projections.

**Extension lemma → 23 vertices.**
- If w sends q to −q, appending a batch with a zero selector coordinate keeps w² in the stabilizer.
- A fifth batch E, visibly a duplicate of D, gives F₂ × F₂ (generators G₁ = [[5,12],[12,29]] and G₂ = [[29,12],[12,5]]).
- Stab ≅ C₂*C₂*C₂*ℤ (9 states), labelled F₇.
- The visible image is the twisted fiber product over ℤ * C₂ = ⟨T, G | G²⟩, the seed of the shared-cycle
  construction.
- Correction loops Z₁–Z₄ give 16ℤ².
- **[num, ours]:** `register23_check.py`; `selector_graph_check.py` gave an 8-state core, where the prover counts 9
  (likely including a dead-end/reject state).

## Selector stabilizer check (23-vertex quiver), coordinator 2026-11-30 (`selector_graph_check.py`)
- **Convention.** Under the row action (q S_i)_j = q_j − q_i H_ij, DABC sends (q,0) to (−q, 1034), matching the
  extension lemma, so (DABC)² fixes the selector.
- **Core.** The Stallings core of the orbit Schreier graph of q* = (0,−1480,77,3,0), truncated at |entries| ≤ 10⁷
  then leaf-pruned, has 8 vertices, 8 edges, 3 loops and cycle rank 1. So the normalized stabilizer is
  **C₂ * C₂ * C₂ * ℤ**, as claimed.
- **8 versus 9 states.** The prover's "nine states" likely counts a recognizer's reject state; the group structure
  agrees.

## Undecidable selector architecture: 59 → 47 vertices (`improved-gadget-3.txt` lines 15191–18325), review 2026-11-30
- **Shared-cycle selector.** Each helper batch A_g adds a selector-preserving cycle (DA_gBC)², which imposes
  [g, G₋₁] = [g, G₀] = [g, G₁] = 1 and θ(g) = g⁻¹ in the common quotient. With helpers g_i = R̃_i, an undecidable
  presentation gives **N = 4r + 23 (59 for r = 9)**.
- **Relator packing.** Use t commuting copies (infrastructure a^{2t}, [b, aⁱ b a⁻ⁱ]), with each helper carrying
  t conjugated relators: **N(r,t) = 23 + 4(t + ⌈r/t⌉), giving 47 for r = 9, t = 3**. Asymptotically 23 + 8√r.
- **Dependencies (all unverified):**
  - Ol'shanskii's CEP, used **twice** (free subgroups with CEP in virtually free groups);
  - the selector soundness chain: dynamic freezing of 3 data vertices, pair extraction, the two-row flag argument,
    internal correction loops, relabelling;
  - the numerical hard-group matrix was not materialized.
  
  The prover's sample instances (with generic normals, not real relators) check selector cores of 44 and 32 states.
- **Route to verification:** replace both CEP uses by explicit free-product C′(1/6) small cancellation (our
  `SmallCancel/` target), and re-audit the two-row flag argument (queued). Prover prompt:
  `docs/size-reduction/PROVER-PROMPT-CEPFREE-35.md` (the 47 version is in `old/`).

### Continued (read in full, 2026-11-30)
- **Recursive packing → 43.** A packed helper can carry the *infrastructure* relators of the next layer, so the
  capacity squares per helper (M ↦ M²). N(r) = 35 + 4⌈log₂log₂ r⌉, which is 43 for r = 9.
  - Uses CEP at 3 nested levels.
  - The prover's 43-vertex sample: selector core of 28 states, (∗₁₃C₂) * F₆; 4 correction loops verified.
- **Octahedral initializer → 39 (conditional).** With K = ⟨b⟩ * S₄, two helpers [h, b] and [b, rbr⁻¹] give three
  commuting copies, since the auxiliary quotient is (F₂)³ ⋊ S₄, a RAAG on K₂,₂,₂.
  - It's blocked: S₄ doesn't embed in J = (ℤ * C₂) ⋊ C₂, whose finite subgroups have order ≤ 4.
  - Also proved [paper]: cyclic initializers need ≥ t − 1 commutation helpers.
- **Period-two rigidity [checked by me: it's Minkowski's lemma].** The proof is sound: L = U ∩ ℤ^m is saturated, so
  S_w ≡ I (mod 2) on L, and Γ(4) is torsion-free. The hidden reflections are ≡ I (mod 2). So any selector orbit under a fixed word
  w has period 1 or 2, and for even-batch words a stabilizer is closed under roots.
- **35 vertices via a 3-relator universal group.** Ren's November 2026 preprint (hexagonmath 2611.00112, "Three-Relator
  Universal Group, Four-Relator Adian–Rabin Family, …") reportedly has 2 generators, 3 relators and a Lean
  formalization. The shared-cycle construction then needs only 3 relator helpers: N = 4·3 + 23 = **35**, with a
  **single** CEP use and no packing.
  - The prover corrected a transcription error in its own earlier transition table.
  - Its 20-state selector certificate has 840 symbolic escape inequalities (s > 3401/162).
  - A 35-vertex sample was checked by the prover: ranks, QP = 0, 4 correction loops.
- **Consequence for OUR verified pipeline.** If Ren's group can be imported as KLR was, SC2 uses m = 6(r+1)
  reflections (KLR: 60 → 244, Collatz: 48 → 196). For r = 3, that's m = 24 and N = 4m + 4 = **100 vertices with no new
  theory**. With small cancellation it's 3(r+1) = 12 normals, giving **52**; stage 3 (4m + 2) would give 98. **Queued: a Ren-import investigation.** The KLR repo is unchanged at fb4a401, so the Lean code must live
  elsewhere.

## Four-batch baseline, 23 → 19 vertices (`improved-gadget-3.txt` lines 18326–18890), review 2026-11-30
**Construction.**
- The fifth batch E is replaced by conjugated reflections that fix the selector.
- Hidden weights C_h = [[0,12,30,14],[12,0,12,12],[30,12,0,30],[14,12,30,0]] and selector q = (0, 1, −372, 0).
  Stab ≅ C₂^{*4}, generated by A, D, L = BACAB and M = BDCDB.
- Visible normals I, J, G⁻¹, T with T = [[1,−4],[0,1]] and G = JTJ⁻¹T⁻¹ = [[1,4],[4,17]]. The conjugated normals are
  L ~ G and M ~ T⁻²G⁻¹.
- The common quotient is **E₄ = ⟨T, G | [T², G]⟩**, from θ(h)h = [T², G]. It's nonabelian, but its word problem is
  decidable (ℤ *_{2ℤ} ℤ²).

**[num, mine: `baseline19_check.py`]:**
- 4 non-escape states with exactly the prover's table;
- G and both conjugated normals;
- Γ, with det Γ = 4096;
- E skew with det E = 1,534,132,224;
- every |E_ij| = ½[[c−Γ, c+Γ],[c+Γ, c−Γ]];
- zero selector charge for the kernel column (40, 372, 1, 40).

The escape lemma only needs weights ≥ 2; the minimum here is 12.

**Prover-only checks:**
- pure-factor words U = p² with p = AM(AD)²AL (128 mutations) and V = AUA, acting by X ↦ XR² and X ↦ R⁻²X with
  R = [[481,2048],[128,545]];
- 5 invisible loops giving the correction lattice **64ℤ × 16ℤ**;
- a divisibility proof that every selected word's correction lies in that lattice.

**Extension to k helpers.**
- Zero-coordinate batches A₀, …, D share B and C, with selector q_B = 1 and q_C = −f − pq. That gives k + 2 states and
  selected generators i and BiCiB.
- 3 helpers would give **31 vertices**.
- The helper g contributes normals g and h_g = α(g)⁻¹Gα(g)⁻¹, where α(g) = JgJ⁻¹. The quotient is
  E(g₁..g_r) = ⟨T, G | [T², G], θ(g_i)g_i, θ(h_{g_i})h_{g_i}⟩.
- **Gap (the prover's own):** these relations don't force g to be central. For example, g = TGT⁻¹ in the further
  quotient T² = G² = 1 satisfies both relations but doesn't commute with G. So the 35-vertex reduction doesn't
  transfer, and **31 is open**: can some g₁, g₂, g₃ make E(g₁, g₂, g₃) undecidable?

## 31 → 27 vertices: programmable norm relations (`improved-gadget-3.txt` lines 18891–22951), review 2026-12-01 (read in full)
**Mutation side** [paper + the prover's exact checks].
- *Selector theorem for k helpers on the four-batch baseline.* k + 2 states and Stab ≅ ∗_{2k}C₂. With scale s (p = 12s,
  q = 30s, f = 12s, tagged c_ij), arbitrarily large helper normals are fine.
- *Correction lattice at large scale.* The five loops have exact linear-in-s shifts. With s ≡ 1 mod 2·Res(D₁₂, D₂₃),
  they still generate 64ℤ × 16ℤ, and every helper's corrections lie in that lattice.
- *Full-rank correction lemma.* A full-rank lattice suffices, since finitely many target classes give a
  finite-query (truth-table) reduction, and that is enough for undecidability.
- *Conditional theorem.* If E(g₁,g₂,g₃) = ⟨T,G | [T²,G], θ(g_i)g_i, θ(h_i)h_i⟩ is undecidable, then there is a
  31-vertex undecidable class. Since E_ab = ℤ², the target frame wX₁, wX₂ works directly.
- *Adjustable period.* Baseline normals I, JTʲ, −(JTʲ)⁻¹G(JTʲ)⁻¹, T give E_j = ⟨T,G | [T^{2j+2}, G]⟩ at no vertex
  cost. Period 4/6/12 correction loops were verified on 31-vertex samples.

**Obstructions** [paper; certificates checked by me in `perm_certificates_check.py`].
- *8-point model* T ↦ (78), G ↦ (1237)(4568). Every helper in [H_∞, H_∞] satisfies both norm relations, yet
  [G₁,[G₀,G_t]] ≠ 1 for period 2t with t odd. So derived-subgroup helpers can't build the raw packing positions.
  **[num, mine: exact]**
- *Degree-3 truncated algebra over 𝔽₅* (period 12, helpers G and [G₀,G_d]) with a 3-term functional certificate:
  [G₂,[G₀,G₆]] ≠ 1, extended to every helper in N_par.
- *Central extension.* Norm relators compatible with 𝒜_t lift trivially to central extensions, so norm relations can
  never force exact cross-copy commutation; only centrality is possible.
- *Infinite countermodel* K = ⟨x,y | [xy, yx]⟩ (an HNN of ℤ²; surjects onto a group containing F₂×F₂; contains no
  F₂×F₂ itself). The obstruction survives every finite derived depth.

**Positive results.**
- *Involution-separated packing* [paper]. η = Int(T)∘θ pairs the positions i ↔ 1−i, so a single helper g = pT packs
  r relators at period 4r, given the commuting-position infrastructure. A CEP auxiliary quotient makes the reverse
  direction work, conditionally.
- **27-vertex platform** [paper; algebra checked by me].
  - The period-4 baseline plus helpers G and G² impose [G_i, G_{i+1}^k G_{i−1}^k] = 1 for k = 1, 2.
  - Then L = ⟨a, c²bc⁻²⟩ and R = ⟨cd, c·cd·c⁻¹⟩ commute: a commutes with u₀, u₁; b′ commutes with
    c²u_{−1}c⁻² = u₁ and c²u_{−2}c⁻² = u₀.
  - Both are free, by mapping onto (F(a,b) × F(c,d)) ⋊ C₄. So **F₂ × F₂ sits in the common quotient**.
  - Prover's checks: a 27-vertex matrix, a 6-state selector, and full-rank corrections.
- *Helper decoupling* [paper]. The leaf depends on g only through α(g) mod N. So g ↦ g·r with r ∈ N′ = α(N) changes
  the root but not the leaf.
  - The achievable (root, leaf) pairs form a fiber product over S = F/(NN′), where ⟨a,b,c,d⟩_S ≅ F₃ × ℤ.
  - Dual-purpose helper g₁ = G·w·θ(w)⁻¹, with the 4-point certificate that its root relation is new **[num, mine]**.
- *Intersection theorem* [paper].
  - γ₃(R) ⊆ K, where K is the leaf-invisible image of N′.
  - Exactly, R/(K∩R) ≅ H₂ = ⟨u,v,z | z = [u,v] central, z² = 1⟩. Prover's certificates: a char-0 truncated algebra
    with an 8-term functional, and char-2 Gaussian elimination (rank 1154 → 1155).
  - Anti-invariant free generators exist, so one root imposes two centralizations: [x,y] ∈ Z(L) and [s,t] ∈ Z(R).

**Open (the prover's own).**
- Encode an undecidable presentation by centralizations of involutive norm words, keeping a hard-group embedding.
  That would give 27 (with the two infrastructure helpers alone) or 31.
- 35 remains the conditional bound, and everything still uses Ol'shanskii's CEP.

## Norm-only presentations and the selector-free architecture (`improved-gadget-3.txt` lines 22952–23976), review 2026-12-01 (read in full)
**Group theory** [paper; algebra checked by hand]. Write N(w) = θ(w)w, with θ inverting both generators.
- *Norm comparison.* If θ(x) = x⁻¹, then N(q) = N(xqx⁻¹) = 1 is equivalent to θ(q) = q⁻¹ together with [q, x²] = 1.
  So three norms per relator suffice. This is essentially Tang's centralization.
- **(r + 3)-norm theorem.**
  - Infrastructure: N(T⁴G), N(acd) and N(adc), with a = G, b = T²GT⁻², c = TGT⁻¹ and d = T⁻¹GT. These give
    [T⁴, G] = 1 and [L, R] = 1 for L = ⟨a, b⟩ and R = ⟨cd, dc⟩.
  - The involution η = Int(T)∘θ maps R into L.
  - Hence a single norm N(qT) = 1 forces q to be central in R, for any q ∈ R.
  - Reverse direction: choose H ⊆ R with Ol'shanskii's CEP in F(c,d) ⋊ ⟨exchange, inversion⟩, then use the auxiliary
    quotient (F(a,b) × F(c,d)) ⋊ C₄.
  - **[mine, by hand]:** N(T⁴G) ⇔ [T⁴, G] = 1; N(acd) ⇔ [a, cd] = 1; η(a, b, c, d) = (c⁻¹, d⁻¹, a⁻¹, b⁻¹); the
    centralization step. All correct.
- *Squares form.* The same groups can be presented as ⟨a, b, c | a² = b² = c² = 1, W_i² = 1⟩.
- *Lower bound* [paper]: in an independent-symbol model, 3r norms are necessary. The infrastructure escapes this model.

**Selector-free quiver** [paper + the prover's checks].
- Normals I, T, G, the three infrastructure norms, and q_iT, with two data vertices: N = 4(r + 6) + 2 = **4r + 26**,
  so **38** for Ren's group.
- No selector, no selector graph, and no frozen-block corrections (the two antisymmetric data rows have zero
  correction).
- Soundness: self-freezing, pair extraction, and the two-row isotropic-plane batch argument. That last one is the
  stage-3 argument still awaiting re-audit.
- Prover's checks: 50- and 38-vertex samples, with batch-by-batch mutation tests.

**Consequence for OUR verified pipeline (coordinator).**
- Our Tang/SC2 layer (`TWP`) uses (2k+4)(r+1) normals, which is 6(r+1) for two generators. Theorem J uses 3(r+1).
- The (r + 3)-norm theorem needs **r + 6** normals. In SC2 (4m + 4, with verified batch control) that gives
  **4r + 28**: Collatz **56** (now 100), KLR **64** (now 124), Ren **40** (now 52).
  - **Correction (the distance agent):** SC2 needs `Even m`, and m = r + 6 is odd for r = 7, 9, 3. Padding with a
    trivial-norm normal gives **Collatz 60, KLR 68, Ren 44**.
- Missing piece: replace the CEP choice of H ⊆ R = ⟨cd, dc⟩ by an explicit small-cancellation certificate.
  F(c,d) ⋊ ⟨inversion⟩ ≅ C₂*C₂*C₂, exactly the setting of our window certificates, with the exchange symmetry σ as an
  extra outer C₂ to handle, as θ was handled in Theorem J. **Candidate next target.**

## The five-norm problem (`improved-gadget-3.txt` lines 23977–24385), review 2026-12-01 (read in full)
- **No infrastructure norm can be dropped.** S₅/S₄ countermodels for each of the three deletions.
  **[num, mine: `five_norm_certificates_check.py`, exact, right-to-left composition]** All retained relations hold,
  the deleted one fails, and [cd, ab] matches the claimed permutation.
- **Quadratic-norm obstruction** [paper; free class-3 Lie algebra argument].
  - Keep periodicity and add one norm compatible with 𝒜.
  - If that norm's degree-2 component is nonzero, it can't force [D₀,[D₁,D₁]] = [D₁,[D₀,D₀]] = 1.
  - Reason: the cyclic translates span W of dimension ≤ 3, and for dim W = 1, 2, 3 at least 4, 4, 2 cubic directions
    survive, against only 3, 2, 1 available constraints.
- **Cubic candidate** w = [c,[d,a]]. Its norm's leading term is −[a,[c,d]] by Jacobi, so it gives derived
  centralization in every class-3 nilpotent model. **But it fails in the actual group:** with T = (1234),
  G = (243), θ(w)w = 1 but [a,[c,d]] = (12)(34). **[num, mine: exact]**
- **Improved two-helper platform.**
  - Helpers G and G⁻¹ (instead of G, G²) give [a, cd] = [a, dc] = 1, hence [⟨a,b⟩, ⟨cd,dc⟩] = 1.
  - η exchanges the two groups, so this gives exactly the involution-compatible infrastructure the single-norm encoding
    needs.
  - Not re-tested numerically by the prover.
- **Why Ren's periodicity trick doesn't transfer:** norms have zero exponent sums, so T^n = (packed product) can't be
  imposed directly.
- The five-norm (34) and 31/27 targets remain open. 35 stays the conditional bound; our verified target is 60/68 via
  the norm route.

## Programming kernels and the generalized leaf compiler (`improved-gadget-3.txt` lines 24386–27407), review 2026-12-01 (read in full)
Checks: `batch19_checks.py` (exact).
- **G, G⁻¹ infrastructure is an HNN extension** [paper]: P_H = ⟨L × R, c | c fixes M = ⟨ab, ba⟩, cVc⁻¹ = U⟩.
  - The exact-leaf programming kernel K satisfies **K ∩ (L × R) = 1** and **K ≅ F_∞** (Bass–Serre).
  - Any free H with [H, ηH] = 1 has H ∩ K = 1.
  - So exact-leaf programming is impossible with this infrastructure.
- **Odd-helper obstruction** [paper + their 278-helper check]: a central extension of 𝒜 by the cocycle
  ω = uv′ − vu′ survives all compatible odd-translation helpers but kills [a, cd] (coordinate 4).
- **Escape: preserve consequences, not words.**
  - With the enlarged kernel K₊ (relative to helper 1), the compatibility quotient's conjugate-generator subgroup is
    ℤ⁴ ⋊_Φ ℤ. **[num, mine: det Φ = 1, (Φ − I)² = 0.]**
  - **K₊ ∩ (L × R) = [L,L] × ker ε_R** [paper].
  - An explicit lift of [c,d] (60 letters) gives a 27-vertex numeric platform [their checks].
- **Third helper, two channels** [paper]: root qT and leaf σ(t)·a·s·T are independently programmable. The leaf law also
  prescribes the HNN conjugation csc⁻¹ (new instruction type). There is a logical-independence certificate in char 5/7
  truncated algebras, and a 31-vertex numeric sample (helper of 2,887 letters).
- **Generalized leaf compiler** [paper; uses Ol'shanskii CEP]: one spare root norm plus the generalized leaf centralizes
  an arbitrary q ∈ [D,D], with D = ⟨V, t²⟩.
  - So **two arbitrary relators fit at 31 vertices**.
  - Three relators fit at **35** via a tree-shaped selector (an alternative route to their conditional 35).
- **Obstructions** [paper]:
  - spare-root (κ(p)p ∈ M ⇒ κ(p)p = 1, via index support);
  - the original leaf alone is insufficient: **[num, mine: the S₄ model c = (34), d = (123) gives s = (13)(24),
    csc⁻¹ = τ(s) = (14)(23), [s,U] ≠ 1]**;
  - the square compiler gives only [q²,[D,D]] = 1, and the square can't be removed abstractly: **[num, mine: S₄,
    q = (13)(24)]**;
  - no single helper of the twisted-conjugation family gθ(x)⁻¹(da^±d⁻¹)x·n can supply both infrastructure relations
    (cubic Magnus invariant −2k(v+1)[X,[X,Y]]).
- **Our cross-reference (important).** Their soundness audit step C ("two data rows: the flag 0 ⊂ L₀ ⊂ L₀^⊥ ⊂ V makes
  h⁻¹ιhι unipotent") is the **same flag argument we showed invalid** (SELF-CANCEL.md, stage-3 check).
  - Their conclusion is right, though. Our **x₀-isotropy theorem** (`Tang/Stage3/Iso.lean`, `frame2_iff`) proves the
    two-row batch extraction correctly in our framework.
  - Their selector architecture would need the analogous argument.
- **Status:** their conditional 35 (Ren, CEP plus an unaudited selector chain) is now within 3 of our **verified 38**.
  Our norm route has 4r + 26 against their 4r + 27 for one helper per relator.
