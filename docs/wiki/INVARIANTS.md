# Invariants zoo

Quantities that mutation preserves, or that it moves in a controlled way, from the quiver-mutation project.

Status tags:
- **[Lean]**: machine-checked, with the theorem name.
- **[num]**: exact integer check, with the script in the repo.
- **[paper]**: proof sketch only, mostly from an external AI prover; not refereed.
- **[classical]**: standard, or from the literature.

Conventions: B is a skew-symmetric integer matrix, and μ_k is mutation at k. Write [x]₊ = max(x, 0) and
corr(x, y) = [x]₊[y]₊ − [−x]₊[−y]₊.

---

## A. Invariants of the matrix alone

| # | invariant | status | notes |
|---|---|---|---|
| A1 | **rank** (hence corank), **det**, **cokernel ℤⁿ/Bℤⁿ** (Smith form) | [Lean] `mutEquiv_rank`, `mutEquiv_det`, `mutEquiv_coker` (`Inv/Congruence.lean`) | mutation is a congruence by a unimodular matrix |
| A2 | **integral congruence class**, B′ = MBMᵀ with M ∈ GL_n(ℤ) | [Lean] `mutEquiv_congruence` (`Inv/Congruence.lean`), from `gmutate_eq_FT_mul_mul`, `Fmat_mul_self` (`Tang/GMat.lean`) | necessary, not sufficient. The earlier project found congruent but inequivalent pairs for the related unipotent-companion congruence (Fomin–Neville pair) |
| A3 | **"all entries even"** | [Lean] (used throughout `Tang/`) | each correction is a product of two even numbers |
| A4 | **the parity graph** Γ = {(i,j) : b_ij ≡ 2 (mod 4)}, for all-even B | [Lean] `parity_mutate`, `parity_mutEquiv` (`Inv/Parity.lean`; skew-symmetry not needed) | corrections are ≡ 0 (mod 4), and negation fixes residues mod 4 of even numbers. A flat vertex has Γ-degree 2 |
| A5 | **row gcd of each labelled vertex** | [Lean] `rowGcd_M7G_act`, `rowGcd_M7G_frozen` (`Tang/Q6Gen.lean`) and variants | mutation at k only adds multiples of b_ik to row i. This is how we identify data vertices after an unknown relabelling |
| A6 | **\|Pf\| of a principal 4×4 block, under mutation at its own vertices** | [Lean] `Jinv_gmutate_left/right` (`GadgetMin/TwoIndex.lean`) | `Jinv i j f g = b_ij b_fg + b_fj b_gi − b_fi b_gj` is that Pfaffian, and it flips sign under μ_i or μ_j. It's the engine of the proof that 4 is the minimum gadget size |
| A7 | **connectedness** | [Lean] `isConnected_of_mutateSeq_eq` (`ConnMut.lean`) | mutation never joins or splits components |
| A8 | **Markov constant** a² + b² + c² − abc of a 3-cycle | [Lean] `bbh_mutationCyclic_iff`, `bbh_markov_mutation_invariant`, `bbh_thm_1_2_5` (`BBH/`; all main theorems of Beineke–Brüstle–Hille) | C ≤ 4 with weights ≥ 2 ⇔ mutation-cyclic |
| A9 | **Casals' δ**: det of the symmetrization, mod 4 | [classical] (external) | not used by us; listed for completeness |

## B. Invariants with a transported kernel vector (a "grading")

Kernel transport: if Bv = 0, mutation at k sends v to v′ with v′_k = Σ_j [b_kj]₊ v_j − v_k, the other coordinates
unchanged. This is Grabowski's degree map in graded cluster algebras.

| # | invariant | status | notes |
|---|---|---|---|
| B1 | **kernel membership**: μ_k(B)·v′ = 0 | [Lean] `mulVec_gmutate_transport`, `run_mulVec` (`Tang/Normalize.lean`) | |
| B2 | **charge conservation**: q′·v′ = q·v for every frozen row q | [Lean] `run_mulVec` (Tang (4.2)), `ChargeInv` (`Tang/UnfreezeShared.lean`) | the reason frozen rows can't hide arbitrary data |
| B3 | **primitivity**; in corank 1, the transported vector is determined by the endpoint | [Lean] `KDesc/` (`kdDecide_iff`, `strictSource_unique`) | gives the unique strict source, hence decidability in corank 1 |
| B4 | **polygon-area invariant** (rank-2 B). Realize b_ij = det(z_i, z_j); then Q(u) = Σ u_i² − Σ_{i≺j, angular order} b_ij u_i u_j is invariant under mutation with transport, for *any* real kernel vector | [Lean] `polyQ_gmutateSeq`, `polyQ_posDef_codim_one`, `loop_card_expanding_le_one_of_rank` (`PolyArea/`; note `docs/formalization-survey/polyarea/NOTE.md`) | for n = 3 it is the Markov constant. Positive definite on a subspace of codimension ≤ 1, so a rank-2 loop has at most one expanding eigenvalue. **Possibly new**: no hit in a quick search (see `FLAT-DECIDABILITY.md`) |
| B5 | **survival of "positive kernel vector with weak budgets"** (S_k(B,v) ≥ 2v_k for all k) | [paper] (immediate from [Lean] `normalize`) + [num] coverage (`flat_coverage.py`) | it's never mutation-acyclic, so this is a certificate of *non*-mutation-acyclicity. For n = 3 it coincides exactly with BBH mutation-cyclicity |
| B6 | **monotonicity**, not an invariant: every word has a representative along which v never decreases | [Lean] `normalize`, `normalize_strict` | Tang's Lemma 4.1, the workhorse of every soundness proof |

## C. Invariants of local and restricted dynamics (gadgets, registers, frozen blocks)

| # | invariant | status | notes |
|---|---|---|---|
| C1 | **Schur complement of the frozen block**, F + QP⁻¹Qᵀ (principal block invertible); in general F − XPXᵀ when Q = XP | [Lean] (gadget form, via A6); [paper] (general) | so the frozen–frozen block holds no hidden memory: it's determined by the rest |
| C2 | **zero-charge 4-cycle invariant** H_M(u,v) = max(\|u−v\|, \|u+v\|−2M), under Tang's gadget word 1324 | [num] `corank_checks.py`; [paper] | forces periodic frozen rows. Meanwhile the frozen–frozen entry drifts linearly: F_fg = 8n for Tang's rows |
| C3 | **Markov register**: Φ(u,v) = 2(\|v\|−\|u+v\|, \|u+v\|−\|u\|, \|u\|−\|v\|) is injective up to sign, and the words 31 / 32 act as the free shears [[1,−2],[0,1]], [[1,0],[−2,1]] | [num] `ig3_check2.py` | a 3-vertex free-group register |
| C4 | **5-vertex register's Lorentzian form** 2x²+2y²+2z²−12xy−12xz+2yz (value −16 at the start) | [num] `register5_check.py` | signature (2,1). The two restoring words generate F₂ |
| C5 | **self-cancellation identities** Σuᵢ\|vᵢ\| = Σ\|uᵢ\|vᵢ = 0 ⇒ a complete block leaves b_fg unchanged | [num] (inline check, Collatz batch 11) | u = (2,−3,−1,4,−2), v = (−6,−4,2,3,5). Five coordinates are the minimum [paper] |
| C6 | **no zero-sum proper subset of the control vector** | [num] | any incomplete reflection becomes permanently visible (the escape invariant) |
| C7 | **mutation-count parity vector** in (ℤ/2)ⁿ, invariant under commutations and cancellations | [paper] | rules out hyperplane inversions in the cube complex |
| C8 | **gadget shift** δ ≡ 0 (mod 4), and independence of G_fg | [Lean] `GadgetMin/` | |
| C9 | **reflection products mod 4** are ≡ I or ≡ Smat by parity of length | [Lean] `neg_not_prod_refl` (`Tang/SC2Mod4.lean`) | excludes the "−L" case in stage 2 (corrects a prover claim) |
| C10 | **hidden batch reflections are ≡ I (mod 2)**, so selector orbits under one word have period ≤ 2, and even-batch stabilizers are closed under roots | [paper], argument checked (Minkowski) | the level-4 congruence subgroup is torsion-free |
| C11 | **zero-mean markers telescope**: a frozen row (c, −c) on each pair has frozen corrections F_final − F_init = (d_final − d_init)·b, with b = H_v⁻¹k and k_i = \|c_{i,+}\| − \|c_{i,−}\|. So a marker can't distinguish computations with the same visible endpoint | [paper] (the prover: 200 exact tests) | the corrections cancel within each batch |
| C12 | **history lattice**: in the 19-vertex selector quiver, the invisible shifts of the two data–selector entries form exactly 32ℤ × 16ℤ (16ℤ² in the 23–59-vertex selectors) | [paper] + the prover's exact checks | mod-4 commutation of the hidden and visible reflections |

## D. Group-level invariants used in the reductions

| # | invariant | status | notes |
|---|---|---|---|
| D1 | **lattice-area discrepancy** A(left) − A(right) = c_{UV} for reflection words over {I, U, V, UV} | [paper]; [num] BFS confirms 4mn for small cases (`docs/collatz/distance18_check.py`) | gives exact distance 16mn in the 18-vertex family (conditional on two-row extraction) |
| D2 | **subgroup word length** \|b_n\|_H = 2δ(n)+1 in H = ⟨b₁, t, s⟩ | [Lean] `hlen_bb_ge` (distance D3; chain in `Collatz/DistanceMain.lean`) | δ is the undirected Collatz distance to 1 |
| D3 | **affine isometric action / translation norm**: acceptance cost of [c, b_n] ≥ 2δ(n)+1 | [Lean] `refl_len_ge_collatz` (distance D4); end result `collatz_distance_lower` (≥ 8T(n) − 4 mutations) | quasimorphism-flavoured, built from a truncated word-length function |
| D4 | **exponent sums** (abelianization) | [classical] | used in stage-3 membership and D1 |
| D5 | **finite-quotient blindness**: [c, b_n] lies in every finite-index normal subgroup of the Collatz group, for every n | [Lean] `finite_quotient_comm`, `not_residuallyFinite` (`Collatz/FiniteQuotients.lean`) | no finite (or finite-dimensional linear) invariant can see a Collatz counterexample in this encoding |

## E. Structural invariants of restoring groups (strict positive-kernel regime)

All [paper], with numerics on the examples.
- The restoring group embeds in GL_r(ℤ), where r is the corank (kernel determination).
- It is torsion-free (free action on a CAT(0) cube complex).
- It embeds in a right-angled Coxeter group via refined labels.
- **Rank 2:** free.
- **Corank 2:** trivial or ℤ.
- **Abelian rank** ≤ rank/2.
- **F₂^t needs** corank ≥ 3t, and the vertex minimum is exactly 5t (5t + 1 if connected).
- **Rank 4:** hyperplane stabilizers and centralizers of non-virtually-abelian subgroups are free.

## F. Things that look like they should be invariant or bounded, but aren't

| # | phenomenon | status |
|---|---|---|
| F1 | mutation distance (and peak arrow weight) from a fixed quiver isn't bounded by any computable function of the target | [Lean] `klr_mutation_distance_not_computably_bounded` (`KLR/BusyBeaver.lean`) |
| F2 | positivity doesn't give decidability: a 264-vertex strict source has an undecidable class | [Lean] `strictPos_undecidable` (`KLR/StrictPos.lean`) |
| F3 | spectral complexity isn't bounded by rank: a rank-4 quiver can have m expanding eigenvalues | [num] `rank4_spectral_check.py` (12 vertices, 3 expanding) |
| F4 | congruence-type invariants aren't complete (A2) | earlier project computations (`out_e13_FN_certificate.txt`) |
