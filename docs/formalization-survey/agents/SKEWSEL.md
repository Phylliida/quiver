# SKEWSEL journal (M2 certificates + M3 rest: SELECT, chambers, caps; skew-symmetrizable decider)

## Goal
(M2) `CertificateS.Valid.mutationAcyclic` (species Theorem A, certificate soundness).
(M3 rest) `select_stageS` with chamber/caps layer, suffix S, in `lean/QuiverMutation/SkewSel/`.
Docs are in `docs/formalization-survey/skew-sel/`. M2 uses the full `Skew.speyerThomasS` from
`QuiverMutation.Skew.ST.MainS`. Report M2 to the coordinator before starting SELECT.
Rules: COMMON.md (no subagents, no git writes, zero axioms, no hypotheses, no transcripts, context economy).

## HANDOFF
- M2 builds with `lake build QuiverMutation.SkewSel.CheckAxioms` under Lean 4.30.0-rc2. All twelve
  checks report `[propext, Classical.choice, Quot.sound]`.
- Import `QuiverMutation.SkewSel.CertificateS` for `CertificateS.Valid.mutationAcyclic` and the
  stronger `CertificateS.Valid.exists_seed_C`. `c.Valid d0 d B` takes the source symmetrizer `d0`
  in `c.B0` coordinates and the input symmetrizer `d` in `B` coordinates. The Gram diagonal
  is `d ∘ c.σ`. The common-symmetrizer specialization uses `c.Valid d d B`.
- `TheoremAS.lean` constructs `B0` from the weighted Gram matrix via `quiverOfGramS` and obtains
  a certificate from checked roots using `theoremA_coreS` or `theoremA_from_coordinatesS`.
  The latter accepts a matrix `M` preserving the Euler companion, as required for Coxeter powers.
- `CheckerS.lean` and `CheckRootS.lean` prove soundness and completeness for the Boolean and
  costed checks. The default costed checker uses height-bounded descent. The faster root test
  can use `checkWithRootsCS` once its correctness and bit-cost proofs are available from M4.
  The later certificate stage can supply real-root proofs using `isRealRootB_iffS` or the
  reflection-transport argument for its constructed basis.

## M3 handoff (SKEWSEL2, 2026-12-11): select_stageS DONE
- `select_stageS` (SkewSel/SelectStageS.lean) is proved unconditionally; `lake build QuiverMutation.SkewSel.CheckAxiomsM3`
  reports [propext, Classical.choice, Quot.sound] for all 18 checks (M2 `CheckAxioms` unchanged and clean).
- Contract: `(hB' : IsSymz d B') (hconn' : IsConnected B') (hup : UpperLabelled B0) (hconn) (hwild) (sd : SpectralData B0)
  (hks : mutateSeq ks B0 = relabel π B') : ∃ σ ∈ candidatesS B', ∃ L, SeedHypsS (d ∘ π) d B0 B' σ L ∧ (∀ a, ℓ⁺S(L e_a) ≠ 0) ∧
  StOk (companionAtS d B' σ) (sgn ℓ⁺S(L e_a)) ∧ PassPlusS (companionAtS d B' σ) (coxeterAtS B' σ) sd.ρ`, ℓ⁺S = ellPS (d∘π) sd.
  `candidatesS` is computable from B' alone (no symmetrizer); length ≤ 1.
- Chain: RerootS (TS/TS+) → SignStableS (stabilization, signstable_plus_clsS, select_exists_lambda_clsS) → SelectPassS
  (Lemma D, depth, select_pass_clsS) → SelectExistsS (perron_lineS, perronNO_clsS) → CapsS (adj_rowsS, exists_nonzero_rowS,
  ell_neS) → SelectSignsS (seed_oracle_inputsS, perronSignS_spec) → SelectStageS.
- All WIP files from 2be3efc2 build (only ConjugacyS needed fixes). Nothing retired to lean/old/.
- NOT done (outside select_stageS's prerequisites): the quantitative caps/beacon layer of rows 18–20 (PsiLink/KBound/NuBound/
  Gstar/Gset/Sizes analogues) and the species cert stage (`certStageCS_sound/_complete`).

## Current state
M2 certificate soundness, Gram construction with checked roots, and the two checker correctness
proofs are complete. The M3 handoff tracks the current SELECT and chamber work.

## Plan
1. Define `CertificateS (n)` as `(B0, r, σ)` with external source and input weights `d0`, `d`.
   `Valid` checks the triangular Euler Gram matrix with diagonal `d (σ a)`, the root and sign
   conditions, and the weighted exchange equality. Deduce the Coxeter product from the Gram lemma.
2. Use Speyer–Thomas to produce a seed. `rootLen_cvec` and the diagonal condition identify
   `d0 (ℓ a)` with `d (σ a)` for the seed's column permutation `ℓ`. Cancel the positive weights
   in the exchange equality and recover the mutation and relabelling witness.
3. Port the Boolean checker using simple-reflection descent. Reuse the positivity and height
   lemmas from `Skew/ST/{ReflS,ChainS}`. Check the Gram-based construction and the costed checker interface.

## Log
- 2026-12-09: read COMMON.md, BLUEPRINT.md, SKEWP.md. Created dirs.
- Continuation read the M2 audit and source templates. The direct exchange proof needs diagonal
  matching to cancel the two weights. Keep `d0` in the upper-labelled seed coordinates and `d`
  in the input coordinates so relabelling across different root lengths is supported. The blueprint's
  common-symmetrizer equations specialize to `d0 = d`. Next build `CertificateS.lean`.
- `CertificateS.lean` builds. `Valid.coxeter` derives the ST reflection product from the checked Gram
  and root conditions. `Valid.exists_seed_C` retains the precise seed permutation, and
  `Valid.mutationAcyclic` has only the validity premise.
- The existing `rootDescent` and `isRealRootB` compute simple reflections on any Cartan matrix.
  Reuse them in `CheckerS.lean` with the species positivity and primitivity proofs from M1. Keep
  the finite algebraic checks together so `CheckRootS` can reuse them with a costed root test.
- The Boolean checker reuses `Checker.rootDescent` through the existing namespace, so its costed
  implementation can reuse `isRealRootC` and its step bound. Add `CheckRootS.lean` with the exact
  backend and a parameter for a certified replacement root test. The root cost in the default
  bound depends on the height of the candidate vectors.
- `CheckerS.lean` and `CheckRootS.lean` build. The Boolean and default costed checkers decide validity.
  `val_checkWithRootsCS` and `cost_checkWithRootsCS_le` expose the interface for a faster exact root test.
- For `TheoremAS.lean`, reconstruct `B0` from a triangular `G` using the divisible rows of `Gᵀ - G`.
  An Euler Gram equality with `companionAtS d B σ`, real roots, and `StOk` give the certificate.
  Sorting by the key `i` for a positive root and `n+i` for a negative root inverts only pairs that
  `StOk` makes orthogonal. This preserves triangularity and gives the required sign order.
  Coordinates of the form `P*r_a = g • M e_a` with `Mᵀ U M = U` imply the Euler Gram equality.
- `TheoremAS.lean` implements the Gram-to-certificate construction and its coordinate form. Add the
  axiom checks for the direct witness, the constructor, and the checker, then verify the final build.
- Final build verified. Five new Lean files total 475 lines, including the axiom check.
  The theorem with the seed witness keeps the certified `c`-vector order and recovers `B` by
  `ℓ.symm.trans c.σ`. The certificate checks use the triangular Gram condition in place of a
  separate computation of the reflection product, which `Valid.coxeter` proves.

## M3 continuation

The coordinator assigned SELECT and the chamber/caps layer. The critical path is `select_stage` through
`perronNO_cls`, `select_pass_cls`, and `seed_of_frame`. The current task uses `Skew.speyerThomasS`
and `SkewP.{seedOrderS,thmPS,spectralDataS_nonempty}` directly.

- Start with the integral Coxeter matrix for an arbitrary order. With `U = companion B` and
  `U∨ = companion (-Bᵀ)`, symmetrizability gives `D U = U∨ D`. Thus the weighted companion `D U`
  has integral Coxeter matrix `-U⁻¹ U∨ᵀ` and inverse `-U∨⁻ᵀ U`. The same formula supplies the
  normalized projectives `U∨⁻ᵀ e_i` with Euler pairing `d_i x_i`.
- Transfer winding, connection, and extension computations through the integer sign matrix. It is
  skew for any `IsSymz d B` and depends only on `B`, keeping candidates computable from `B` alone.
- For the qualitative axis facts, investigate pulling back through the connected unfolding `Bt`.
  An orbit lift of the Weyl word for a real root acts on the simple roots of its starting orbit.
  A lift of a Perron eigenvector is orbit-constant, so pairings with the orbit roots agree. This
  would reuse `axisFacts` for nonvanishing and regular-root signs. Quantitative caps will use the
  original rank and weighted form.
- `CoxeterS.lean` builds. `coxPowS_preserves` works for any order and `coxUnitS_val_eq` identifies
  the matrix with the initial Coxeter element for upper-labelled `B`. `bil_projClassS` gives the
  weighted Euler pairing. Next transfer winding and computed extensions. Use `moves_of_pot` so
  the wiggle witness records permutations and carries the diagonal weights along each move.
- `OrderS.lean` builds. `fn_wiggleS` returns `ReflTransGen (OMove B)` on permutations using the
  existing potential argument, and `lambdaOrderS_inLambda` and `perronExtS_sameOr` reuse the sign
  algorithms on the skew sign matrix. Next prove the normalized projective and Coxeter orbit
  root facts using `cartan B = companion B + (companion (dualExchangeS B))ᵀ`.
- `FrameS.lean` will provide the direct species `seed_of_frameS`. The same-sign test uses the
  symmetrized Euler form. Reflections in each pair crossed by the stable sign partition commute
  since `StOk` makes their pairing zero. Derive the reflection product of a translated frame from
  its preserved triangular Euler Gram form.
- `ProjRootsS.lean` and `FrameS.lean` build. `projClassS_isRealRoot` uses the usual suffix
  reflection word, `isW_coxPowS` proves root preservation, and `seed_of_frameS` invokes the
  full species Speyer–Thomas theorem on the sorted frame. Next prove the weighted Perron formulas.
- `PerronS.lean` builds. It defines the weighted `ellPS`, `ellMS`, `pFS`, and `qFS`, proves their
  Coxeter power formulas and transjective positivity, and defines `tuS`.
- For the qualitative unfolding, use row and column sums of the unfolded Euler matrix. They
  intertwine with `companion B` and `companion (dualExchangeS B)` respectively. For a real root
  `v = w e_i`, lift one simple root in orbit `i` by the orbit word. Its projection by `Sv` satisfies
  `D v = d_i • Sv z`, using `orbProd_Sv` and `rT_diag`. The projective and Coxeter identities give
  the same projection for unfolding transjectives. Primitive real roots then recover equality
  up to sign when an unfolded lift is transjective. This avoids any unfolding of cluster mutation.
- `AxisUnfoldS.lean` and `AxisTransferS.lean` build. The orbit projection of each lifted root is
  integral after multiplying by its original simple root weight. `spectralData_liftS` preserves the
  radius and gives orbit-constant Perron vectors. `ev_euler_unfoldS` transfers their Euler evaluations.
  Next show that an unfolded transjective projects to a scaled transjective and apply primitivity.
- `AxisFactsS.lean` will prove nonvanishing and regular signs for arbitrary positive symmetrizer.
  Use `extract_gcd` to pass to a primitive symmetrizer. The functionals scale by the positive gcd.
  In a connected unfolding, apply the existing `axisFacts` to a single lifted real root. The
  projection of a scaled transjective gives the required contradiction for a regular root.
- `AxisFactsS.lean` builds. Projection and primitivity transfer `pq_ne` and the regular signs.
  The same projection intertwines the Coxeter powers of an arbitrary lifted root. This will give
  the inversion set of the species Coxeter element directly from the known unfolded inversion set.
- The rerooting proof can use `SignCohSym.nz_len_ofS` with the proved `rootSC_of_isSymz` to get both
  tropical dualities at every root. The row sign of the inverse transpose of `C` follows because a
  row is a column of `oppC`. For a source, the initial-vertex change uses either its simple reflection
  or the coordinate sign flip. The exception in the Euler-dual basis is the projective of that source.
  For stabilization it suffices to show that a source round sends `d_old` to `Φ d_old` or sends a
  negative projective to a positive projective. The exceptional label need not be identified.
- `InversionsS.lean` builds both Coxeter inversion sets from the unfolding. Next use them and
  positivity on transjectives to identify the signs of the classes at levels `m ≤ 0` and `m ≥ 1`.
  The Tits proof from `Functional.lean` transfers using the species simple-reflection sign lemma.
  Regular positive roots are never inverted by `u q − p`, and only finitely many transjective
  levels can be inverted. This gives a chamber for every positive noncritical axis value.
- `axis_chamberS` and `eventual_signS` build. Next implement `DualityS`. The dual exchange datum
  `B∨ = -Bᵀ` has reciprocal integer weights. Its seed columns satisfy `C∨ D = D C` and its
  `oppC` is the inverse of `C∨`, so `U∨⁻ᵀ (oppC∨)ᵀ` is the integral normalized Euler dual of `C`.
- `DualityS.lean` builds. The weighted normalized dual is integral and satisfies `Dvecᵀ U₀ C = D`.
  `nzDualS` also supplies the left-end mutation formula for all roots. Next derive the two
  formulas in a seed order: `Dvec_σ = C_σ (companionInv (dualExchangeS B_σ))ᵀ` and
  `−Φ Dvec_σ = C_σ companionInv B_σ`. The same-sign triangular blocks of both unitriangular
  companions have nonpositive entries, which gives the sign inequalities using `unitri_block_inv_nonneg`.
- The ordered dual formulas and their block sign estimates are in `DualFormS.lean`. For root
  membership use successive reflections in the later columns of the seed order. The coroot
  coefficient kills the Euler pairing with the current column because its divisor is the
  corresponding Gram diagonal. Conclude `dvec_signS` using the inverse Coxeter inversion set.
- `DualFormS.lean` and `DualRootsS.lean` build. All normalized Euler-dual columns are real roots
  and are nonpositive or projective by `dvec_signS`. This is the input to the source-round proof.
- Implement ordered transport independently. Under a rotation a column `w_j` becomes
  `s_{w₀}(w_j) = w_j + B₀ⱼ w₀` for `j ≠ 0`. The Gram expansion uses the weighted skew equality
  to get the entry at the old first vertex, and Weyl generation follows by conjugation.
- For the Perron rule use a direct kernel identity. Off the diagonal the row equation coefficient
  is `−(DB)_vw * (−μ)^(ε_o(v,w))`, where `ε_o` is `1` if `w` precedes `v` and `0` otherwise.
  On joined vertices the difference of `ε` is the difference of `eta`, so `g_v−g_w` for the winding
  potential. Scaling `z_v` by `(−μ)^g_v` therefore scales each equation by `(−μ)^g_v`.
  This proves Perron vector transport without a separate matrix induction over rotations.
- `TransportS.lean` and `PerronFlipS.lean` build. The weighted frame survives rotations and
  swaps, and the Perron orientation rule follows from the winding potential. Next connect
  the frame to the exact sign algorithm. Gram congruence gives integral Coxeter similarity
  when the weights are a permutation. In the sign computation `U = D V`, so
  `U⁻ᵀ λ = D⁻¹ V⁻ᵀ λ` has the same signs as `V⁻ᵀ λ` and no division is needed to compute signs.

## SKEWSEL2 continuation (2026-12-11)
- Took over from astra-formalizer (WIP committed unbuilt in 2be3efc2). First step: build CheckAxioms and
  all WIP leaves (AxisChamberS, PerronLimitS, ConjugacyS, DualRootsS, FrameS cover every file).
- Build result (2026-12-11): CheckAxioms (M2) and all WIP files build EXCEPT `ConjugacyS.lean`
  (relOrd unknown: needs `import QuiverMutation.SelectStage`; plus 2 rewrite failures). Fixing it next.
- ConjugacyS fixed (import SelectStage, linear_combination, Fin.lt_def, eq_intCast): builds. All WIP builds.

### SKEWSEL2 plan (2026-12-11)
Target contract: `select_stageS (hB' : IsSymz d B') (hconn') (hup) (hconn) (hwild) (sd) (hks : mutateSeq ks B0 =
relabel π B')`, B0 symmetrizer derived as `d ∘ π`; output `σ ∈ candidatesS B'`, `L`, `SeedHypsS (d∘π) d B0 B' σ L`,
ℓ⁺S nonvanishing, StOk with ℓ⁺S signs, `PassPlusS (companionAtS d B' σ) (coxeterAtS B' σ) sd.ρ`.
Files (new, SkewSel/):
1. `RerootS.lean` — g-vector re-rooting. Per-vector tropical step `tauG R j y` (row of oppC after re-rooting at j;
   from nzDualS + oppC_transportedSignS, valid for ANY IsSymz R, no source hyp). Source round: R_j = flipSign
   pattern (port flip_B_succ for IsSymz). Composite on `Uᵀ dvec`: Nonpos v ↦ `-U v` (step j sign = d_j v_j via
   `U r_0⋯r_{j-1} e_j = d_j e_j`, final `UΦ = -Uᵀ`); `[P_i]` ↦ `-Uᵀ[P_i]`. ⇒ TS; TS+ by path cancellation:
   `dvec(srcRound++ks) a = Φ v ∨ (v = -[P_i] ∧ w = [P_i])`.
2. `SignStableS.lean` — stabilization via TclassSepS (≤1 exceptional step per column), stable C via dual basis,
   `signstable_plus_clsS`, `select_exists_lambda_clsS` (seedOrderS, thmPS).
3. `SelectPassS.lean` — trichotomy, `pF_dvec_pos_orS`, depth, `select_pass_clsS`, `isPerronVec_of_chiS`, `perron_lineS`.
4. `SelectExistsS.lean` — `perronNO_clsS`.  5. `SelectSignsS.lean` — oracle inputs (generalized), `perronSignS_spec`.
6. `CapsS.lean` — `adj_rowsS`, `ell_neS`.  7. `SelectStageS.lean` — `candidatesS`, `select_stageS`.
- RerootS.lean (WIP, builds so far): tauG/oppRow_mutate (generic re-rooting on rows of C⁻¹), transpose_mulVec_dvecS,
  flipB pattern + mutateSeq_srcRoundS/srcRep'S, tauG_of_nonpos (= r_jᵀ at source), prefixProd,
  prefixProd_mulVec_simple (r_0⋯r_{j-1} e_j = [I_j]), companionS_mulVec_injClass, mulVec_inj_of_det_ne.
  Next: round composite (Nonpos case / projective case), TS `dvecS_revRound`, TS+ `dvecS_srcRound`.
- RerootS.lean DONE (builds): `dvecS_revRound` (TS), `dvecS_srcRound` (TS+: Φv, or -[P_i] ↦ [P_i]),
  `mutateSeq_srcRoundS`, `mutateSeq_srcRep'S`, `dvecS_eq_of_seed`.
- SignStableS.lean DONE (builds): `stable_seqS`, `stable_dvecS_plus`, `stable_CS_plus`, `cvec_isRealRootS`,
  `signstable_plus_clsS`, `isSymz_of_mutateSeq` (B0 symmetrizer d∘π), `companionAtS_relabel`, `isWgenS_of_list`,
  `select_exists_lambda_clsS` (o ∈ Λ(B'), IsTransportS (d∘π) B0 (companionAtS d B' o) L, ℓ⁺S≠0, StOk).
  Next: SelectPassS (trichotomy, pF_dvec_pos_orS, depth, select_pass_clsS, isPerronVec_of_chiS, perron_lineS).
- SelectPassS.lean DONE: tclassS_inj, exists_tclass_depthS, pF_dvec_pos_orS (Lemma D), sgR helpers,
  select_pass_clsS (generic frame U lower-triangular with positive diagonal; dual basis taken from the seed at
  m=K and pinned by uniqueness, then depth M, seed at K+M).
- SelectExistsS.lean DONE: isPerronVec_of_chiS, perron_lineS, perronNO_clsS.
  Next: SelectSignsS (exact Perron signs; generalized oracle inputs), CapsS (adj_rowsS, ell_neS), SelectStageS.
- CapsS.lean DONE: adj_coxeterS (rank one along y⁺ℓ⁺ᵀ), adj_rowsS (rows of adj(ρI−A) ∝ ℓ⁺∘L for ΦL=LA,
  det L unit), exists_nonzero_rowS, ell_neS. CheckAxiomsM3.lean: all 14 checks standard axioms.
  Status message 1 sent to main (chamber/caps layer). Next: SelectSignsS (oracle inputs, perronSignS_spec),
  SelectStageS (PassPlusS, candidatesS, select_stageS).
- SelectSignsS.lean DONE (seed_oracle_inputsS for any integer A with ΦL=LA, sgnAt_specS, perronSignS, perronSignS_spec;
  signs of U⁻ᵀλ = signs of companionInv(B'_o)ᵀλ since U = D_o·companion).
- SelectStageS.lean DONE: PassPlusS, passPlusS_of_stOk, plusOrderS, candidatesS, select_stageS. All SkewSel modules build,
  CheckAxiomsM3 clean (18 checks). Status message 2 to main.

## SKEWCAPS (2026-12-11): caps rows 18–20 + species cert stage
Goal: species `PsiLinkS/KBoundS/NuBoundS/GstarS/GsetS/SizesS` (as needed) and `certStageCS_sound/_complete` + cost.
Plan (cert stage first, it is self-contained; then caps):
1. `SkewSel/CertStageS.lean`: `certStageCS d B' σ Φ Xc fuel Γ root` mirrors `DecideW.certStageC`:
   G = Γ U Γᵀ (U = companionAtS d B' σ); order by `UserImpl.tri_order (diagOneS G)` (tri_order only reads
   off-diagonal entries after the diag=1 check); P = colMat (Γ∘π); G' = PᵀUP upper triangular with diag d0 = G'ᵢᵢ;
   P⁻¹ by exact integral Jacobi back-substitution `triSolveS G' (PᵀU) n` (n rounds; correct when G' upper
   triangular, nonzero diagonal and G'·X = PᵀU has an integral solution — true when det P is a unit);
   doubling search over Φ^(2^i), cap test, rows g·P⁻¹Φ^m e_k, τ = partPerm by sign, certificate
   ⟨quiverOfGramS d0 G', r∘τ, τ.trans σ⟩ checked by `checkWithRootsCS _ d0 d B' (rootTestCS (cartan B0))`.
   Soundness: checker ⇒ Valid ⇒ MutationAcyclic B'. Completeness via an explicit-τ copy of theoremA_coreS
   (`partPerm_first` + new `partPerm_cross`) and `coxPowS_preserves`.
2. `SkewSel/SizesS.lean`: entries/row sums/eigenvalues of `coxUnitS B`, ρ−1 Liouville bound.
3. Then PsiLinkS/KBoundS/NuBoundS/GsetS/GstarS as far as context allows.
### Log
- CertStageS.lean DONE (builds, ~690 lines): certStageCS (tri_order on diagOneS, triSolveS back substitution,
  searchCS doubling, tryGS with checkWithRootsCS + SkewUG.rootTestCS), certStageCS_sound (no hyps),
  certStageCS_complete (hG' IsAcyclicGramS at some order π', IsUnit det P', caps up to level i ≤ fuel, level-i
  coordinates real roots of the Gram quiver, StOk with g-signs), valid_reorderS, theoremA_coreS_at (explicit τ),
  partPerm_cross, cost_certStageCS_le ≤ cCertS, cCertS_le ≤ 10⁹(n+2)³⁶(n+size Xc+2)(f+1).
  CheckAxiomsCaps.lean added. Next: SizesS (coxUnitS entry bounds), then caps.
- SizesS.lean DONE: generic eigenvalue_le_of_rowsumS / rho_sub_one_ge_of_rowsumS (any integer matrix with
  row sums ≤ L), coxUnitS_abs_le ((1+β)^n), coxUnitS_rowsum_le, coxUnitS_eigenvalue_le, coxUnitS_rho_sub_one_ge.
- GsetS.lean DONE: ev_coxPowS, gset_coreS (species gset_core: unimodular P, IsSymz d0 B0 Gram quiver, λ± left
  eigenvectors of coxUnitS B ⇒ coordinates of coxPowS B m e_k nonzero, sign-coherent with sgn(θρ^{2m}λ₊+λ₋),
  |x_i|·h ≤ |θρ^mλ₊ + ρ^{-m}λ₋|), signs_gsetS (g-sign vector = g·sgn pattern; feeds hst of certStageCS_complete).
  Next: AdjBoundsS (adj_entry_boundsS for coxUnitS, rows_factsS: ρ≤Λ, ρ−1 bound, adjugate row bounds).
- AdjBoundsS.lean DONE: adj_entry_boundsS (cC caps of adj(μI − coxUnitS B) entries, Liouville lower bound),
  rows_factsS (SeedHypsS setting: det(ρI−Φ_in)=0, ρ ≤ LamN, (ρ−1)(LamN+1)^{n−1} ≥ 1, λ₊ row entry caps).
- CheckAxiomsCaps.lean: 14 checks, all [propext, Classical.choice, Quot.sound]. M2/M3 CheckAxioms still build.

### SKEWCAPS HANDOFF (2026-12-11)
Built: `lake build QuiverMutation.SkewSel.CheckAxiomsCaps` (CertStageS 679, SizesS 162, GsetS 136, AdjBoundsS 118,
CheckAxiomsCaps 21 lines). Nothing retired, no upstream edits.
Cert stage contract (for M5): run `certStageCS d B' σ (coxeterAtS B' σ) Xc fuel Γ`. Completeness needs an order π' of Γ
with `IsAcyclicGramS (diag G') G'` (G' = gramAt U Γ π', U = companionAtS d B' σ), `IsUnit det (colMat (Γ∘π'))`, the cap at
all levels i' ≤ i ≤ fuel, level-i coordinates real roots of `cartan (quiverOfGramS diag G')`, and StOk of the g-signs.
`gset_coreS` gives the sign/cap facts from ψ = θλ₊+λ₋ > 0 on the columns of P (take B := relabel σ B', so that
coxUnitS B = coxeterAtS B' σ), and `signs_gsetS` turns StOk(g·sgn pattern) into the hst hypothesis.
NOT done (remaining caps rows 18–20 for the M5 `cert_stage_alg` analogue):
1. λ₋ part of rows_facts: species adj(ρ⁻¹I − Φ) rank one along y⁻ℓ⁻ᵀ. Route: from coxPowS_preserves, U Φ U⁻¹ = Φ⁻ᵀ
   over ℝ, so charpoly Φ⁻¹ = charpoly Φ and ρ⁻¹ is simple. Then use adjugate_simple_eig at ρ⁻¹ with ym,
   ellMS_coxeter, ellMS·ym ≠ 0, and qFS nonvanishing (axisFactsS pq_ne .2).
2. PsiLinkS `psiF_phiU` (σψ_j = t^j κ φ_{A/t^{2j}} ∘ L). This needs item 1 plus `adjugate_conj` and `conj_rank_one_apply`
   (generic, in PsiLink).
3. KBoundS/NuBoundS: K_le/K_ge and ν lower bound with weighted adjugate sums `(Uᵀ adj(ρI−Φ))`. U now has diagonal d,
   so the weights are ≤ β·max d. These are needed only for the ACCEL-R good-input/heights caps.
4. GstarS (heights of simple roots on the axis): needs species slices/NuTransport/GenPSet, which are not ported.
5. The species `cert_stage` assembly (CertStage.lean 773–1100: chamber_order, the threshold exponent mStar, CertFacts)
   and the ACCEL-R entry `accel_input_good_at`.

## SKEWCAPS2 (2026-12-11): λ₋ rows, PsiLinkS, KBoundS, NuBoundS, GstarS, cert_stage assembly
Plan: (1) `SkewSel/AdjMinusS.lean`: coxInvRS := toReal (coxUnitS B).inv; charpoly Ψ = charpoly Φ over ℝ via
U = toReal companionS (invertible), Ψ = -(U⁻ᵀ U), Φ = -(U⁻¹ Uᵀ), charpoly_mul_comm + transpose; ellMS·ym = -ρ ellPS·yp;
adj_coxInvS, adj_coxeter_invS, adj_rows_minusS, rows_facts_minusS, exists_nonzero_rowsS.
(2) `PsiLinkS.lean`: psiF_phiUS with phiUS (= u qFS − pFS). (3) KBoundS/NuBoundS. (4) GstarS. (5) cert_stageS.
### Log
- AdjMinusS.lean DONE (builds): coxInvRS, charpoly_coxInvRS, ellMS_ym_eq, adj_coxInvS, adj_coxeter_invS, adj_rows_minusS, exists_nonzero_rowsS, ellM_neS, rows_facts_minusS (item 1).
- PsiLinkS.lean DONE (builds): psiF_rowsS, psiF_phiUS (generic A with ΦL=LA, det L unit) (item 2).
- KBoundS.lean DONE: K_le_gen/K_ge_gen (any integer c with entry/eigen bounds, integer weights ≤ Vm), KcS = D·Kc,
  KgS, companionS_abs_le, K_leS, K_geS. NuBoundS.lean DONE: nu_lower_ofS, nu_lowerS (KgS n β D ≤ ν_v), K_transportS
  (SeedHypsS: |ℓ⁺(Le_a)ℓ⁻(Le_a)|/|ℓ⁺y⁺| ≤ KcS n β D). CheckAxiomsCaps: 24 checks clean. Status msg 1 sent (items 1–3).
- Item 4 analysis: gstar AND chamber_order (cert stage) both need the slice-chamber property of the axis chamber
  (GenSection.SecFrame.sliceChamber: chamber simple roots w e_v, some order ⇒ Euler Gram triangular, obtuse, Gram quiver
  = relabel of secQ B k (reflection-equivalent ⇒ connected, weights bounded by trace)). Species port of GenSection
  (sections/moves/SecFrame/mesh/ends/phi_pos/axis_chamber with section) is required. heightsS needs no posSys_phiU'
  (case split ±tclassS / regular via ev_phiUS_regular).
- Item 4 PLAN (species slices). Math: normalized projectives P_i = projClassS (Uᵀ P_i = d_i e_i):
  P_i − Σ_j pos(−B_ji) P_j = e_i; mesh ΦP_i + P_i = Σ_l pos(B_li) ΦP_l + Σ_j pos(−B_ji) P_j; at a move
  x'_i = −x_i + Σ_b |B_bi| x_b. secES d B k a b := if a=b then d a else −(d a * pos (secQ B k a b)).
  SecFrameS d B k w: IsW (cartan B) w ∧ χ(x_a, w e_b) = d_a δ_ab ∧ χ(w e_a, w e_b) = secES. Move: w ↦ w s_i
  (uses d_i|B_ib| = d_b|B_bi|). Reachability: GenSection.section_induction on signMatrixS B (IsSection/IsMove agree).
  Theorem M species (arrow_ineqS) via unfolding: lift ⟨k,0⟩,⟨l,0⟩ (Atil = −mlt, mlt>0), spectralData_liftS
  (primitive d), arrow_ineq on Bt. W inverse: SkewUG.AccS.isW_inv. Files: SectionS.lean, SliceS.lean.
- SectionS.lean DONE (builds): pos_iff_neg_symz, abs_mul_symz, projClassS_sub_outS, mesh_projS, tmeshS, IsMove.levelsS/meshS/eulerS, secES, SecFrameS, secFrameS_zero, SecFrameS.move, section_inductionS (via signMatrixS), secFrameS_exists. Next SliceS.lean: arrow_ineqS (unfolding), tu_arrowS, gamma_eqS/'S, ends/phi_posS, posSys_eq_wPos_of_posS, exists_section_of_uS, axis_chamber_secS; then SliceChamberS (secQ mutation, sliceChamberS).
- ArrowIneqS.lean DONE: exists_primitive_symz, arrow_ineqS (Theorem M species via unfolding), tuS_zero, tu_arrowS.
- SliceS.lean DONE: secQ_symz, secQ_arrowS, eq_zero_of_bilS_frame_left/right, SecFrameS.gamma_eq/gamma_eq', exists_nbrS, SecFrameS.ends/phi_pos, posSys_eq_wPos_of_posS, exists_section_of_uS, axis_chamber_secS (Theorem 2 species). Next: SliceChamberS (Gram in topological order = companionAtS d (secQ) σ, mutation equivalence, real-root transport) then GstarS.
- SliceChamberS.lean DONE: companionS_sub_symz, isAcyclicGramS_companionS, quiverOfGramS_companionS, secKey_lt_of_secQS, sliceChamberS (Gram of frame in topological order = companionAtS d (secQ B k) σ), mutate_sinkSourceS, IsMove.secQ_mutateS, secQ_mutEquivS, sum_abs_mul_le_traceS, weights_leS. NOTE: Gram quiver relabel σ (secQ B k) has |entries| = |B| so gstarS uses β of B directly.
- GstarS.lean DONE: heightsS, frame_eig_dataS, nu_transport_geS, gstarS (∃ k w, IsSection ∧ SecFrameS ∧ PosSys=WPos w ∧ min δ 2·√(KgS n β D·|ℓ⁺y⁺|) ≤ φ_u(w e_v)/√u). CheckAxiomsCaps 35 checks clean. Status msg 2 sent. Next: item 5 (cert stage assembly): chamber_orderS, caps_closedS (wT, K, ratio, hBn), caps_heightS, cert_stageS; ACCEL entry needs SkewUG accelPolyS (relational only).
- AccelInputS.lean DONE: coxPowS_conj, chamber_orderS (π' = sort(secKey k)·π⁻¹; hG', hdet, hroots at all m for
  certStageCS_complete), descent_start_invS (DInvS of L·normPos ψ), accel_input_good_atS (relational sysUGS run via
  accelPolyS'; hypotheses: IsTransportS, Generic φ, PosSys=WPos w0, heights ≥ hh, |ψ(e_a)| ≤ H ≤ η hh Bn).
- Item 5 remaining plan: (a) exists_good_gridS (port Grid.exists_good_grid with tuS_eq); (b) CertCapsS: separation
  σλ₊ = κ ℓ⁺∘L, σελ₋ = −κA ℓ⁻∘L (psiF_phiUS at j=0,1 + CertStage.separate), ratio window (Caps.ratio_bounds with
  rows_factsS/rows_facts_minusS), K ≤ KcS n β D (K_transportS), hBn closed form BnCS (species: Kc→D·Kc,
  nuLow→KgS n (wT n β) D), per-vector cap s²|λ₊'|+|λ₋'| ≤ hmin·Bn (CertStage.sum_le_cap), ACCEL cap |ψ(e_a)| ≤ H;
  (c) cert_stageS: mStar threshold (CertStage.thr_of_ge, exists_small_thr), gset_coreS at m=2^i, entry caps,
  signs_gsetS + select StOk ⇒ certStageCS = true. B0 weights ≤ wT n β via sum_abs_mul_le_traceS+weights_leS+
  trace(Φ0)=trace(Φ_in) ≤ n(1+β)^n.
- CertCapsS.lean DONE: exists_good_gridS, psiF_splitS, KgSInvN, inv_KgS_le, KcS_le, BnCS, hBn_closedS, seed_weightsS (|B0| ≤ wT n β). CapsClosedS.lean DONE: ev_phiUS_split, caps_closedS (separation + ℓ± ≠ 0 + per-vector cap |ℓ⁺|+u|ℓ⁻| ≤ √u√E·min(δ,2)√(KgS n (wT n β) D)·BnCS). Next: CertStageAsmS (cert_stageS: gstarS at u, accel_input_good_atS, chamber_orderS, gset_coreS ⇒ entry caps & signs ⇒ certStageCS = true).
- CertStageAsmS.lean: cert_factsS DONE (builds): hG', hdet, hroots ∀m, entry caps |coord| ≤ ρ^{|m|}·BnCS, signs at threshold levels = sgn ℓ⁺(Le_k) (select's StOk vector). Next: cert_stageS (existential assembly + certStageCS = true with XcS, fuelS = size mStar).
- cert_stageS DONE (CertStageAsmS.lean): ∃ rp rm σs ε j w0 with ACCEL-R input facts (ψ = η φ_u∘L, Generic, IsW w0,
  PosSys = WPos w0, heights ≥ hh, |ψ(e_a)| ≤ η hh BnCS — exactly accel_input_good_atS's hypotheses) and, under the
  select StOk(sgn ℓ⁺(L e_a)), ∀ Γ with LΓ_i = w0 e_{πi}: certStageCS d B' σ Φ_in (XcS n β D) (fuelS n β) Γ = true.
  XcS = (LamN² cCNⁿ)²·BnCS, fuelS = size(mStar n β). CheckAxiomsCaps: 44 checks clean.
- CertSizeS.lean DONE: bd_BnCS (BnCS ≤ 2^(84(n+1)⁴(s+1)), s = size β + size D; maxHeartbeats 2e6 for this one
  proof), size_XcS (≤ 105(n+1)⁴(s+1)), fuelS_le (= size_mStar ≤ 11(n+1)³(size β+1)). CheckAxiomsCaps 47 checks clean;
  M2 CheckAxioms and M3 CheckAxiomsM3 still build.

### SKEWCAPS2 HANDOFF (2026-12-11)
Build: `lake build QuiverMutation.SkewSel.CheckAxiomsCaps` (47 #print axioms, all [propext, Classical.choice,
Quot.sound]; no sorry/native_decide/axiom). New files (3046 lines incl. check file): AdjMinusS 256, PsiLinkS 93,
KBoundS 222, NuBoundS 116, SectionS 368, ArrowIneqS 121, SliceS 369, SliceChamberS 274, GstarS 254, AccelInputS 169,
CertCapsS 174, CapsClosedS 119, CertStageAsmS 353, CertSizeS 99. No upstream edits, nothing retired.
M5 contract (species decider, after select_stageS at order σ with L, d0 = d∘π, hprod from Equiv.prod_comp):
1. `cert_stageS h0 hup hconn hwild sd hd hprod hS hβ hD hD0 ht htq` (t = ρ^{1/(2n+1)}) gives rp rm σs ε j w0 with
   (a) the hypotheses of `accel_input_good_atS` (ψ = σs·psiF(adjC Φ_in) = η φ_u∘L, Generic, PosSys = WPos w0,
       heights ≥ hh, |ψ(e_a)| ≤ η hh BnCS) and (b) select's StOk ⇒ ∀ Γ with L Γ_i = w0 e_{πi}:
       certStageCS d B' σ Φ_in (XcS n β D) (fuelS n β) Γ = true.
2. `accel_input_good_atS` runs the RELATIONAL `SkewUG.AccS.sysUGS d0 B0 φ_u` (B0 coordinates) from L·normPos ψ(e_a)
   to w0·Π in ≤ n log₂Bn + n·ubdS(n,Bn)(n log₂Bn + 1) macro-steps (Bn = BnCS n β D, size ≤ poly by bd_BnCS).
NOT done: (i) computable species ACCEL-R (accelC analog in input coordinates, transport `tr L`) — SKEWAFF4;
the input-coordinate output is Γ_i = L⁻¹(w0 e_{πi}) (det L = ±1). (ii) the λ₋-test certificate at negative
exponents (not needed: select_stageS certifies the λ₊ test). (iii) M5 assembly `mutationAcyclic_in_P_S`.
