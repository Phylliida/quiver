# SKEW agent journal

## Goal
Mutation-acyclicity of skew-symmetrizable integer matrices (symmetrizer d, d_i b_ij = -d_j b_ji, d_i>0 part of
the input) decidable in poly time (n, bit size), in Lean, unconditional, standard axioms. Analogue of
`mutationAcyclic_in_P_N6X`. Lean dir `lean/QuiverMutation/Skew/`, docs `docs/formalization-survey/skew/`.
Phase 1: BLUEPRINT.md (classify G/S/N/L every ingredient; routes for N/L; sizes), then message coordinator.
Phase 2: formalize (copies with suffix S), status after milestones.

## HANDOFF
- (2026-12-08) Phase 1 DONE: docs/formalization-survey/skew/BLUEPRINT.md written (route: port the exp-272 chain,
  ~55-65k lines, milestones M0-M5; ST for species = biggest (L) block; N items = pattern lemma, PD plays/affine
  macro (twisted affine), root test). Summary sent to main. Phase 2 started with M0 (Skew/RootsS, KacS, NZS,
  CompanionS).

## Current state
Phase 1 done (BLUEPRINT.md). Phase 2: M0 foundations.

## Plan
1. Locate headline `mutationAcyclic_in_P_N6X` and walk its import chain (E2E/, DecideFinal.lean).
2. For each ingredient file group, check dependence on IsSkew (where used substantively).
3. Check SignCohSym.rootSC_of_isSymz.
4. Write BLUEPRINT.md, message main.

## Log
- 2026-12-08: start.
- Closure of `E2E.A_XN6` (headline N6X): 343 modules, 114.5k lines, 197 mention IsSkew. DecideFinal (272-exp
  decider): 251 modules / 80k lines. Titles list: docs/formalization-survey/skew/scripts/closure_titles.txt
  (columns lines|#IsSkew|module|title), script closure.py.
- Soundness core: Certificate.Valid.exists_seed uses speyerThomas (ST/, quiver reps: Rep, Ext1, LES) + NZ
  `exchange_eq_cT_mul_mul_c`. Symmetrizable analogue: D B_t = C_t^T D B_0 C_t (NZ: G_t B_t = B_0 C_t, D^{-1}G^T D C = I).
- Existing: SignCohSym `IsSymz d B := (∀i, 0<d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)` (d : Fin n → ℤ).
- Roots.lean: reflMat S v = 1 - v (vᵀS) assumes (v,v)=2; IsRealRoot inductive over simple reflections.
- ST/ rep-dependence: Rep/SubRep/LES/Ext1/Mutation/Noncrossing/CanMutate/OnlyIf/Reach/Braid/Descent use quiver
  reps over a field; Hurwitz*/Prelim/Chain/SignedSimple are rep-free. ST paper (1203.0277) Thm 1.4 IS stated for
  skew-symmetrizable (valued quivers / species) -> (L) published.
- IDEA: every acyclic skew-symmetrizable B0 with integer d is the folding of an acyclic quiver with Z/L action
  (orbit O_i = Z/d_i, m_ij/lcm(d_i,d_j) copies of one pair-orbit, m_ij = d_i|b_ij|). Exponential size irrelevant
  for proofs. But mutation-compatibility of the unfolding along all orbit-mutation sequences = Demonet (categorif.).
- Species exist over finite fields: F_i = GF(q^{d_i}), M_ij = GF(q^{lcm})^{m_ij/lcm}.
- DECLARATION-LEVEL scan (scripts/DepScan.lean -> depscan.out, categorize.py): mutationAcyclic_in_P (exp 272)
  uses 4323 decls / 47.3k lines in 229 modules (666 decls with IsSkew in type); N6X uses 5323 decls / 55.8k.
  By ingredient (272 chain): I accel/UG/roottest/affine 13.5k; C ST+cert 6.6k; E TheoremP/SELECT 6.2k;
  G chamber/descent theory 4.7k; A core/cost/exact (generic) 4.4k; D UNIT 3.5k; F spectral 3.1k;
  B roots/Weyl/NZ 2.0k; J wild assembly 1.8k; H cert stage 1.5k.  => port the 272 chain, not N6X.
- NZ for symmetrizable is ALREADY available: SignCohSym/Cluster.lean `exchange_ofS` (Om d B_q = C_qᵀ (Om d R) C_q
  given SC on shorter paths) + `rootSC_of_isSymz` => unconditional corollary (few lines). Also `dint`
  (d_j | d_i c_ij), IsSymz.mutate/mutateSeq/neg, Om_mutate.
- Observations for the port: `reflMat (cartan B) (simple i)` is already the correct simple reflection for
  NON-symmetric A=cartan B (x - (Ax)_i e_i), so `IsRealRoot (cartan B)` is the right real-root set; but
  reflProd/reflMat at non-simple v need coroots (s_β x = x - ((β,x)_{DA}/d(β)) β). UNIT guard becomes
  |b_ij b_ji| ≤ 4. UG/Affine/RootTest use even-lattice norm-2 + pairings in {-1,0,1}: need new proofs (N).
  Twisted affine (A_{2l}^{(2)}): norm+coroot-integrality does not characterize real roots -> root test terminal
  acceptance needs new criterion.
- Next: write BLUEPRINT.md (Phase 1), message main.
- 2026-12-08 coordinator: blueprint approved; do M0 then M1 species spike myself; keep M3/M4 interfaces precise in
  BLUEPRINT (statements, M0 defs used, file ownership); message after M0 and after M1 spike verdict.
- M0 design: Skew/RootsS.lean (symz d B = D*cartan B; form invariance under Kac.r (cartan B) i; real-root norm
  2 d_i + coroot divisibility; rootLen, corow, reflMatS; reflMatS = word in simple reflections; closure),
  Skew/UnfoldS.lean (Kac positivity for symmetrizable via unfolding to symmetric GCM on Σ i, Fin d_i with
  edges x≡y mod gcd, multiplicity m_ij/lcm; φ(x)_{(j,y)} = x_j intertwines s_i with orbit product; rotation
  symmetry => same sign), Skew/NZS.lean (corollary of exchange_ofS), Skew/CompanionS.lean (U with diag d,
  Uᵀ-U = Om d B, U*coxeter = -Uᵀ).
- M0: Skew/RootsS.lean BUILDS (symz, rS, bil_symz_r, realRoot_symz/rootLen/..., corow, reflMatS,
  reflMatS_eq_prod, realRoot_reflMatS, realRoot_neg). Names avoid `IsRealRoot.` prefix (dot-notation clash).
- Next: Skew/UnfoldS.lean: Kac positivity via unfolding (Atil on Σ i, Fin (d i).toNat; Nat.count_modEq_card for
  row sums; Lst i = finRange N filtered by orbit; intertwining by induction on nodup sublists; rotation R and
  List.Perm.prod_eq' for orbit products).
- M0: Skew/UnfoldS.lean BUILDS: unfolding Atil/At, rowSum_Atil, orbProd_phi, prod_liftW_phi, rotation Rr,
  **realRootS_sign** (Kac positivity for symmetrizable GCM via unfolding + library Kac.realRoot_sign).
- M0 DONE (2026-12-08): Skew/RootsS (256), UnfoldS (455), CompanionS (137), STStmtS (46), CheckAxioms. All
  headline thms standard axioms. BLUEPRINT §8 (interfaces for M1/M3/M4) written. Next: message main, M1 spike.
- 2026-12-08 coordinator: M0 verified+committed (04b71715). Proceed with M1 spike; message verdict.
- M1 spike plan: Skew/ST/RepS.lean: abstract k-species datum SpeciesS (fields F i, arrows p with fields E p ⊇
  F(src p), F(tgt p), all over k); RepS with V i F_i-spaces, arr p : E p ⊗[F src] V src →ₗ[F tgt] V tgt;
  Ringel map via AlgebraTensorModule.lTensor E E f restricted to F tgt; Euler: hom−ext = Σ d_i x_i y_i −
  Σ_p e_p x_src y_tgt. Then existence over ZMod 2 with GaloisField 2 d_i (FiniteField.nonempty_algHom_of_
  finrank_dvd). Typeclass test: Module F' (E ⊗[F] X), Module k ((E⊗X) →ₗ[F'] Y) found automatically;
  FiniteDimensional F' (E⊗[F]X) NOT automatic (derive via E-finite + tower). SMulCommClass F' F E needs instance.
- M1 SPIKE DONE (2026-12-08): Skew/ST/RepS.lean (346 lines): SpeciesS, RepS, deltaS, euler_generalS, eulerS,
  exists_realizing (ZMod 2, GaloisField). Axioms clean. Verdict: feasible (BLUEPRINT §9). Next M1 layers:
  SubRepS (flatness), LESS, Ext1S (End division ring), MutationS (End-basis universal maps), Noncrossing...,
  HurwitzS, Reach/Braid/Descent => speyerThomasS.
