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
