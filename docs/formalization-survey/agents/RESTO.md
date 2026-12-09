# RESTO journal

## Goal
Phase 1: docs/formalization-survey/resto/PLAN.md (definition of restoring group, wiki structure theorems with
proof sketches, correctness assessment, dependencies); message coordinator.
Phase 2: Lean in lean/QuiverMutation/Restoring/: (1) embedding in GL_r(Z), r = corank; (2) rank 2 => free;
(3) corank 2 => trivial or Z; then torsion-free, abelian rank <= rank/2, F2^t bounds, rank-4 hyperplane stabilizers.

## Current state
2026-12-09: Phase 1 DONE (resto/PLAN.md). Phase 2 DONE as far as feasible; all in lean/QuiverMutation/Restoring/
(2367 lines, axioms clean, build: lake build QuiverMutation.Restoring.CheckAxioms):
- T1: kernel_determination, actPerm_eq_of_tr_eq, tr_eq_of_actPerm_eq, orbit_injective, kernelRep_injective,
  restoringGroup_embeds_GL, finrank_kerLat_add_rank (Defs.lean, Embed.lean).
- T6: restoringGroup_isFree (Moves, RankTwo, Panel, Free, FreeMain).
- T5(a): corank_two_structure (SL2.lean, CorankTwo.lean).
- Corollary: restoringGroup_cyclic_of_rank_two_corank_two, restoringGroup_cyclic_four (RankCorankTwo.lean).
NOT done: T5(b) (no involutions in corank 2; open statement in PLAN.md §5), general torsion-freeness (T2),
abelian rank law (T8), corank law (T7), vertex law (T9), rank-4 (T10): need CAT(0)/Woodhouse/rep theory.

## Plan
1. Read wiki page + linked notes.
2. Write PLAN.md.

## HANDOFF
- PLAN.md is the reference (definitions, assessments, §5 open statement (b)). Numerics: resto/run_checks.py/log;
  certificates: resto/fricke_identity.py, fricke2.py, gen_lean_cert.py -> cert_key.txt.
- Final report sent 2026-12-09. Possible continuation: T5(b) (see §5 and the T5 analysis entry in the Log).

## Log
- 2026-12-08: created dirs + journal.
- Read COMMON, wiki, NOTE, FLAT-DECIDABILITY (restoring sections), PROVER-PROMPT-DECIDE F9-F12/D6.
  Prover log = prover-logs/improved-gadget-3.txt (27988 lines). Defs: 3724-3890 (kernel det, corank 2 cone),
  rank-2 free ~5314-5600, cube complex 5620-5690, rank law ~5800-6130.
- IDEA (definition): G(P) = restoring words / (act identically on every skew frozen extension). Prover's exact def (log 3792).
  rho: G(P) -> GL(ker P) well-defined via charge conservation q.u invariant (frozen row q, kernel u) + q->q.w bijective.
- IDEA (free action): G(P) acts freely on state set X = states reachable from (P,v): h.(mu_w P, T_w v) = (mu_w P, T_w R_h v);
  well-defined + free by kernel determination. No cube setwise fixed (would need zero row => decrease contradiction).
- IDEA (torsion via averaging): for finite H, ubar(y) = sum_h u(hy) commutes with transport; greedy-descend averaged
  state to a weak source (B*,f*); loop z->hz normalizes to f*-flat word. If (B*,f*) strict => h=1. Gap: flat steps.
- Library: Tang/Normalize.lean St/Good/normalize/normalize_strict work on general ι with active predicate, so frozen
  extensions are covered (state = full extended matrix + v extended by 0). NoFlat.step => all states reachable by
  strict paths are NoFlat (no flat steps anywhere in X).
- DEF CHOICE: G(P) := subgroup of Perm(Ext P), Ext P = Sigma m, {E on Fin n ⊕ Fin m skew, E|inl = P}, generated
  as {act w | w restoring}. rho: G(P) ->* GL(ker P) via choice of word, well-defined by charge conservation.
- (3) analysis: corank 2 linear part via integer recurrences x_{k+1}=t x_k - x_{k-1} (det 1) / + (det -1):
  det1: t<=-2 impossible, t=2 => R=1 (kernel det), |t|<=1 => order 3/4/6 impossible (v+Rv+R^2v=0 or R^2=-1, R^3=-1);
  det -1: t != 0 impossible (infinite descent), t=0 => involution. So only det-1 hyperbolic (t>=3) or involutions.
  G+ cyclic needs boundary rays of orbit cone (real geometry) + discreteness (trace>=3). Involutions need torsion
  argument: CAT(0) fixed point / median-graph interval = downsets of heap poset; poset lemma with order-reversing
  involution tau easy (D = {p<tau p} ∪ {p || tau p, lambda p < lambda tau p}). Hard part: heap/interval structure.
- Read prover: corank law (4896-5125: rep theory + neg-eigenvalue lemma; needs faithful action on span of orbit
  cone - OK by kernel det), rank 2 free (5314-5475, graph of matrices+panels, pi_1), cube complex (5620-5676),
  Coxeter embedding (7790-7873: refined labels (i,[row_i]), RACG; route to torsion via RACG involution structure),
  rank-4 hyperplane (6204-6268). Mathlib: NielsenSchreier has IsFreeGroupoid + endIsFreeOfConnectedFree, but no
  IsFreeGroupoid instance for FreeGroupoid (would build from Groupoid.Free.lift/lift_unique).
- NEXT: numerics script docs/formalization-survey/resto/restoring_bfs.py (BFS states, kernel transports, torsion and
  commutation checks in corank 2), then PLAN.md.
- Library for (1): KDesc/Frozen.lean has XMat, actBlock, actBlock_gmutateSeq, extV, run_extV, good_extV,
  sInc_extV_iff; KDesc/Descent.lean IsStrictSource, StrictPath.sum_add_length_le, St.run_reverse; GMat gmutate_gmutate,
  gmutateSeq_reverse; Normalize run_mulVec (charge conservation).
- IDEA (involutions): reduced length of an element is vector-independent (moves depend only on matrices). Family of
  g-invariant equivariant vector fields F_h(y)=u(hy)+u(hgy); descent of F ends at weak source; strict => contradiction
  (kernel det at (B*,F(y*))). Gap: exact flats. RACG route (refined labels) needs Tits word problem + involution
  structure: heavy.
- numerics running: docs/formalization-survey/resto/run_checks.log (own log; never read .output files).
- WIKI CORRECTION (T4, for coordinator): "abelian coupling | for **finitely generated** 𝒢(P) only (prover Thm 2,
  log 7987-8060): after a basepoint change, 𝒢(P) = {(g_j) ∈ ∏ G_j : Σ_j Δ_j(g_j) = 0}, where the G_j are the
  projections to the irreducible factors of the parabolic closure in the refined-label right-angled Coxeter group
  (pairwise disjoint mutation supports I_j, zero cross entries) and Δ_j : G_j → Alt_C(ℤ) is the additive
  correction that the local word of g_j makes to the principal block on the vertices C outside ∪I_j (a homomorphism)
  [paper; the previous wording dropped finite generation and left Δ_j undefined]".
- 2026-12-08: coordinator approved plan (T1 -> T6 -> T5(a)+(b); claim T5 only if (b) closes).
- 2026-12-08: T1 built + axioms clean. Defs 300ish lines, Embed ~130.
- T6 DESIGN (2026-12-08): (i) Restoring/Moves.lean: Step/Moves (EqvGen of cancel u++k::k::u' -> u++u', comm
  u++k::j::u' -> u++j::k::u' if gmutateSeq u B k j = 0), bubble_moves/normalize_moves (copy of library proofs with
  move tracking), loop at strict source => Moves P w []. (ii) rank 2: Pfaffian identity => zero-pattern transitive
  (rows nonzero since reachable vectors > 0). (iii) panel nodes (L, can B L), can = mutate rows k in L with
  B k j0 < 0 (j0 = least index outside L). (iv) V = reachable matrices ⊕ panel nodes, arrows PLift(Prop),
  Quiver.FreeGroupoid V, IsFreeGroupoid instance from lift/lift_unique, NielsenSchreier.endIsFreeOfConnectedFree.
  (v) pathTo B w C (h : mutateSeq w B = C) : B ⟶ C with explicit target to avoid casts; Moves => equal pathTo;
  functor to groupoid of Ext-bijections gives End ≅ restoringGroup.
- 2026-12-08: Restoring/Moves.lean built (normalize_moves, moves_nil_of_tr). Next files: RankTwo.lean (pf_identity via
  4x4 det = Pf^2 + rank_submatrix_le + injective mulVecLin; rank_mutate via gmutate_eq_FT_mul_mul; zero_trans;
  rows nonzero for reachable matrices), Panel.lean (class L = {j : B k j = 0}; canon list
  (finRange n).filter(odd count); actW over commuting letters depends only on parity; can B L = mutateSeq
  (flip list: i ∈ L, B i j0 < 0) B, j0 = min of complement), Free.lean (V, quiver, FreeGroupoid, IsFreeGroupoid,
  pathTo, iso with restoringGroup via Phi: sigma -> pathTo P (word sigma) P).
- 2026-12-08: RankTwo.lean (pf_identity, zero_trans, rank_mutateSeq, row_ne_zero_of_strict) and Panel.lean
  (PZ, gmutateSeq_parity, Good2, cls, cls_eq_of_mem, pz_cls, cls_mutate, FirstNeg, flipList, can, can_mutate) BUILT.
  Next: Free.lean. Design: V := {B // Reach P B} ⊕ {q : Finset × Mat // ∃ B k, Reach P B ∧ q = (cls B k, can B (cls B k))};
  Hom (inl B) (inr q) := PLift (∃ k, q.1 = (cls B.1 k, can B.1 (cls B.1 k))), else PEmpty. FG := Quiver.FreeGroupoid V.
  letterHom B k B' h := of e(B,p) ≫ inv (of e(B',p)), p = panel(B,k) (same object for both edges);
  pathTo with explicit target. Cast lemmas L1/L2 by subst + Subsingleton. Psi := lift into Ext-groupoid T.
- 2026-12-08: Free.lean BUILT: freeGroupoid_isFree (IsFreeGroupoid for Quiver.FreeGroupoid; note this Mathlib's
  Quiver.{v} has Hom in Type v, use Quiver.{0}), PV/pvQuiver/FG/mo/po/edge, edge_zz/edge_back/edge_there_back/
  edge_via, moves_mutateSeq, good2_of_reach, pkey_mutate, letterHom, pathTo, pathTo_append, pathTo_start,
  letter_cancel, letter_comm, pathTo_moves. NEXT: FreeMain.lean: TG groupoid (Hom = Ext ≃ Ext), prefunctor phi via
  flipList words, Psi0 = FreeGroupoid.lift phi, Psi0(letterHom) = actW [k] (parity lemma on extension),
  Psi0(pathTo) = actW w, path induction (every r ⟶ x is pathTo or pathTo ≫ edge), connectivity, MulEquiv, IsFreeGroup.
- 2026-12-08: FreeMain.lean part 1 BUILT (extEquiv, TG groupoid with tgEquiv/tgApp, phi, Psi0, psi_edge,
  psi_letter (parity on extension via count_map_inl'), psi_pathTo, pathTo_panel, corner_corner, HomShape).
  Panel.lean refactored: count_flip_mutate lemma. NEXT: hom_shape (Quot + Path induction), fg_connected,
  endHom, bijectivity, restoringGroup_isFree.
- 2026-12-08: T6 COMPLETE (FreeMain.lean: hom_shape via quot_cons + erw, fg_connected, endHom', bijective,
  IsFreeGroupoid.endIsFreeOfConnectedFree + IsFreeGroup.ofMulEquiv). Axioms: propext, choice, Quot.sound.
- 2026-12-08 (T5 analysis, for successor):
  (b) involution exclusion NOT found. Reductions proved on paper: involution g cannot fix a cube (zero rows);
  if X^{f0} (f0 = v + R_g v, fixed by R_g) contains a strict source then g = 1 (g acts trivially on X^{f0},
  fixes its strict source S', kernel determination at S'); i.e. (b) <=> greedy descent from (P, f0) ends at a
  STRICT source. Obstruction: exact flats at the averaged weak source. Weighted families F_S(y) = sum_{h in S}
  (u(hy)+u(hgy)) are all g-invariant, but for G = {1,g} they all coincide. Heap/median route needs interval
  theory with arbitrary endpoints (only orbit points have descent theory). RACG route needs Tits normal form.
  (a) plan (integral + slopes): (a1) Cayley-Hamilton recurrences on coordinates of R^k v (positive integers):
  nontrivial => det 1 & tr >= 3, or det -1 & tr 0 (R^2=1). (a2) slopes s(x) = l1(x)/sigma(x) of orbit O = G v:
  every det-1 R acts on [inf, sup] increasingly (Mobius), fixes inf and sup; hyperbolic has exactly these two
  fixed points => common eigenvectors => G+ abelian; discreteness (tr >= 3) => cyclic. ~1k lines.
- 2026-12-08: coordinator: proceed with T5(a) (do not call it T5). (b) open statement written in PLAN.md §5.
  T5(a) INTEGER PLAN (no reals!): classification via recurrences; G+ abelian via: for A != 1 in G+ (t>=3),
  I_A(Y) := trY^2 + tr(AY)^2 - t trY tr(AY) <= 0 for Y in G+ (min argument on p -> tr(A^p Y)); identity
  I_A(h A^m h) = kappa * tr(hA^m)^2 - (t^2-4), kappa = tr[A,h]-2 (certificate: resto/fricke_identity.py,
  cert_key.txt); kappa>=1 => tr(hA^m) bounded => contradiction (max argument). Cyclic: A of minimal trace,
  h A^{m0} at the min of tr(hA^m); Fricke tr(XY)tr(XY^-1) = trX^2+trY^2-2-tr[X,Y] (resto/fricke2.py) gives
  sigma^2 (t-2) <= t^2-4 => sigma < t. Files: Restoring/SL2.lean (pure algebra), Restoring/CorankTwo.lean.
- 2026-12-08: SL2.lean BUILT (seq_inv_nonpos, seq_not_bdd, seq_classify, seq_const, cayley_hamilton2,
  eq_adjugate_of_mul_eq_one, add_adjugate, span_mul_self/adj, det_smul_add, fricke, key_identity (certificate)).
  NEXT: CorankTwo.lean: kb (finBasisOfFinrankEq), kmat, kmat_mul/one/injective, det ±1, kmat_inv=adjugate,
  positivity + recurrence => kmat_classify; Gplus subgroup (det 1), index ≤ 2 via hom to ℤˣ; abelian (K10);
  cyclic (K11) => corank_two_structure.
- 2026-12-08: T5(a) COMPLETE: Restoring/CorankTwo.lean corank_two_structure (∃ H cyclic, index ≤ 2, outside
  elements involutions), kmat_classify, gplus_comm, gplus_cyclic; axioms clean. Idea next: rank 2 ∧ corank 2
  (e.g. n = 4) => free ∧ virtually cyclic => no involutions => cyclic torsion-free (full T5 in that case).
- 2026-12-09: RankCorankTwo.lean (rank 2 + corank 2 => cyclic, torsion-free). Final report.
