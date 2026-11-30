# CAP Lean blueprint journal

Task: produce docs/adjacent-descent/CAP-LEAN-BLUEPRINT.md — milestone plan to formalize
`EntryBoundOK E n β` (UserImpl/AdjNo.lean) for explicit E of CAP.md.

## 2026-11-21

- Start. Plan: read CAP.md, AdjNo/AdjModel/AdjYes/No/Model.lean, user-impl/lean-journal.md;
  then grep library for reusable estimates (SmallWild, SmallSeed, Liouville, tu_arrow, GenSection,
  axis_chamber, SecFrame, prop_descent, DepthDescent, SpectralExists, Perron, Gset, Certexists).
- Next: read CAP.md (wc first).
- Read CAP.md. Proof chain: Step0 genericity (S + Eisenstein degree n+1 vs <= n, transport(a), perron(e));
  Step1 particles (Lemma 1.1) + window W; Step2 counting R=H0/hmin; Step3 frame matrix M^{-1}=U^{-1}M^T V;
  Step4 aux delta-good s' + Lemma heights + <= n wall crossings, each x(1+sqrt(2Theta)); Step5 Liouville in
  K=Q(rho,2^{1/(n+1)}), degree d=n(n+1); Step6 Sage normalization (S) -> s~ interval; Lemma 9 closed form.
  Frames: from Lambda(B) via Prop anyclass. Thm 2(b) is what EntryBoundOK needs.
- Next: read AdjNo.lean (EntryBoundOK def + capped_iff_of_entryBound), then AdjModel.lean.
- Read AdjNo.lean. EntryBoundOK E n β := EntryBoundOKAt E n β (sageS n); E : ℕ. InScope: ∃ B0 skew upper
  connected wild, mutateSeq ks B0 = relabel π B; maxAbs B ≤ β; InLambda B σ; SageSelected.
  AdjBeaconOK U s ψ: EigenOK + IsEchelon vp, vm + ψ = beaconOfR (sign flip via signForm).
  VisitedBounded U ψ E := ∀ C, Visited U ψ C → EntriesLe E C. Existing transport: isTransport_of_inLambda',
  TF.transport (κp κm with lp = -κp p∘L, lm = -κm q∘L), DerivedModel.transport_axis, phiU_generic',
  adj_descent_correct, heights_pos_of_transport, TF.exists_generic_s (rational s only).
- Next: read AdjModel.lean.
- Read AdjModel.lean. Visited.reach (ReflTransGen AStep from initFamily, unitri Gram), Visited.heightInv
  (0 ≤ ev ψ (C i) ≤ max_j |ψ j|, H0 = max|ψ_j|). EntriesLe E C: ∀ i j, |C i j| ≤ E (ℤ). adj_capped_halts,
  adjReturnsCapped_iff_of_bounded exist. Positivity of heights needs genericity at sageS.
- Next: grep Model.lean / No.lean for EigenOK, IsEchelon, BeaconOK, signForm, SageSelected, eigenOK_* lemmas.
- (S) IS in the model: IsEchelon (Model.lean:296) appears in BeaconOK and AdjBeaconOK; eigenOK_unique
  (No.lean:304) uses it; eigenOK_lambda gives lp = sd.ρ, lm = sd.ρ⁻¹; eigenOK_theoremB gives sign rule
  via sageVm. Missing: vp ∈ Q(ρ)ⁿ with explicit adjugate row (a/a_{k0}) and conjugate bounds.
- Next: survey lean/QuiverMutation directory and grep for Liouville / separation / chamber width.
- Library: 180 files, ~61k lines. Bound files found: Liouville, LiouvilleEigen, LiouvillePoly, AdjBounds,
  AdjEigen, Sizes, KBound, NuBound, PsiBound, StdChamber (wide standard chamber, etaW), SmallWild
  (small certificates via slice frame Q1), Bounds (goods, descentbound counting). Axioms/Dyer: no axioms.
- Next: list theorem statements of Liouville*, AdjBounds, AdjEigen, Sizes, Bounds.
- Liouville infra: liouville (minpoly ℤ conj bound), liouville_of_root, liouville_eigen(_real) (integer
  matrix eigenvalue, row sums), liouville_poly (f(ρ), spectral mapping roots_aeval_subset),
  norm_adjugate_le, adjVal/adjPoly/adjVal_lower, adjugate_simple_eig, Sizes: companionInv_rowsum_le
  (A^{n-1}), cox_abs_le, cox_eigenvalue_le (Θ), rho_sub_one_ge. All single-field Q(ρ), degree n.
  Step 5 needs degree n(n+1) in Q(ρ, s²): new (embedding/minpoly or Kronecker spectral mapping).
- Next: StdChamber/SmallWild/KBound statements; grep goods, heights, chamber, slice, Intermediate.
- Bounds.lean: goods (2n+1 grid, n+1 δ-good), card_wpos_le (Lemma 2 counting in WPos B w with simple
  heights ≥ h), descent_steps_le, DerivedModel.heights (φ_u(β)/√u ≥ min(δ,2)√|p q| at δ-good u),
  DerivedModel.scale (|sκp| = √(|κpκm|/u)), DerivedModel.descentbound (DStep; hP : PosSys = WPos B w).
- Next: StdChamber std_height(_simple), SmallWild wild_coords, KBound K_le/K_ge statements; grep WPos.
- StdChamber: std_width/std_chamber (δ-good u in the STANDARD chamber with δ ≥ etaW/(2(1+etaW))),
  std_sign, std_nonvanishing, std_height_simple, std_height (simple heights ≥ min(δ,2)√(nuLow·|ℓ⁺·y⁺|)·√u).
  Idea: work in the frame of the slice quiver Q_Σ whose standard chamber is the chamber of φ_u; then
  frame matrix M = transport L_Σ, g_v = L_Σ⁻¹ e_v, and hgram gives M⁻¹ = U⁻¹ Mᵀ V directly.
- Next: SmallWild wild_coords, KBound K_le/K_ge, TheoremBp; grep slice/TheoremM/GenSection/tu_arrow.
- SmallWild: abs_coord_le (|z_v| ≤ |φ(z)|/h for sign-coherent z, simple heights ≥ h), abs_mulVec_le,
  coxPow_mulVec_le, weights_le, wild_coords (std chamber of slice quiver at δ-good u; Kc/nuLow).
  WPos usages: Descent.lean:198, DescentSeed.lean:190, AdjDescent/Correct.lean:226, Slices.lean:212,
  AnyClass.lean:43 (∃ w π, IsW w ∧ PosSys = WPos B w ∧ L Γ i = w e_{π i} at terminal).
- Next: read those statements (Descent/DescentSeed/Correct/Slices/AnyClass).
- Slices.lean slicechamber: generic u -> section k, w, σ with PosSys = WPos B w, slice Gram V upper unitri
  obtuse, quiverOfGram V mutation-equiv. So frame matrix M = W⁻¹L, U = MᵀVM is pure algebra.
- KEY RISK found: Lemma 9 slack is only ~(5.02n²+2.27n+0.61)ℓ in the bounding chain (top 4 coefficients
  of c(n) are matched exactly). So Lean must reproduce CAP's constants (no n!c^n adjugate bounds, no
  etaW-based chamber widths). Existing etaW/nuLow/Kc route likely too lossy -> need numeric gate.
- Next: read nuLow, Kc, Kg, cBound definitions and K_le/K_ge, nu_lower statements to compare.
- Compared constants: Lean nuLow (NuBound) ~ (n·n!·c^n)^{-n}: ln(1/nuLow) ≈ n³ ln(1+T), i.e. n⁴/2·ℓ for
  T≈√(2Θ) — BETTER than CAP's ν_* (≈ n⁴ℓ). Kc, Kg ~ n³ℓ. etaW route (std_chamber width) ~ 2n³ln(1+T) ≈ n⁴ℓ:
  too big (ln E ≈ 1.25 n⁶ ℓ > n⁶/2). weights_le uses T = n + n(1+β)^n (not sqrt) -> need sqrt refinement.
  Plan: Route B = goods + DerivedModel.heights + nu transfer + K_le/K_ge scale + ≤ n wall crossings.
- Next: Intermediate.lean, GenSection (tu_arrow), Swap/TauShift/MakeSource/SecFrame for wall crossing.
- Found T-versions (no derived model): GenSection (IsSection, IsMove, SecFrame: a move at i replaces w by
  w s_i = wall crossing!), axis_chamber, SecFrame.sliceChamber, Q1Axis.standard_axis + TheoremBpT port
  (slice quiver's standard chamber = axis chamber at u₁ = u c₋/c₊), Intermediate (coinciding walls, (c)
  wPos_mul_simple). Need to check whether DerivedModel/[D.Extra] is a hypothesis (Bounds.heights uses it).
- Next: grep axiom, DerivedModel instance/Extra, T-version of heights; Print axioms of key theorem later.
- DerivedModel is a structure that NO axiom asserts; [D.Extra] results (DerivedModel.heights, Slices.slicechamber,
  DerivedModel.descentbound, prop_descent_terminal D-version) are conditional -> NOT usable. Must use T-versions
  (tu, GenSection, GenPSet, DescentT, AxisFacts, TheoremBpT, StdChamber).
- Next: grep axis_chamber, sliceChamber, slice_pset', secFrame_exists, IsMove, standard_axis T-port.
- Analysis so far: Step 0 in Lean = prove hugen (∀ x, tu sd x ≠ u) at sageS via vp,vm ∈ Q(ρ) (echelon +
  adjugate row) + finrank Q⟮s²⟯ = n+1 > n ≥ finrank Q⟮ρ⟯; then theoremB_at_adj-proof works at real s
  -> bonus: uncapped program halts at best class at DEFAULT s (currently "Not covered").
  Step 5 options: Kronecker integer matrix N = C₂⊗F(c)G(c⁻¹) + I⊗H(c)K(c⁻¹) + liouville_eigen (row sums)
  vs Galois embeddings. Step 4: wall correspondence to slice quiver + std_height + K_le/K_ge + crossings.
- Next: Gstar.lean (Lemma gstar, T-version heights?), Gset, Certexists, DepthDescent docstrings; kronecker grep.


## [resume 2026-11-24, new agent] Reading journal first, then CAP.md, then pending Lean files; deliverable CAP-LEAN-BLUEPRINT.md
- Next: read CAP.md in full (constants matter for Lemma 9 slack).
- Read CAP.md 1-220 (setting, constants, statements, Step 0). Next: 220-450 (Steps 1-5).
- Read CAP.md 220-430 (Steps 1-6). Next: 430-633 (Lemma 9 closed form, numerics).
- Read CAP.md fully. Slack: ln E bound has (5.02n^2+2.27n+0.61)l slack; ln Gbar enters x(n^2+n-1), so per-unit slack in ln Gbar ~4.4l (n=3) to 5l. BUT a better leading term elsewhere (Lean nuLow n^4/2 vs CAP nu_* n^4) gives big room. Next: list lean files + sizes.
- Next: NuBound/KBound statements + defs (nuLow, Kc, Kg, cBound) for constants.
- NuBound: nuLow n b = 1/((max 1 (n(1+b) n! cB^n))^(n-1) n n! cB^n), cB=n(1+b)^n+(1+b)^n+1; nu_lower_of (no D.Extra, needs ellP v, ellM v != 0). ln(1/nuLow at b_Q~sqrt(2Th)) ~ n^4 l/2 vs CAP n^4 l. Next: StdChamber + KBound statements.
- StdChamber: std_height (B slice quiver, delta-good wrt its own tu, standard chamber hlev) gives simple heights >= min d 2 sqrt(nuLow*|ellP.yp|) sqrt u. std_chamber/etaW is lossy (skip). Next: KBound statements.
- KBound: Kc,Kg ~ exp(n^3 l) (order frame of user B, b user); K_le/K_ge no D.Extra. Next: Bounds.lean statements (goods, heights, scale).
- Bounds: goods (pure real, no D) ok; heights/descentbound are D.Extra (skip); scale (Bounds.lean:543) is D-free: lp=kp ellP o L, lm=km ellM o L, chiR U zp zm = kp km chi(ym,yp). Next: module docstrings of NuTransport, PsiBound, Gstar, SmallWild, Q1Axis, TheoremBpT, Intermediate.
- Gstar.lean docstring: gstar = slice-chamber simple heights >= min(d,2) sqrt(nuLow(n,T)|lP.yP|) sqrt u, T=n+n(1+b)^n (no sqrt!). NuTransport: nu invariant under slice transport. Next: Gstar/NuTransport/SmallWild statements, check D.Extra.
- KEY: Gstar.gstar (Gstar.lean:133) is D-FREE: delta-good u for B => PosSys=WPos B w and simple heights >= min d 2 sqrt(nuLow n (wT n b)|ellP.yp|) sqrt u. wT=n+n(1+b)^n lossy (no sqrt, and uses b of B not trace of c). Need gstar variant with slice weight bound floor(sqrt(n+tr c)). Next: Liouville*, Sizes, AdjBounds statements.
- Liouville: liouville (minpoly Z conj bound, C), liouville_of_root (monic g), liouville_eigen(_real) row sums, liouville_poly (f(M) spectral). norm_adjugate_le n! c^n (CAP uses (n-1)!(2Th)^(n-1)); companionInv_rowsum_le A^(n-1) ok; cox_eigenvalue_le nA^n; rho_sub_one_ge. Next: AdjNo EntryBoundOK/InScope defs exact text.
- Next: read AdjNo.lean 50-180 (defs) and 560-640 (best class use).
- EntryBoundOK quantifies all n,b: n=2 in scope (wild Kronecker b>=3) -> blueprint must cover n=2 (A>=4); CAP Lemma 9 assumes n>=3. Next: AdjNo theorems 180-640 (statement heads).
- Next: theoremB_at_adj full statement (AdjNo 277-300) + IsTransport def + TF/exists_generic_s grep.
- Next: IsTransport def (AnyClass:25), isTransport_of_inLambda statements, DescentT phiU_generic + exists_generic_s + main DescentT theorems.
- Frame = IsTransport B0 U L (AnyClass:25), from isTransport_of_inLambda (ProperOrders:146, n=m+1). DescentT.transport (D-free) gives kp km. Next: axis_chamber, Intermediate, WalkT docstring, trace lemma, uval def.
- axis_chamber (GenSection:928, D-free): generic u -> section k, tu x<u iff x.1<=k x.2, SecFrame B k w, PosSys=WPos B w. Intermediate orthogonality is D.Extra -> use GenSection moves instead. Next: GenSection statements (IsSection, IsMove, SecFrame).
- GenSection: IsMove, exists_move_toward (secDist decreases), SecFrame.move (w -> w s_i), secQ B k = sign-flipped B (same weights!), SecFrame Gram = secE B k. So slice weights = B0 weights; gstar wT loss avoidable. Next: read gstar proof (Gstar.lean 100-208) + IsMove def.
- gstar proof read: wT loss only from trace->weights_le on quiverOfGram G; fix = |quiverOfGram G ij| = |B ij| via SecFrame Gram secE (secQ = sign-flipped B). Plan constants: nu=nuLow n b0, b0=Nat.sqrt(n+nA^n) (B0 weights via sum_sq_le_trace + charpoly eq), xi<->Kc (K_le at (k0,k1) since |vp k0|=|vm k1|=1), kappa1=1+b0, max|V|<=b0. Step5 via Kronecker N=I(x)G(c)+C2(x)F(c). Next: write numeric gate script in scratchpad.
- Wrote scratchpad/lean_cap_gate.py (CAP, L0 unsharpened gstar, L1 existing adj bounds, L2 sharpened minors). Next: run it.
- Gate result: CAP chain reproduces CAP table (5,3)->14048.7. L1 (existing adj bounds + sharpened gstar) worst ratio lnE/(ceil c(n) l) = 0.828 (n=2,b=3), 0.702 (n=3), ->0.51; L0 (unsharpened gstar) FAILS n>=3 (1.06..23). So CAP E survives; gstar sharpening mandatory. Next: test lazy variant (no sqrt trick in ht) + n=2 symbolic.
- Lazy variant (no sqrt trick in ht numerator) still passes: worst 0.934 (n=2,b=3), 0.814 (n=3). Next: find visited->real-root invariant lemma, ellM def in SpectralData, companionAt def, sum_sq_le_trace.
- ellP = ym.U0, ellM = yp.U0 (Spectral.lean:133/136) -> K_le matches after transport. Next: reach_inv statement (AdjDescent/Correct:137), Visited.reach/heightInv statements, Trace sum_sq_le_trace.
- reach_inv (AdjDescent/Correct:137, D-free): reachable Gamma -> L Gamma a in PosSys(phiU u) (eta>0). Next: grep EigenOK/IsEchelon/eigenOK_lambda/adjugate_simple_eig locations + Mathlib X_pow_sub_C irreducibility lemmas.
- (find / timed out; rerun targeted, not reading .output.) Next: same grep with lean/.lake path.
- pq_ne_zero (GenPSet:355) = Perron(e) T-version; adjugate_simple_eig in AdjEigen:79; IsEchelon Model:296; EigenOK Model:327; eigenOK_lambda No:123. Next: Mathlib grep (X_pow_sub_C irreducible, Eisenstein, adjoin.finrank, spectrum.map_polynomial_aeval, kronecker).
- Mathlib has X_pow_sub_C_irreducible_of_prime_pow/_of_odd, IsEisensteinAt.irreducible, adjoin.finrank, spectrum.map_polynomial_aeval_of_nonempty, Kronecker. Next: grep CoxInv (c^-1 ~ c), tclass real root lemma, isConnected_of_mutateSeq_eq, IsWild def; n=2 small-b numerics.
- CoxInv: charpoly_coxInv (46), coxInv_abs_le (78); tclass_isRealRoot ProjRoots:125; isConnected_of_mutateSeq_eq ConnMut:57; charpoly_eq_of_conj CoxConj:22. Next: n=2 small-b numerics, then CoxInv statements.
- L1 n=2: b=1 0.915, b=2 0.853 (out of scope anyway: rank-2 wild needs |b|>=3). Next: lazy at n=2 small b.
- Lazy fails n=2,b=1 (1.025; out of scope but would need rank-2 lemma) -> recommend sqrt-trick version. Plan b-row from adj(rho I - c^-1) (polynomial in rho, uses charpoly_coxInv/coxInv_abs_le) with cB*=2nA^n+1. Next: rerun gate with X1 from cB*.
- cB* gate: worst 0.849 (n=2,b=3), 0.702 (n=3). Symbolic n>=3 bound derived: lnE_L <= (n^6/4+1.25n^5+6.75n^4+8.5n^3+2.98n^2+0.23n) l < c(n) l. Next: n=2 b=1,2 with cB*.
- n=2 with cB*: b=1 0.945, b=3 0.849, b->inf 0.758; n=3 0.598..0.701. CAP E survives for all n>=2,b>=1 with recommended chain (sqrt trick + sharpened gstar + existing adj bounds). Next: write CAP-LEAN-BLUEPRINT.md.
- Patching docs/adjacent-descent/cap/lean_cap_gate.py to add LR (recommended: cB*=2nA^n+1, sqrt trick) and LZ (lazy) variants.
- Gate script final (cap/lean_cap_gate.py): LR worst 0.945 (n=2,b=1), 0.849 (n=2,b=3), 0.702 (n=3), ->0.511; LZ fails n=2 b<=1 (1.065), L0 fails n>=2. Next: Write CAP-LEAN-BLUEPRINT.md.
- Wrote CAP-LEAN-BLUEPRINT.md. Next: verify remaining cited line numbers (beaconOfR, astep_neg, capped_iff alias, sliceChamber, eval_adjPoly) and fix an M10 sentence.
- Verified: beaconOfR AdjNo:68, astep_neg 205, capped_iff alias 183, SecFrame.sliceChamber GenSection:1065, eval_adjPoly AdjBounds:35. Fixing blueprint refs.
- DONE 2026-11-24: CAP-LEAN-BLUEPRINT.md written (M0-M11, ~3000 lines Lean est.). Verdict: CAP's E survives
  (LR chain worst ratio 0.945 at (2,1), 0.849 at (2,3), 0.702 n=3, ->0.51); no Sage diff change. Mandatory:
  gstar_sec (slice weights = B0 weights; wT route fails). Riskiest: M8.1 Kronecker-Liouville (fallback:
  field embeddings). Time sink: M10 closed form. Gate script: docs/adjacent-descent/cap/lean_cap_gate.py.

## 2026-11-29 Task 3 (parts A, B): genericity at sageS (M0) + Tier 2 rules (Pair, Flip)
- Start. Plan: read theoremB_at_adj proof (AdjNo:277) to find where rational s enters (TF.exists_generic_s),
  then M0.1 (echelon = adjugate row, entries in Q(ρ)), M0.2 (degrees), M0.3 (tu x ≠ u at sageS) in
  UserImpl/CapGeneric.lean; then sageS versions of adj_no_best_class_heights / adjRules_no_best_class(_capped).
- theoremB_at_adj uses rational s only through TF.exists_generic_s giving hsgen : ∀ x, tu sd x ≠ A/s²
  (A = −κm/κp from TF.transport). Plan: generic version theoremB_at_adj_s at a fixed real s > 0 with
  hgen : ∀ β : Vec n, lp·β ≠ 0 → s²·(lp·β) + lm·β ≠ 0 (derive hsgen via β = L⁻¹ tclass, pq_ne).
  M0.1 via K-linear algebra: det(Nᵀ − ρ) = 0 over K = ℚ⟮ρ⟯ → K-kernel vector w → eq_smul_of_eigvec → echelon v = w/w_k0.
  M0.2: X^{n+1} − 2 Eisenstein at 2 ⇒ finrank ℚ⟮2^{1/(n+1)}⟯ = n+1 > n ≥ finrank ℚ⟮ρ⟯.
- M0.1 (eigvec_mem_adjoin) and M0.2 (finrank_adjoin_two_rpow, finrank_adjoin_root_le, sageS_sq_not_mem) compile in
  UserImpl/CapGeneric.lean. Next: CapGenericB.lean = theoremB_at_adj copy at a fixed real s with hgen, hsgen derived
  via β = L⁻¹ tclass; then sage_rows_mem + sage_generic, adj_no_at_sage, best-class sageS theorems.
- CapGenericB.lean: theoremB_at_adj_s compiles. Next: CapSage.lean: sage_rows_mem, sage_hgen, beaconOfR_eq,
  adj_no_at_sage / adj_no_best_class_sage (copies at s = sageS n), whole-program + rules corollaries.
- PART A DONE: CapGeneric (M0.1 eigvec_mem_adjoin, M0.2 finrank_adjoin_two_rpow / finrank_adjoin_root_le /
  sageS_sq_not_mem), CapGenericB (theoremB_at_adj_s: fixed real s + hgen), CapSage (sage_rows_mem, sage_hgen = M0.3,
  adj_no_at_sage, adj_no_best_class_sage, adj_sage_run, is_mutation_acyclic_adj_sage_true/_not_false,
  adjRules_sage_noFire, adjRunsWithRules_sage_true/_not_false). Axiom checks 1–3 OK. Capped sageS versions still need
  VisitedBounded (Part C). Next: commit; then Part B (Pair, Flip).
- Part A committed 0d93df7. Part B: reading PAIR-RULE.md and the Flip rule source.
- Part B plan. Pair: at an obtuse end with positive heights, for state vectors x ≠ y (heights > 0), D(x,y) > 0.
  Proof: transport to Γ-coordinates (B0 = quiverOfGram G, φ_a = ψ(γ_a) > 0, PosSys B0 φ = WPos B0 1 by Kac); if
  α = A(x,y) ≥ 2 and D ≤ 0, the ψ-values of both chains (Accel.chain) satisfy p_{k+2} = α p_{k+1} − p_k with the
  invariant p_k² + p_{k+1}² − α p_k p_{k+1} = D ≤ 0, so they stay > 0 (rec_pos), contradicting
  Accel.chain_not_allpos; α ≤ 1 gives D > 0 directly. Flip: needs imaginary-cone facts (R6.2) — assess after Pair.
  RuleFires will become RuleFires1 (R1 ∨ Tri) ∨ Pair ∨ Flip; program proofs switch to ruleFires_contra.
- RulesPair.lean compiles (rec_pos, pair_pos_of_obtuse, ne_of_basis, pairFires_contra). Integrating into RulesProgram (RuleFires1 = R1 ∨ Tri; RuleFires = RuleFires1 ∨ Pair; ruleFires_contra). Flip deferred (imaginary-cone argument, large).
- Pair DONE and integrated: RuleFires = (R1 ∨ Tri) ∨ Pair; loopBodyR, adjRules_*, adjRunsWithRules_sage_* now cover
  Pair. Axiom checks 1–3 OK (129 / 130 / 13675 constants). Flip NOT done: its soundness (R6.2) needs the
  imaginary-cone argument (u = 2m − αp and p + k lie in the positive cone of a rank-2 shadow system; every Weyl
  translate has nonnegative simple coordinates via finite inversion sets and a limit of positive real roots; then a
  coordinate-sum descent gives A ≤ 0), estimated 600–1000 lines; deferred.

## 2026-11-29 Part C: EntryBoundOK (CAP M1–M11). Order: M4, M3.1, M8.1, checkpoint.
- Start: reading blueprint M4 (GstarSec), M3.1, M8.1.
- M4: GstarSec.lean = gstar copy with |quiverOfGram G i j| ≤ β from sliceChamber's second conjunct (quiverOfGram G = relabel σs (secQ B k), secQ entries ±B); returns k, cut, SecFrame.
- M4 GstarSec (gstar_sec) and M3.1 CapCoords (weights_le_sqrt, secE_abs_le) compile. Next M8.1 kron_liouville (CapKron.lean).
- M4 + M3.1 registered (root, Axioms2), check part 2 OK. Committing; then M8.1.
- M8.1 design: N = Cm ⊗ F(c) + 1 ⊗ G(c) over ℤ, Cm i j = 1 if j = i+1, 2 if (i,j) = (m,0); Cm^{m+1} = 2 via action on vectors; ζ eigenvalue (w⊗y, w_i = t^i); conjugates via K^{m+1} = 2(1⊗F^{m+1}), 1⊗h_z(c) singular, det_kronecker, spectrum.map_polynomial_aeval_of_nonempty, Matrix.mem_spectrum_iff_isRoot_charpoly; then liouville_of_root.
- CapKron helpers compile (cyc, cyc_mulVec, cyc_pow_mulVec, cyc_pow, aeval_mulVec_eig, kron_mulVec_tensor). Writing kron_liouville (generalizing cyc to a ring R).
- CHECKPOINT: M8.1 kron_liouville DONE (Cap/CapKron.lean, std axioms), by the blueprint's Kronecker route (no
  fallback needed): N = cyc ⊗ F(c) + 1 ⊗ G(c), cyc_pow (C^{m+1} = 2), eigenvector w ⊗ y, conjugates via
  1 ⊗ h_z(c) singular + det_kronecker + spectrum.map_polynomial_aeval_of_nonempty + mem_spectrum_iff_isRoot_charpoly,
  then liouville_of_root. Note: `lake build QuiverMutation` (library glob) currently fails on an untracked foreign
  file BraidCompanion.lean; the root module (`lake build +QuiverMutation`) builds.

## 2026-11-29 [resume, new agent] Part C continued: M1, M2, M3.2, M5–M7 (checkpoint), M8.2, M9, M10 (checkpoint), M11
- Read journal + blueprint. Next: read existing Cap files (CapSage, CapGenericB, GstarSec, CapCoords, CapKron) and
  the key defs (AdjNo InScope/EntryBoundOKAt, AdjModel Visited) to design CapSetup (M1).
- API survey done (Visited/HeightInv, reach_inv, axis_chamber, SecFrame(.unique GenPSet:31, .move), exists_move_toward,
  abs_coord_le, K_le, adjVal_lower/norm_adjVal_le, adjugate_simple_eig, ellM_ym_ne_zero, companionInv_rowsum_le).
  Design: Cap/CapConst.lean (defs of blueprint §2), Cap/CapSetup.lean (M1: structure CapSetup with B0 sd L vp vm κ±
  k0 k1 rows r r' ε; adjugate-row form via adjugate_simple_eig with y = L⁻¹y⁺ (c) and y = L⁻¹y⁻ (c⁻¹ at ρ)).
  Next: write CapConst.lean + CapSetup.lean.
- M1 DONE: Cap/CapConst.lean (defs), Cap/CapSetup.lean (CapSetup, capSetup_exists, echelon_adj_ratio, u η hu hψφ hcox
  hcp, rho_le, rho_sub_one, weights = M3.1 cap_weights). M2 + M3.2 DONE: Cap/CapWindow.lean (gvec, gvec_pos,
  visited_coords, U_gvec_apply, frame_G_le). Next: Cap/CapWalls.lean (M5 exists_good_aux, M7 sections_close,
  coord_move_le, coords_after_moves), then Cap/CapAux.lean (M6).
- M5 + M7 DONE: Cap/CapWalls.lean (coord_move_le, secDist_eq_zero, coords_after_moves, sections_close, capDelta_le,
  exists_good_aux). M6 DONE: Cap/CapAux.lean (adjR_ratio_le, term_plus_le/term_minus_le (sqrt trick), sum_abs_mul_le,
  vp_le/vm_le (sage_entry_le), K_bound, coord_aux_le). Added field hvT to CapSetup.
  Next: combine M4–M7 into `frame_coords_le` (user chamber coordinates ≤ capRfr) + `gvec_le` (≤ capG) in CapFrame.lean,
  register modules, axiom check, commit, CHECKPOINT report.
- CapFrame.lean: frame_coords_le (CAP Lemma 4: user-chamber coordinates ≤ capRfr) and gvec_le (|g_v| ≤ capG).
  Registered 6 modules (root) + 15 #print axioms (Axioms2). check_axioms 1,2,3 OK. Committing; CHECKPOINT (after M5–M7).
- Checkpoint 1 accepted by coordinator (70c6a69). Continue M8.2, M9, M10; stop at M10 checkpoint (report n = 2 small β
  LR reproduction + M11 estimate).
- M8.2 plan (Cap/CapRatio.lean): rowW r x weights; ζ(x) = s a0 b0 ψ(x) = t·A(x)b0 + ε·B(x)a0 with t = s², F = adjPoly c Wx ·
  adjPoly c⁻¹ e_{r'k1}, G = ε'·adjPoly c⁻¹ Wx' · adjPoly c e_{rk0}; kron_liouville (m = n), conjugates ≤ 3nG·X1²
  (‖ω‖ ≤ 2, norm_adjVal_le with capCB), numerator ≤ 3X1². G ≥ 1 assumed (M9: g_v nonzero integer vector).
- M8.2 DONE: Cap/CapRatio.lean (rowW, eval_adjPoly_real, zeta_eq, ratio_le via kron_liouville m = n).
- M9 DONE: Cap/CapMain.lean (gvec_ne_zero, visited_entries_le, entryBoundOK_of_le : capEL n β ≤ E → EntryBoundOK E n β).
- M10 plan: log-form chain. n ≥ 3, A ≥ 2 generous integer-ish exponents (n! ≤ nⁿ, 3n ≤ N², ...) give
  e(n) = n⁶/4+1.25n⁵+6.75n⁴+10n³+7.25n²+3n−1 vs c(n): margin 61.75ℓ at n = 3. n = 2 needs near-exact constants
  (margin 17 nats at β = 1). Next: python check of exact ln capEL(2,β) per Lean defs.
- Numerics (scratchpad n2.py, exact Lean defs): ln capEL vs capExp·ln(nA): n = 2: β=1 margin 21.6 nats (ratio 0.932),
  β=2 54.7, β=3 76.2; n = 3: ≥ 1044 nats. Plan n = 2 by polynomial bounds exact at A = 2 (b0 ≤ 1.59A,
  1+b0 ≤ 2.09A, 2^{1/6} ≤ 1.1225): capEL ≤ C·A^174, ln C = 178.67 ≤ 286 ln 2 = 198.24 (margin 19.6 nats).
  n ≥ 3: log chain (capN = n(1+β), capL = log capN), files Cap/CapClosed3.lean, Cap/CapClosed2.lean.
- M10 n ≥ 3 DONE: Cap/CapClosed3.lean (capN, capL, log chain lemmas log_capCB … log_capEL, capEL_le_big:
  capEL n β ≤ capN n β ^ capExp n for n ≥ 3, β ≥ 1; exponent 4e = n⁶+5n⁵+27n⁴+40n³+29n²+12n−4). Next: n = 2
  (Cap/CapClosed2.lean): capHt² formula, factor bounds exact at A = 2, C ≤ 2^286 by norm_num.
- M10 n = 2 DONE: Cap/CapClosed2.lean (two_rpow_sixth_le, capHt_sq, factor bounds exact at A = 2, K2, C2,
  C2_le : C2 ≤ 2^286 (norm_num needs 2^286 = (2^143)^2: norm_num/ring do not evaluate 2^286), capEL_le_two).
  Lesson: never let `ring` see (1+β)^k for large k (binomial expansion; first build > 2 min, killed) — generalize
  A = 1+β first. Cap/CapClosed.lean: capEL_le (n ≥ 2, β ≥ 1: capEL ≤ capE), inScope_bounds. Registered 5 modules +
  7 #print axioms; check_axioms 1,2,3 OK. Committing; CHECKPOINT 2 (after M10). Remaining: M11 (~80 lines).
- Checkpoint 2 accepted (720e2ed). M11: entryBoundOK_capE, capped corollaries at sageS (true / never false /
  is_mutation_acyclic_adj_capE_iff), rule-augmented capped version. Full lake build broken by foreign Wide/Basic.lean
  — build my modules by name. Next: read RulesProgram defs (AdjRunsWithRules, capped rules run).
- M11 DONE: Cap/CapFinal.lean: entryBoundOK_capE (unconditional), is_mutation_acyclic_adj_capE_iff (InScope),
  and at the best class with only the CapSage hypotheses (β = maxAbs B): adj_sage_run_capE (AdjRunsTo … (some capE)
  … true), is_mutation_acyclic_adj_capE_true/_not_false, adjRulesRunsTo_sage_capE, adjRunsWithRules_sage_capE_true/
  _not_false. check_axioms 1,2,3 OK (14261 constants, standard axioms). TASK COMPLETE (M1–M11).
