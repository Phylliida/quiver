# DYAD2 journal

## Goal
Computable Lean `decideDyadic : Mat n → Bool` transcribing `decide(B)` of
`docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py` (writeup pages 3-4), and headline
`decideDyadic_iff : IsSkew B → (decideDyadic B = true ↔ MutationAcyclic B)`, standard axioms only.
Lean dir: `lean/QuiverMutation/DyadicDecide/` (headlines in `CheckAxioms.lean`).
Paper: `docs/dyadic-descent/DECIDE-SPEC.md`. DYAD1 owns `DyadicDescent/` (import Spec.lean only).

## Current state
2026-12-14: Phase 1 audit written: docs/dyadic-descent/DECIDE-SPEC.md (174 lines: map §1, unit ext = decideUnitC §2,
exact layer §3, heights §4, guarantee bridge to CapSetup §5, YES §6, DYAD1 interface §7, gaps/plan §8).
Phase-1 message sent; coordinator approved (oracle primitives; G1 winding order + Kahn must be formalized as printed;
writeup corrections recorded in DECIDE-SPEC). DYAD1 Spec.lean exists (DyadicDescent.Outcome/reduceD/Chamber/
SoundStmt/CompleteStmt/TerminatesStmt) -- stage on the Props.
Lean done (build OK, no sorry): DyadicDecide/Basic.lean (isAcyclicB_iff, isConnectedB_iff, isConnected_congr,
decideCompD_iff), DyadicDecide/Yes.lean (wild_yes: frame+conn+root>1+lamTest(rowSigns) => MA).
Exact.lean done (exactOrder, rootCert, kRho, exactOrder_sound; completeness of rootCert TODO).
LinExt.lean done (kahnK, linExt, linExt_sameOr).
Winding.lean (defs), Select.lean (selectD, selectD_sound), Heights.lean (defs; hFuel placeholder formula, to be
fixed by the completeness proof), Decide.lean (limitD, precLoop, wildD, connectedD, decideDyadic,
decideDyadic_sound_of hS) all build, no sorry.
Sent main: DYAD1 Chamber.rad must be conditional on err ≠ 0 (w integer row doesn't kill the radical).
DONE 2026-12-14: Sound.lean `decideDyadic_sound` UNCONDITIONAL (DYAD1 reduceD_sound), CheckAxioms.lean (standard
axioms only); RootCert.lean `rootCert_complete` (MVT + liouville_t; trick: clear_value + clear defining eqns
before linarith, else whnf timeouts on charL/rowS).
DYAD1 CompleteStmt now: IsUnitri U → Chamber U φ → |w-φ|≤err → (err≠0 → φ kills ker(U+Uᵀ)) → ... (no rad field).
PosOrder.lean DONE: coxP, charpoly_phiU, sgnR_eq (oracle exact), deriv_ne, rootCert_pos, firstRow_lp/lm,
bqR/eval_qPoly, L_Ui_Lt, ellP_ym_zero, ellM_yp_zero, q_ne, exactOrder_complete (∃ e, exactOrder B o = some e ∧ U,Ui,
rows, nonzero rows, eps=±1, 0 < eps*q(ρ)).
SelectComplete.lean DONE: selectD_complete (hyp hW : ∃ o0, Wind.windingOrder B = some o0 ∧ InLambda B o0) gives
∃ σ e, selectD B = some (σ,e) ∧ exactOrder B σ = some e ∧ InLambda B σ ∧ ∃ L, IsTransport B0 (companionAt B σ) L.
Complete.lean DONE: WindingOK, HeightsOK (Props), isConnectedB_sym, precLoop_complete, wildD_complete,
connectedD_complete, decideDyadic_iff_of (hS hC hW hH) — the FULL IFF staged on 4 Props. hS proved (DYAD1).
REMAINING = prove HeightsOK (R2-R4) and WindingOK (R1); hC from DYAD1.
REMAINING (all for completeness): R1 = G1 windingOrder_complete (Winding.lean defs exist); R2 heights spec
(hTry/hLoop: |w - S x/size| ≤ 3/4, size ≤ ‖x‖/(1-1/(4S)); termination needs Liouville in Z[ρ,t] and fix hFuel);
R3 guarantee via CapSetup (InScope: InLambda σ ✓ from selectD_complete, SageSelected from lamTest; AdjBeaconOK
needs EigenOK for vp=λ+/a, vm=λ-/b: dominance spectral_dominant, signForm≠0 = q_ne-type); R4 Chamber U φ from
CapSetup section frame (gvec, SecFrame, secE); R5 precLoop completeness + connectedD_iff + decideDyadic_iff
(pattern: E2E/A_TwoDecide decideConnN2_iff: exists_acyclic_seed, compSys_of, isWild_of_not_psd).
NEXT: completeness. Order: (1) rootCert_complete + exactOrder at transported orders; (2) select completeness
(needs G1 windingOrder complete); (3) heights spec + guarantee + Chamber; (4) precLoop completeness; (5) iff.
G1 proof plan: BFS tree; tree_path; fundamental cycles simple; chord split keeps simple+independent (h2 when
independent(v1) false: v(h1)+v(h2)=v(cyc)); XOR-basis `independent` correct; cycle space -> nontree projection
injective => M mod 2 invertible => det M odd => GJ finds unique sol; eta_o - tree potential solves it => kappa
integral with target periods on all chordless cycles; windingorder_complete gives Y; Python BF (n+1 rounds) finds
feasible Y; windingorder_sound_of (sortBy (Y mod N)) => InLambda.

## Plan
1. Exact.lean defs + rootCert soundness (IVT); completeness later (MVT + liouville_t q=1 for f'(rho), rho-1;
   eval_sub_le Lipschitz for f'; f'(a)>0 for a>rho via dominance_test coeff 1).
2. LinExt.lean: Python linear_extension (min-heap Kahn = repeatedly least source) + SameOr.
3. Winding*.lean: Python winding_order (G1).
4. Select.lean: _select + completeness (adapt select_stage: o0 in Lambda, perronSign_spec, perronNO_cls).
5. Heights.lean (+ Liouville in Z[rho,t]); Guarantee.lean (CapSetup bridge -> Chamber).
6. Decide.lean: precision loop (fuel limit+1), connectedD, decideDyadic = decideCompD connectedD; headline.

## Log
- 2026-12-14 start. Audit done. Key reuse: decideUnitC (=), two_test_iff_U, sgnAt_spec (a posteriori exact at YES),
  coxeter_conj_of_gram, charpoly_eq_of_conj, CapSetup/gvec_le/ratio_le/capEL_le, CapGeneric.sageS_sq_not_mem,
  PerronLimit.ellP_yp_ne_zero, E2E/A_TwoDecide decideConnN2_iff pattern (exists_acyclic_seed, compSys_of,
  isWild_of_not_psd, mutationAcyclic_of_le_two), DecideTop Comp.closure/subM.

## HANDOFF (FINAL STATE 2026-12-14)
HeightsOK PROVED: HeightsOK.lean `heightsOK : HeightsOK` (standard axioms). MainStaged.lean
`decideDyadic_iff_of_windingOK (hW : WindingOK) : IsSkew B → (decideDyadic B = true ↔ MutationAcyclic B)`.
Unconditional: Sound.lean `decideDyadic_sound`. CheckAxioms.lean prints [propext, Classical.choice, Quot.sound] for all.
ONLY REMAINING: `WindingOK` (DYAD3, files DyadicDecide/Winding*.lean). When DYAD3 provides `windingOK : WindingOK`, create
DyadicDecide/Main.lean: `theorem decideDyadic_iff {n} {B : Mat n} (hB : IsSkew B) : decideDyadic B = true ↔
MutationAcyclic B := decideDyadic_iff_of_windingOK windingOK hB` and add it to CheckAxioms.lean.
Files (all mine, build OK): Basic Yes Exact LinExt Winding(defs) Select Heights Decide Sound RootCert PosOrder
SelectComplete Complete Staged HeightsArith HeightsSpec HeightsWidth HeightsBound HeightsPos Bridge Rad Eigen Scope
Beacon RootPerm Chamber Guarantee HeightsOK MainStaged CheckAxioms.
## (older handoff notes)
All DyadicDecide files build, no sorry. Build target: `lake build QuiverMutation.DyadicDecide.Staged` (+ CheckAxioms).
Proven: decideDyadic_sound (UNCONDITIONAL, Sound.lean); decideDyadic_iff_of' (hW : WindingOK) (hH : HeightsOK)
(Staged.lean). WindingOK = DYAD3's job. MY REMAINING JOB: prove `HeightsOK` (def in Complete.lean), then write
DyadicDecide/Main.lean: `decideDyadic_iff := decideDyadic_iff_of' <DYAD3 windingOK> heightsOK`, add to CheckAxioms.
Available for HeightsOK (HeightsPos.lean `heightsD_spec`): given transport L (hgram : Lᵀ companion B0 L = e.U), hU,
nonzero rows (∃a, lamP e ρ a ≠ 0), (∃a, lamM e ρ a ≠ 0) [get from exactOrder_complete facts via lp_eval/lm_eval,
eps=±1]: ∃ w pr size, pairsOf e = some pr, heightsD e bits = some w, size>0, |xRow pr ρ k| ≤ size,
∃j size ≤ |x_j| + size/(4·2^bits), |w_k − 2^bits·x_k/size| ≤ 3/4. Also pairsOf_some: x_k = t λ+_k |λ-'_j| + λ-'_k |λ+_i|.
Bridge.lean: find?_finRange_lt, firstNZ_lt, lamP/lamM defs, det_rho, det_rho_inv, lamP_eig (λ+ ᵥ* Φ = ρ λ+),
lamM_eig (λ-' ᵥ* Φ = ρ⁻¹ λ-').
DONE since: Rad.lean (fixed_of_rad, eigrow_rad = S6), Eigen.lean (eigen_data = S1: EigenOK U ρ ρ⁻¹ vp0 vm0, echelon,
lamP = a•vp0, lamM = b•vm0, a b ≠ 0).
DONE S2: Scope.lean (signTest_of_lamTest, capSetup_of_selected: EigenOK data, a b ≠ 0, lamP = a•vp0, lamM = b•vm0,
Nonempty CapSetup B σ (beaconOfR U (sageS n) vp0 vm0)). pairsOf_some now also returns firstNZ = some i / some j.
DONE S3: Beacon.lean (toReal_inv_of, bqR_eq_signForm, first_eq_mult, xRow_eq_beacon:
xRow pr ρ = (sageS n * a * |b|) • beaconOfR e.U (sageS n) vp0 vm0).
STEPS LEFT for HeightsOK:
 S1 EigenOK data: beaconOK_exists (UserImpl/No.lean:430) with B' = relabel σ B, hcp from charpoly_eq_of_conj, s=1 →
    lp lm vp0 vm0 EigenOK + echelon; eigenOK_lambda → lp=ρ, lm=ρ⁻¹. λ+ = a•vp0, λ-' = b•vm0 via
    DominantLimit.eq_smul_of_eigvec (see eigenOK_unique proof, No.lean:304, incl. the c⁻¹ trick for ρ⁻¹), a,b ≠ 0;
    a = λ+_i, b = λ-'_j at the firstNZ indices (firstNZ_lt + echelon).
 S2 SageSelected U: SignTest U vp0 from selectD's lamTest (signs of a•vp0). InScope (maxAbs B) B σ :=
    ⟨seed, le_rfl, InLambda σ, SageSelected⟩; AdjBeaconOK U (sageS n) ψS with ψS := beaconOfR U (sageS n) vp0 vm0;
    S := capSetup_exists hin hψ.
 S3 x = κ • ψS, κ = sgn(a)|a||b|·sageS n (sageVm sign = sgn(a)sgn(b): from 0 < eps·q(ρ) (exactOrder_complete) and
    signForm U w = bqR U⁻¹ w w; cross terms).
 S4 TOOLS FOUND: chamber extraction exactly as UserImpl/Cap/CapMain.lean visited_entries_le (lines 35-51):
    `obtain ⟨k, w, hk, hcut, hw, hwpos, hPos, -⟩ := axis_chamber S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd S.hu S.hugen`,
    hgle := S.gvec_le hβ hk hcut hw, hgpos := S.gvec_pos hwpos, hG1 (via S.gvec_ne_zero), hR := S.ratio_le.
    Gram: GenSection.SecFrame.sliceChamber (hw) gives IsSliceChamber B0 w τ (τ = Tuple.sort (secKey k)):
    P := colMat (fun a => w *ᵥ simple (τ a)), Pᵀ A P unitri+obtuse, quiverOfGram = relabel τ (secQ B0 k) =: Q0.
    Chamber: G := sgn·ε0·L⁻¹·P (input coords), L0 := G⁻¹; Gᵀ U G = Pᵀ A P = companion Q0. Roots: Weyl.lean IsW.isRealRoot,
    Reflections.lean IsRealRoot.neg, SkewUG.AccS.isW_inv; need own lemma IsRealRoot S v → IsRealRoot (S.submatrix σ σ) (v∘σ);
    AdjDescent/Slice.lean cartan_relabel_secQ; ConnMut isConnected_relabel.
 RootPerm.lean DONE: isRealRoot_submatrix (IsRealRoot S v → IsRealRoot (S.submatrix σ σ) (v ∘ σ)).
 S4 DONE: Chamber.lean chamber_of_capSetup (S) (hk) (hw) (hs : s=±1) (hφ : ∀ v, 0 < ev φ (s • S.gvec w v)) :
    Nonempty (Chamber (companionAt B σ) φ).
 S4 PLAN (was): theorem chamber_of_capSetup (S : CapSetup B σ ψ) (hk : IsSection S.B0 k)
    (hw : SecFrame S.B0 k w) (s = ±1) (hφ : ∀ v, 0 < ev φ (s • S.gvec w v)) : Nonempty (Chamber (companionAt B σ) φ).
    τ := Tuple.sort (secKey k); Pw := colMat (fun a => w *ᵥ simple (τ a)); Q0 := quiverOfGram (Pwᵀ * companion S.B0 * Pw)
    (= relabel τ (secQ B0 k) by SecFrame.sliceChamber; skew/upper/companion via quiverOfGram lemmas);
    G := colMat (fun a => s • S.gvec w (τ a)) = (s*ε0)•(S.L⁻¹ * Pw); L0 := G⁻¹; Gᵀ U G = Pwᵀ A Pw (S.hgram, S.hdetL);
    roots: G⁻¹ e_k = s ε0 ((w⁻¹ L e_k) ∘ τ) [w⁻¹ from SkewUG.AccS.isW_inv, IsW.isRealRoot, cartan_relabel_secQ,
    isRealRoot_submatrix, IsRealRoot.neg]; pos: L0⁻¹ e_v = G e_v.
 S4 Chamber e.U φ for φ = c·x (c>0): from S (CapSetup): axis_chamber → section k, frame w, SecFrame; g_v = S.gvec w v
    (gvec_pos: ψS(g_v)>0); use sgn(κ)·g_v; Gram = secE B0 k (SecFrame.2.2 + S.hgram); relabel by
    Tuple.sort (secKey k) (SecSlope.secQ_upper); roots via IsW (SecFrame.1) & cartan(secQ)=cartan B0
    (AdjDescent/Slice.lean cartan_relabel_secQ?); conn: secQ graph = B0 graph.
 S5 DONE: Guarantee.lean `guarantee S hin hk hcut hw hwpos hκ hx hbits hsize hj hround v : 0 < ev (wv:ℝ) (s • S.gvec w v)`
   (s = if 0<κ then 1 else -1; needs hbits : 2n·capE n (maxAbs B) < 2^bits). capSetup_of_selected now ALSO returns
   InScope (maxAbs B) B σ (before the Nonempty CapSetup).
 TODO small lemma: 2 * n * capE n (maxAbs B) < 2 ^ limitD B (Nat.lt_size_self twice; capE = (n(1+β))^capExp n).
 FINAL ASSEMBLY PLAN (file DyadicDecide/HeightsOK.lean, theorem heightsOK : HeightsOK):
  intro ...; e-facts from exactOrder_complete (hL.1) + hex (Option.some.inj); hgram, hU, hUi (companionInv_mul);
  hrp/hrm in lamP/lamM form via lp_eval/lm_eval/lp_eval_scale; heightsD_spec → w pr size ...; selectD_sound hsel → lamTest;
  capSetup_of_selected → vp0 vm0 a b ... ⟨S⟩; pairsOf_some → i j hi hj hev (pr equal via Option.some.inj);
  xRow_eq_beacon → x = κ•ψS, κ = sageS n*a*|b| ≠ 0; axis_chamber S... → k w hk hcut hw hwpos; s := if 0<κ then 1 else -1;
  bits<limit: φ := (2^bits/size)•xRow, chamber_of_capSetup with hφ from S.gvec_pos; |w-φ| ≤ 3/4 ≤ 1; rad via
  eigrow_rad on lamP (μ=ρ) and lamM (μ=ρ⁻¹) since xRow = t|b'|·lamP + |a'|·lamM (hev).
  bits=limit: φ := (w:ℝ), need guarantee S5 for ev w (s•g_v) > 0.
 S5 guarantee bits=limit: w(g) ≥ (S−1/4)x(g)/‖x‖ − (3/4)‖g‖₁, ratio_le (|ψ_j| ≤ capRbar ψ(g), G = capG via gvec_le),
    capEL_le (n≥2, β≥1), 2^limit > 2n·capE (Nat.lt_size_self on 2n and n(1+β)).
 S6 rad: λ± kill ker(U+Uᵀ) (r ∈ ker ⇒ Φ r = r; λΦ = μλ, μ≠1).
