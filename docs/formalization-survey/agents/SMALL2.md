# SMALL2 journal

## Goal
Two items in order (each finished before the next):
1. FIN (`lean/QuiverMutation/FinChecks/`): REPORT §1.6 finite-check facts — INVARIANTS C3–C6 [num] rows (Markov
   register, P5 Lorentzian form, self-cancel identities, no-zero-sum subsets, free-shear actions / F2), CONSTRUCTIONS
   [num] finite rows. Prove in Lean about explicit matrices / mutateSeq / Tang.gmutate. Skip non-finite/open; list.
2. SPEC (`lean/QuiverMutation/SpecBounds/`): REPORT §2.9 — R15.2 Perron gap log2 rho >= 1/(18 n^2), R16 base-field
   sign tests, m-bound m <= 1 + 241 n ceil(log2 H). Reuse SpectralData.rho_ge_gap, least_thr_le_mGap.

## Current state
- SMALL3 2026-12-11: m-bound DONE (see SMALL3 section at end).
- DONE 2026-12-08. FIN: lean/QuiverMutation/FinChecks/ (21 files, 3114 l), `lake build QuiverMutation.FinChecks.CheckAxioms`
  green (67 theorems, standard axioms); committed by coordinator. SPEC: lean/QuiverMutation/SpecBounds/ (5 files, 767 l),
  `lake build QuiverMutation.SpecBounds.CheckAxioms` green: perron_gap (R15.2), R16 sign tests. m-bound not done (see log).
  Retired: lean/old/FinChecks/Scratch.lean.

## Plan
- Read INVARIANTS C3-C6, CONSTRUCTIONS [num] rows, find scripts.

## Log
- 2026-12-08 FIN analysis. Scripts: docs/size-reduction/numerics/ig3_check{,2,3}.py, docs/kernel-descent/register*_check.py.
  * C3 (ig3_check2 (2)): PM=[[0,2,-2],[-2,0,2],[2,-2,0]] + frozen row q (4th vertex, B[i][3]=-q_i, B[3][i]=q_i);
    word [2,0] (31) maps q=Phi(u,v) to Phi(u-2v,v); word [2,1] to Phi(u,v-2u). Phi(u,v)=2(|v|-|u+v|,|u+v|-|u|,|u|-|v|).
    Plan: symbolic proof for all u,v (split max/abs, omega); free group: own ping-pong for shears with 2 on NZ:
    for A=[[1,2],[0,1]] (upper), B=[[1,0],[2,1]]: X_A={|x|>|y|,xy>=0}, Y_A={|x|>=|y|,xy<0},
    X_B={y!=0,|x|<=|y|,xy>=0}, Y_B={|y|>|x|,xy<0} (checked by hand; Mathlib FreeGroup.injective_lift_of_ping_pong).
    -I not in image: IsMulTorsionFree (FreeGroup) (Mathlib CyclicallyReduced.lean). Faithful action on frozen rows.
  * C4 (register5_check): P=[[0,0,6,6,-6],[0,0,-6,-6,6],[-6,6,0,0,0],[-6,6,0,0,0],[6,-6,0,0,0]], kernel emb
    t=(x,y,z) -> (x,x,y,z,y+z); w_U=[0,1,2,4,0,1,2,4], w_V=[0,1,3,4,0,1,3,4]; R_U=[[-35,204,210],[-204,1189,1224],[0,0,1]],
    R_V=[[-35,210,204],[0,1,0],[-204,1224,1189]]; D=[[2,-6,-6],[-6,2,1],[-6,1,2]]. Freeness proof (prover-logs/
    improved-gadget-3.txt 4399-4496): J1=R_A,J2=BAB,J3=CAC reflections, normals a=(1,0,0),(1,6,0),(1,0,6), p_i=a_i^T D t,
    J_i: p_i->-p_i, p_j->p_j+34p_i. S_i={p_i<0, p_j>-p_i (j!=i)}; J_i(S_j) sub S_i. Table tennis for U=J1J2,V=J1J3
    (U.t=J1(J2 t)): P_U=J1(S_2), N_U=S_2, P_V=J1(S_3), N_V=S_3 (checked by hand). Need own variant of Mathlib's
    ping-pong (a_i maps W\N_i into P_i, a_i^-1 maps W\P_i into N_i, W=union) via CoprodI.lift_injective_of_ping_pong.
  * C5: general lemma: mutating along nodup list K of pairwise-nonadjacent vertices (f,g notin K) changes b_fg by
    sum corr(b_fk,b_kg); specialize to b_fk=rf*x*u_j, b_gk=rg*eps*v_j (duplicated 10 vertices). Source: prover-logs/
    "collatz quiver.txt" 7946-8160. "5 is minimum" [paper] (lines 8010-8060) optional.
  * C6: no zero-sum proper nonempty subset of v=(-6,-4,2,3,5) (decide over Finset (Fin 5)); also (1,9,-2,-8).
  * CONSTRUCTIONS [num] rows: gadgets (ig3_check (a),(b); ig3_check2 (1),(3),(4)), ig3_check3 (word 12 repeated,
    all t), register11/14/16/18/23, baseline19, pfaffian, perm_certificates. Assess after C3-C6.
- Perf concern: decide on mutateSeq of long words (closure blowup). Test first.
- DONE (compiles via lake env lean): FinChecks/TableTennis.lean (generic table-tennis -> FreeGroup.lift injective),
  FinChecks/Markov.lean (C3: word31/13/32/23 all u,v; Phi_eq_iff; shearRep_injective; markov_register_faithful),
  FinChecks/Transport.lean (TM matrix, run_eq: Tang.St.run = (mutateSeq, TM *ᵥ v)),
  FinChecks/Register5.lean (C4: ker_P5, budgets, opA/B/C restore+kernel, run_wU/run_wV all t, Qform invariance,
  signature diag(2,-16,528), regRep_injective (F2), register5_faithful). decide +kernel is fast (kernel caches).
- NEXT: SelfCancel.lean (C5 general nonadjacent-block lemma + C6 subsets), then CONSTRUCTIONS rows.
- DONE: FinChecks/SelfCancel.lean (C5 general complete_block_bfg + complete_block5/4, C6 no_zero_sum5/4, T5/T4, uD/vD),
  FinChecks/FrozenRow.lean (withRow, rowStep, mutateSeq_withRow, relabel_withRow), FinChecks/Gadgets.lean (gadget3,
  gadget5, radical8, flat4, lock4; all params), FinChecks/FlatRegister.lean (flat_register all t, flatReach_iff orbit=4).
  Generator for intermediate matrices: /tmp/small2/gen.py (python3 gen.py '{"name":..,"P":..,"word":..}').
- NEXT: assess kernel-descent register scripts (11,14,16,18,23, baseline19, pfaffian, perm_certificates, rank4, 4-cycle).
- SPEC scouting (for later): statements RESULTS.md l.296-307; R15.2 proof sketch PROVER-INSIGHTS.md l.784-791
  (minpoly F of rho, p prime in [4d,8d], Vandermonde of {a_i} u {a_i^p}, Frobenius F_p = F mod p via
  Matrix.charpoly_pow_card on companion matrix?, Hadamard). R16 l.808-819 (odd power sign; easy).
  m-bound: R15.3 l.793-805 + WildGapCert least_thr_le_mGap (820(n+1)^3(size+1)); needs Mahler-measure bounds.
- FIN in progress: Register11 (F2xF2 via block transport, decide on TM 11x11), then 18/23/baseline19/pfaffian/14/16/
  rank4/perm/4-cycle with decide + LinAlg.berk_eq (computable charpoly coefficients, det via coeff 0).
- DONE: Register11.lean (F2xF2 faithful, register11_faithful), Cycle4.lean (weight-4 4-cycle: R_T, charpoly X^2-14X+1,
  table, RT_pow_injective). Transport.lean has run_letters_gen.
- Plan for charpoly claims: LinAlg.berk_eq/berk_getD (decide on berk n M = list) -> charpoly = sum C(L_i) X^i -> ring.
  det via Matrix.det_eq_sign_charpoly_coeff. Corank (rank) claims: skip unless rank toolkit built.
- DONE: LinCert.lean (det_eq_berk, charpoly_eq_of_berk, qrank, qrank_eq rank certificate), Register14.lean,
  Register18.lean (compiled). Register16.lean, Register23.lean generated (checking). Generators in /tmp/small2/
  (genlib.py: lit, transport_on, rank_cert/lean_rank, charpoly; gen23.py). NOTE: never read task .output files;
  redirect lean output to /tmp/small2/log*.
- NEXT: baseline19, pfaffian, rank4 P3, perm_certificates; then build all + CheckAxioms; then SPEC.
- DONE: Baseline19.lean (8s), Pfaffian.lean (incl. general det(S+I)=Pf^2, trace identity; 16s).
- NOW: Spectrum.lean (IVT root location -> roots over C = explicit reals -> count |z|>1) for Rank4.lean
  (T sextic = (x^2-62x+1)(x^4-124x^3+774x^2-124x+1), roots .0085,.0161,.1558,6.419,61.98,117.4; w sextic roots
  -1749.7,-1.4569,-.6864,-.000572,1.398e-5,71517.8: 3 expanding, 2 negative expanding).
- DONE: Register16 (B24 rank via left-multiple cert lean_rank_cert), Register23, Rank4 (expanding counts), Spectrum.
- NEXT: perm_certificates; then lake build all FinChecks + CheckAxioms; journal; then SPEC.
- PermCert.lean written (S8/S4 certificates); decide (elab) hit maxRecDepth, decide +kernel very slow (>10 min,
  running in bg). If too slow: represent perms as explicit vectors with own composition.
- CheckAxioms.lean written (FinChecks). Remaining: build everything (lake build QuiverMutation.FinChecks.CheckAxioms).
- 2026-12-08 FIN DONE: `lake build QuiverMutation.FinChecks.CheckAxioms` succeeds; 67 #print axioms all standard
  (65 x [propext, Classical.choice, Quot.sound], 2 x [propext, Quot.sound]). PermCert rewritten with permutation
  tables (Perm/pinv nesting was exponential in kernel; explicit tables + per-element statements are fast).
  Not done (FIN): Collatz machine quiver (48,435 vertices) counts; 18-vertex [U^m,V^n] family (all m,n; not finite);
  INVARIANTS B5/C2/D1 (outside C3-C6 scope); [paper] minimality claims (5 coords; weighted 4); group-theoretic
  [paper] descriptions (fiber products, F7 stabilizer, "every restoring word is a power of T", optimal corank).
- NEXT: SPEC.

## SPEC log
- Plan: (1) SignTest.lean (R16: odd-power sign lemma; sgn(s a + s^-1 b) = sgn F(rho), F = X^{2j}A^q + D^q).
  (2) PerronGap (R15.2): F = minpoly Z rho, d = deg F <= n; p prime in (4d,8d] (Bertrand); roots a_i of F and a_i^p
  distinct & disjoint (strict dominance + embeddings sending a root to rho); Vandermonde of 2d nodes:
  |V|^2 = |disc F| |disc F_p| |N(F(rho^p))|^2 with N(F(rho^p)) = p^d N(G(rho)) (expand_card Frobenius), discs nonzero
  integers (Algebra.discr_powerBasis_eq_prod, discr_isIntegral); Hadamard |V| <= (2d)^d rho^{d(p+1)(2d-1)} (prove
  Hadamard via LDL/gramSchmidt: det(A^H A) = prod D_jj <= prod ||a_j||^2). Then p/(2d) <= rho^{(p+1)(2d-1)} and
  (8d+1)(2d-1) <= 16 d^2. "simple" hypothesis not needed.
  (3) m-bound: needs endpoint bound H^{3n} (R15.3: adjugate identity + Mahler) — assess after (2).
- SPEC: SignTest.lean (R16) DONE (compiles). Hadamard.lean DONE (hadamard_cols/rows, Gram-Schmidt, ~115 l).
- R15.2 plan (resultant route, Mathlib Resultant/Basic.lean: resultant_eq_prod_eval, resultant_map_map):
  V1 det V(append a b) = det V(a) det V(b) prod_{i,j}(b_j - a_i); V2 |det V(v)|^2 = prod_i prod_{j!=i}|v_i-v_j|;
  G1 monic P in Z[X], P.map = prod(X - a_i), a inj => |det V(a)| >= 1 (= |Res(P,P')|);
  G2 prod_i H(a_i) = cast Res_Z(P,H); Frobenius F(X^p) = F^p + pH; Conj via
  IntermediateField.exists_algHom_of_splits_of_aeval on K = adjoin Q (rootSet F C); G = minpoly Z rho^p has roots a_i^p.
- PerronGap.lean: exists_root_family, frobenius_dvd, exists_conj compile. Next: dist/disj/G-family/final.
- 2026-12-08 R15.2 DONE: PerronGap.lean perron_gap (+Hadamard, VandBound); R16 DONE (SignTest). lake build SpecBounds.CheckAxioms green, standard axioms. Next: assess m-bound.
- 2026-12-08 SPEC final: R15.2 (perron_gap) and R16 (sign_linear_query etc.) DONE, standard axioms.
  m-bound NOT done: the paper statement concerns the endpoint-based certificate of R15.3 (endpoints
  −λ₋(e_k)/λ₊(e_k) ≤ H^{3n} via adjugate identity adj(c−xI) = (−1)^{n−1}adj(Uᵀ+xU)U and Mahler-measure value bounds
  |P(ρ)| ∈ [H^{−2(n−1)}, H^n]); none of these notions exist in the library (CertStage uses cCⁿρ² < ρ^{2m}, already
  bounded by least_thr_le_mGap). Also the constant 241 needs log₂(1+1/231) ≥ 1.5/241 (margin 7.6e-6), i.e.
  (232/231)^482 ≥ 8, not the library's Bernoulli bound (1/231). Plan for a successor: formalize R15.3 endpoints
  (define λ± via SpectralData yp/ym duals), adjugate identity, Mahler bound (Mathlib Analysis/Polynomial/MahlerMeasure,
  NumberTheory/MahlerMeasure), then the certificate-passing criterion; est. >1500 lines.

## SMALL3 (successor, 2026-12-11): m-bound
- Goal: Lean bound on the least certificate exponent, polynomial in n, log H (H = n!(2(M+1))^n), >= paper's
  1 + 241 n ceil(log2 H); improve 820(n+1)^3(size b+1).
- Finding: the library's least *threshold* exponent (Nat.find of cC^n rho^2 < rho^{2m}) is Theta(n^3 log beta / log rho)
  for fixed B and beta -> oo (cC ~ H^n), so the paper bound cannot hold for that notion; it needs the endpoint
  threshold H^{3n} < rho^{2m}. Plan: (A) SpecBounds/Mahler.lean: Mf = prod max(1,|roots f|) <= l1/sup bound
  (Mathlib mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mahlerMeasure_le_sum_norm_coeff), norm lower bound via
  minpoly + resultant (reuse PerronGap). (B) Endpoint.lean: adj(rho I - c) = adj(rho U + U^T) U, pointwise bound
  |P(z)| <= A max(1,|z|)^{n-1} (Matrix.det_le), values in [H^{-2(n-1)}, H^n], ratio <= H^{3n-2}.
  (C) CertExp.lean: cert_stage variant with threshold H^{3n} < rho^{2m}; least m <= 1 + 7 n ceil(log2 H) using
  McMullen (rho^14 > 8), and 1 + 241 n b with the 1/231 gap.
- SMALL3: SpecBounds/Mahler.lean BUILDS (mahlerProd, max_one_norm_root_le, mahlerProd_le_of_circle (Jensen),
  norm_value_lower). Next: Endpoint.lean (Hb n b = n!(2(b+1))^n, adjPoly = adjugate(charmatrix c) r k,
  adj(zI-c) = adj(zU+U^T)U, value bounds [Hb^{-2(n-1)}, Hb^n]).
- SMALL3: SpecBounds/Endpoint.lean BUILDS: adj_eq (adj(zI-c) = adj(zU+U^T)U), det_eq, norm_aeval_adjPoly_le
  (|P(z)| <= H max(1,|z|)^{n-1}), mahlerProd_cox_le (M(f) <= H), norm_root_le_Hb, endpoint_upper (<= H^n),
  endpoint_lower (>= H^{-2(n-1)}), endpoint_ratio (H^{3n-2}). Next: CertExp.lean (cert_stage copy with the
  endpoint threshold H^{3n} < rho^{2m}; least m <= 1 + 7 n clog2 H via McMullen; 241 via the gap).
- SMALL3: SpecBounds/ExpBound.lean BUILDS: bH = clog2 Hb, bH_le (<= n(size n+size b+1)), thr_of_pow,
  least_ethr_le_lehmer (<= (13 n bH+1)/2 for rho > 1.1762), least_ethr_le_gap (<= 241 n bH, via 8*231^482<232^482
  by decide), least_ethr_le_poly (<= 7 n bH <= 7n^2(size n+size b+1)). Next: SpecBounds/CertStageE.lean = copy of
  CertStage.CertFacts + cert_stage (CertStage.lean l.740-1101) with threshold Hb^{3n} < rho^{2m}.
- SMALL3: CertStageE.lean (cert_stage_E copy) BUILDS (20s). Appended cert_exp, least_cert_exp; building.
- 2026-12-11 SMALL3 DONE: `lake build QuiverMutation.SpecBounds.CheckAxioms` green; 14 new #print axioms all
  [propext, Classical.choice, Quot.sound]. Files: Mahler.lean 170, Endpoint.lean 252, ExpBound.lean 105,
  CertStageE.lean 498 (cert_stage proof copied, l.741-1095 of CertStage.lean, two sign comparisons replaced).
  Headlines: CertStage.cert_exp (m0 <= 7 n bH, <= 241 n bH, 7 n bH <= 7 n^2 (size n + size b + 1); certificate passes
  at all m >= m0 under lambda+ test, at -m under lambda- test), CertStage.least_cert_exp (least passing exponent
  <= 7 n bH), Endpoint.endpoint_lower/upper/ratio, Endpoint.mahlerProd_cox_le, SpecBounds.norm_value_lower.
  Not done: R15.3 "Powers" (bit size of c^m entries); proposed upstream: parametrize CertStage.CertFacts by the
  threshold predicate to remove the 330-line duplicate.
