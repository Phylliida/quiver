# SC journal (sign-coherence of c-vectors, all skew-symmetric B)

## Goal
Sign-coherence of c-vectors for every skew-symmetric exchange matrix in Lean (DWZ II Thm 1.7 / GHKK),
for library c-vectors (`seedOf B0 ks`, `.cvec`, NZ.lean); consequences: F-poly constant term 1 (FZ IV 5.4/5.5),
g-vectors wrt arbitrary seeds + FZ IV 7.12 (discharge `SCBoth` in FK/Main.lean), NZ duality G^T = C^{-1}.
Phase 1: blueprint docs/formalization-survey/sc/BLUEPRINT.md; message main with route + size. Phase 2: formalize.

## Current state
2026-12-08 (SC2): **GOAL COMPLETE.** `SignCoh.rootSC_of_isSkew : IsSkew B0 → FK.RootSC B0` (Facet.lean) and consequences
(Conseq.lean) build, sorry-free, axioms propext/choice/Quot.sound only. See the SC2 section at the end.

## Plan (Phase 2, Lean design decided 2026-12-07)
Seed coordinates: everything for a matrix B on A := MvPowerSeries (Fin n) ℚ (cone ℕⁿ). Group element = family
Φ : (Fin n → ℤ) → Module.End ℚ A (x-weight m), group law pointwise composition (subgroup of units of the Pi ring);
conditions: unipotent (raises degree), multiplicative Φ_{m+m'}(FG)=Φ_m F Φ_{m'} G, t-fixing Φ_m(y^b F)=y^b Φ_{m+Bb}F,
Poisson (P) on U_m := Φ_m 1. Euler derivations δ_i, bracket {F,G}=Σ B_ij δ_iF δ_jG, E_m = Σ m_i δ_i.
Hamiltonian lemma: leading part w_i closed (δ_j w_i = δ_i w_j) ⇒ w_i = δ_i h.
Cross-seed comparison only in MI via relabeling on the common cone.
Files (SignCoh/): Basic (A, deg, supports, δ, bracket), Group, Exp, Lead, Decomp, Par, PsiBij, Dilog, CSD, MI*, Facet*, Main.

## Log
- 2026-12-07 (1): Library: target = `∀ B0 skew, FK.RootSC B0` (FK/Defs.lean); then SCBoth trivial (mutateSeq/neg preserve skew)
  and FK/Main etc. become unconditional. Downloaded GHKK (docs/papers/ghkk-1411.1394/src/rw9.tex) and Nakanishi
  memoir Parts I-III (docs/papers/nakanishi-csd{,2,3}-*/src/part*.tex).
- DWZ II analysis: Thm 1.7 proof = F_M via chi(Gr_e(M)) (Prop 3.? F-ct-ht) + Thm 5.1 identification (§5 strata Z_{e';r,s},
  chi of Grassmannian fibres = binomials). g-vector identification needs h_k = trop. eval of F_M => chi again.
  Point counts over F_q give q-deformed recursion (quantum F-polys), not the classical one. => DWZ route needs
  Euler characteristics of complex varieties in Lean (absent; huge). Also nondegenerate potentials + rep mutation.
- Key observation: sign-coherence only needs NONZERO constant term (mixed c => F_{k;t'}F_{k;t} has const term 0).
- Nakanishi Part II §3.2: sign coherence from SUPPORT facts only: SD1 (wall normals in N^+, e_i^perp in Supp,
  C^+ chamber), SD2 (PL map phi maps Supp(B_t0) onto Supp(B_t1)) + induction on d(t0,t) with dualities.
- Algebraic formulation idea: W_s(z) := (g_s)_0^z (G = G_+^z G_0^z G_-^z); g_s := psi^{-1}(Psi[e_i] at e_i, 1 else)
  (Nakanishi Thm 3.?bij2 = GHKK Prop 1.20, proof order-by-order via central kernels). Need: (CT) W_s(z) != 1 at
  general z in e_k^perp; (MI) W_{s'}(T_k z) = transport(W_s(z)) for z off e_k^perp. Then facets of G-cones carry
  nontrivial W at general points => c-vector in +-N^+.
- 2026-12-07 (2): Route decision = B (GHKK) in an ALGEBRAIC reformulation (no walls/curves/consistency):
  g_s via psi-data; W_s(z)=(g_s)_0^z for z: N -> Gamma (ordered group, genericity via independent gammas);
  CT via hom pi_k : G_s -> G^par_{e_k}; MI as identity log(g_s Psi[e_k]^{-1}) = log(Psi[e'_k]^{-1} g_{s'})
  proved by: psi-computations (4 cases), finiteness lemma (level induction in log coords; Ad_Psi levelwise),
  uniqueness (U) levelwise (Laurent poly argument: Phi_lin vs Phi'_lin = same rational fn, two expansions).
  Group model: G_Sigma = unipotent Poisson x-weight-preserving automorphisms of R_C (y-power series, x-Laurent),
  closed under composition by characterization; Hamiltonian lemma for homogeneous leading parts (linear algebra);
  exp bijection by order-by-order (BCH-lite), no BCH/log needed. Facet induction (Nakanishi II §3.2) with
  z = sum_{j != i} gamma_j g_j. Rejected: A (needs chi of complex varieties), Li-Pan 2201.01440 (unpublished),
  Plamondon/Nagao (heavier). Blueprint: docs/formalization-survey/sc/BLUEPRINT.md.
- 2026-12-08: session resumed; Basic.lean builds. Coordinator check of MI (1)-(6) rank 2 passed (sc_mi_check.py). Next: SignCoh/Series.lean (EqUpTo, dsum, cont, eq_of_monomial, opExp + bilinear exp lemma, Neumann inverse).
- Series.lean builds (EqUpTo, dsum, opExp, opExp_bilin, nInv). Next Group.lean: OpFam, IsGElt (unip, mult, tfix, poisson, supp), coeff_act formula, subgroup G B S of (OpFam n)ˣ.
- Group.lean builds (IsGElt, coeff_act, suppIn lemmas, mul/one/nInv closure, subgroup G B S hS). Next Ham.lean: wbrL bilinear, monomial formula, Jacobi via monomial reduction, ham D_{h,m}, expG h ∈ G (unip, mult, tfix, poisson via opExp_bilin, supp).
- Ham.lean builds: IsCL/bi_ext/tri_ext monomial reduction, ham_mul, ham_tfix, ham_wbr (Jacobi), expG, isGElt_expG. Next Lead.lean: hpart f d, raise_f, leading part additivity/closedness, hamOf + Hamiltonian lemma, kappa, then exp-bijection (log).
- Lead.lean builds (hpart, raise_f, degGe_U, lead_add, lead_closed, hamOf, ham_lemma). Next Kappa.lean: kap f d, K1 hpart=euler kap, K2 support/homog, K3 additive, K4 kernel, K5 kap(expG h)=h, K6 conj invariance; geS subgroups, normality.
- Kappa.lean builds (geS, kap, hpart_eq_euler_kap, coeff_kap_ne_zero, kap_mul, isGElt_geS_of_kap_eq_zero, kap_conj, kap_expG). Next Log.lean: unit API (G_mono, inv_val), E1 comparison, opExp_add_eqUpTo, BCH-lite, hpart_expG general, log existence+uniqueness (sequence h_d, limit).
- Log.lean part1 builds (G_mono, inv_val_eq, IsGElt.ext, units_eq_one, inv_mul_mem_geS, opExp_add_eqUpTo, expG_add_eqUpTo (BCH-lite), expG_eqUpTo_of). Next part2: expU, logSeq recursion, log_exists, hpart_expG_one', expG_injective.
- Log.lean builds fully: expU, kap_inv, hpart_expG_one', logSeq/LogInv, log_exists (logG), expG_injective. No sorry. Next: Decomp.lean (decomposition at z : N → Γ ordered group).
- Complete.lean written (conj_mem_geS, mem_geS_iff_eqUpTo, eq_one_of_forall_geS, log_eqUpTo, complete); build slow (bg).
  Plan Decomp.lean: zval z a = Σ a_i • z_i (Γ lin. ordered add group); Spos/Szero/Sneg AddClosed; hS0 : 0 ∉ S.
  (a) mod-d uniqueness: if (g₊g₀g₋)⁻¹(h₊h₀h₋) ∈ G^{≥d} then g_*⁻¹h_* ∈ G^{≥d} (induction on e ≤ d, kap_conj + kap_mul,
      disjoint supports). (b) ∀ d ∃ triple with (g₊g₀g₋)⁻¹ g ∈ G^{≥d} (induction; correction by expU of split kap).
  (c) choose triples, compatibility by (a), `complete` for each component, limit decomposes exactly.
- Complete.lean builds (12s). LESSON: kernel deterministic timeout came from defeq 'coeff a H' vs 'coeff a (logG ..)' with H a local lambda (kernel tries arg congruence, unfolds logSeq). Use explicit coeff_apply rewriting / top-level defs (diagLim + coeff_diagLim).
- Decomp.lean builds (decomp_exists, decomp_unique, decomp_unique_mod at functional z:Fin n→Γ). Next: LogS (series log on 1+m: logS_mul, logS_map, supp, logS_expS), then Par.lean (∥ hom on G_0^(n) via P_n∘logS; xi-perturbation (minors, lex) for existence; theta_n), PsiBij.
- LogS.lean builds (expS, logS, euler_logS_mul, logS_mul, logS_expS, logS_map, SuppIn.logS, logS_sub_degGe). Lex(Fin n → Lex(Fin n → ℤ)) has AddCommGroup/LinearOrder/IsOrderedAddMonoid instances (checked). Next Par.lean: Par v a, raySet, zfun, projR, parT (∥), parT_mul, vanish, parT_ray, injectivity; then xiF (minors), zeroPart, psi.
- Par.lean builds (Par, raySet, zfun, om_eq_zero_of_par, projR, coeff_ham_ray, projR_opExp, U_zero, parT, parT_mul,
  parT_eq_zero, ham_ray_mul, parT_ray). Next Psi.lean:
  (1) xiF v : Fin n → Lex(Fin n → Lex(Fin n → ℤ)) minors, zval_xiF_eq_zero_iff ↔ Par v a.
  (2) decPart (choose of decomp_exists, spec + uniqueness).
  (3) psiR v g := ξ-0-part of zfun-0-part; spec: ∈ G B (raySet S v), parT v psiR = parT v g₀; characterization lemma
      (unique x in ray group with parT = parT g₀); consistency for parallel v (same S0, raySet, projR).
  (4) thetaR v g := logG (psiR v g); key: c ∈ G^{≥d} ⟹ thetaR(gc) − thetaR(g) − projR v (kap_d c) ∈ DegGe(d+1).
  (5) psi-bijection over θ-data indexed by nonzero v (consistent on rays); (6) dilog Ψ[e_i] = expU(Σ(−1)^{j+1}/j² y^{je_i}); CSD g_s.
- Psi.lean builds (xiF minors + lexLexOrd instance fix [instance-path issue: explicit @IsOrderedAddMonoid instance needed], IsZeroPart/zeroPart, psiR, psiR_spec, psiR_eq_of). Next PsiBij.lean: f-general conj_mem_geS_f, inv_mul_mem_geS_f, decomp_unique_mod_f; perturbation lemma for thetaR := logG psiR; psi-bijection (uniqueness, existence via complete).
- PsiBij.lean builds: preserve_f, conj_mem_geS_f, inv_mul_mem_geS_f, mem_geS_f_iff, decomp_unique_mod_f, thetaR := logG psiR,
  euler_thetaR, **thetaR_perturb** (f-general: θ_v(gc) ≡ θ_v(g) + projR_v(κ_d c) mod f-deg d+1).
  DESIGN: use DIAGONAL data ThetaD g := (a ↦ coeff a (thetaR a g)) ∈ PS n; bijection G_S ≅ {series ⊆ S, no const}
  (no ray-consistency lemma needed). CSD g_s := ThetaD⁻¹(Σ_i Σ_j (−1)^{j+1}/j² y^{j e_i}).
  Next ThetaBij.lean: (T1) ThetaD under c ∈ G^{≥e}; (T2) uniqueness mod d; (T3) approximations; (T4) existence (complete);
  thetaR_mono (T ⊆ S).
- ThetaBij.lean builds (ThetaD, thetaD_perturb, thetaD_unique_mod, thetaD_injective, thetaD_approx, thetaD_surjective). 3650 lines.
  Next CSD.lean: Sall={a≠0}; dilogH i (Σ_j (−1)^{j+1}/j² y^{j e_i}); Ψ_i := expU; csd B := ThetaD⁻¹(Σ_i dilogH i);
  W z := zeroPart (csd); CT via projR e_k ∘ ham = 0 for basis vectors (extremal ray ⟹ parT e_k hom on all G);
  parT e_k csd = euler m (dilogH k); W z = Ψ_k when Szero z Sall ⊆ ray e_k.
- CSD.lean builds (csd, PsiK, PsiK_ne_one, parT_csd, Wz, Wz_eq_PsiK). Wrote sc/MI-LEAN.md (detailed Lean plan for MI incl. cone-finiteness and relabeling ρ).
- MISupp.lean builds (with_supp, exists_of_coeff, units_eq_one_of_empty, mem_inter, conj_mem_pos/neg, zeroPart/psiR/thetaR/ThetaD_mono). Next MIConj (opExp_conj, conj_expU, logG_conj, f-BCH-lite) and MIPsi (logS_inj, logS_pow, expS_add, ray-mult, U of PsiK^{±1} = (1+y_k)^{±m_k}, substitution formula for Ψ_0^{±1} on α≥0/≤0 classes).
- MIConj.lean builds (opExp_conj, conj_expU, logG_conj, opExp_sub_one_degGe, opExp_add_degGe, expG_add_degGe (f-BCH-lite), kap_expU_inv_mul). Next MIPsi: ray_opExp_mul, U_PsiK=(1+y_k)^{m_k} (m_k≥0), PsiK_inv=expU(−dilogH), U of inverse, binomial coefficients.
- MIPsi.lean builds (expS_add, logS_injective, expS_logS, RaySupp, ray_opExp_mul, Lk, coeff_Lk, euler_dilogH,
  expS_nsmul_Lk, coeff_one_add_pow, PsiK_mem_ray, U_PsiK(_nat), PsiK_inv, U_PsiK_inv, bsh_apply_k). Total 4701 lines.
  NEXT: MIRel.lean (relabeling τ/Rel/ρ between G B cone⁺ and G B' cone⁻'), then MIFin (C1–C3), MIU.
- MIRel core builds (RelData: E²=1, B'=EᵀBE, cone C; tau, om_tau, wt, pair_tau, rel, conv_rel, rel_mul, rel_wbr, rel_one). Next: rel_dsum, rel_ham, rel_opExp_ham, rel_logS, rho (group map on G B CS) + U-values/hom/supports/zval z', zeroPart/psiR/thetaR/ThetaD compatibility.
- 2026-12-08 (resumed after harness restart): MIRel builds incl. rel_dsum, rel_zero, rel_ham, rel_opExp_ham, csupp_pow, rel_pow, rel_degGe_one, rel_logS. Coordinator: exact checks of MI (1)-(6) passed rank 2 deg 8, rank 3 deg 5. Next: rho (group map) in MIRel.
- MIRel.lean COMPLETE & builds: rho (group map, rho_val/mem/mem_sub/U/mul/apply_rel/logG_rho), par_tau, projR_rel, zpr, zval_zpr, zeroPart_congr_z, zeroPart_rho, parT_rho, psiR_rho, thetaR_rho, ThetaD_rho. Next MIFin: Sk, lev, alpha, pplus/pminus, coneP/coneM; C1 (As,A ∈ G B Sk via z0=±(1..0_k..1)), C2 (diag data via Sall decompositions, conj_mem_pos/neg, par_trans), C3 (cone finiteness by level induction w/ kap_expU_inv_mul, thetaD_perturb f=lev, coeff_act for Ψ^{±}_0).

## SC2 (successor of SC, started 2026-12-08)
### HANDOFF (keep current)
- State: MIFin.lean (C1 As_mem/Ab_mem, C2 ThetaD_Ab/ThetaD_As) builds. MIFin2.lean builds (C3): pp/pm/coneP/coneM,
  coeff_PsiK_zero / coeff_PsiK_inv_zero (class formula with Nat.choose), logG_coeff_eq_thetaD (top-level coeffs =
  ThetaD outside T), logG_As/logG_Ab (Ψ_0 relations), Ab_mem_coneM, As_mem_coneP.
- MIU.lean (building so far): rev_conv_iff (Polynomial.reflect), relMut hB k B2 hB2 (RelData, E = Tang.Fmat k B,
  C = cMut = {a_k ≤ pp a}), relMut_tau_class, Rp/Rm, sX/sXt (log As/log Ab), class_equiv (DONE).
- MIU.lean COMPLETE: logG_top, mstep/mstep', mi_unique_lt, mi_unique, **rho_As : (Rp hB k).rho .. (As B) = Ab (μ_k B)**
  (axioms: propext, choice, Quot.sound). CheckAxioms.lean exists in SignCoh/.
- MIW.lean COMPLETE: W_transport_neg (z_k<0: Wz hB z = 1 ↔ Wz hB' ((Rp hB k).zpr z) = 1, zpr with Tang.Fmat k B),
  W_transport_pos (z_k>0, zpr with Tang.Fmat k (μ_k B)). MI (C1–C6) DONE, axioms clean.
- Cluster.lean (bounded NZ: SCAt, SCle, nz_len_of, dualI_succ) and Facet.lean (zfn, Q_nil, Q_step, sc_of_Q,
  facet_main) BUILD. **HEADLINE `rootSC_of_isSkew : IsSkew B0 → FK.RootSC B0` PROVED**, axioms clean.
- Conseq.lean BUILDS: cvec_signCoherent_of_isSkew, scBoth_of_isSkew, fuKeller_gvec_mutation (unconditional FK Thm 6.3(e)),
  hasGVecAt_clusterVar_iff', gmat_transpose_mul_cmat, cmat_mul_oppC', gmat_transpose_eq_oppC', cmat_cons_mutate',
  gmat_row_sign', gmat_mul_B, gmat_cons_mutate', Fpoly_constantCoeff (FZ IV Conj 5.4). All axiom-clean (CheckAxioms.lean).
- Not done (not requested): FZ IV Conj 5.5 (unique max monomial of F); skew-symmetrizable case.
- Build: `lake build QuiverMutation.SignCoh.Conseq` (imports everything).
### SC2 Log
- 2026-12-08: read COMMON/BLUEPRINT/MI/MI-LEAN; fixed MIFin (builds).
- PLAN (SC2, 2026-12-08). Notation x̃=logG A (s-coords, cone⁻), x=logG As=Ψ_0 x̃ (cone⁺), y=logG Y (B'-coords, cone⁻'),
  ỹ=logG Y'=Ψ'_0 y (cone⁺'); ρ⁺: MIRel(B,k) (=s→s' coords), ρ⁻: MIRel(B',k) (=s'→S(s) coords, i.e. Ŝ⁻¹).
  * C3 by level induction: α≥0 classes: x̃_L = ThetaD(A)_L − ThetaD(expU x̃_{<L})_L ⊆ cone⁻ (C2: ThetaD(A)=ThetaD(g) on rays);
    then x_L=(Ψ_0x̃)_L: coeff_b x = Σ_j x̃_{b−je_k} C(α,j) (B_kk=0) ⇒ ⊆ cone⁺. α<0 classes: symmetric from As, x̃=Ψ_0⁻¹x.
  * MIU: MAIN TRICK: per class t (transverse coords), given all four polynomial (C3,C3'), [Rel⁺x = y on class] ⇔
    [Rel⁻ỹ = x̃ on class] (pure polynomial algebra: Q(u')=u'^{p⁺}P(1/u')(1+1/u')^α etc.). Simultaneous level
    induction: α≤0 classes from ThetaD(As)=ThetaD(g)=ThetaD(g')=ThetaD(Y) via ρ⁺ (ThetaD_rho + thetaD_perturb with
    Zt=expU(x_{<L}), ρ⁺Zt=expU(y_{<L})); α>0 classes from A,Y' via ρ⁻. No rational-function argument needed.
  * Transport: z(e_k)<0: W_B(z)=zeroPart(As) (Ψ in − factor), W_B'(z')=zeroPart(Y), ρ⁺ hom injective, zeroPart_rho.
    z(e_k)>0: W_B(z)=zeroPart(A), W_B'(z')=zeroPart(Y'), ρ⁻(Y')=A. z(e_k)=0: CT on both sides (needs genericity).
  * Cluster side (D-formulation, avoids G): D(R,q):=oppC R q, z_i(v)=Σ_{j≠i}γ_j (Dv)_j. Q(R,q): ∀i W_R(z_i)≠1.
    Q(R,[]) by CT. Q(R,q)∧H(d) ⇒ Q(μ_kR,k::q): D'=D·E (local oppC_cons, needs col k of D SC = H(d)), z'=z∘E,
    ε z(e_k) ≥ 0 since col k of D has sign ε. Conclusion: Q ∧ (C·D=1) ⇒ cols of C SC. C·D=1 at length d+1 from
    local NZ induction under H(d) (copies of dualI_cons/dualII_append/oppC_cons/cmat_append_singleton' with bounded SC).
- MIFin2.lean (C3) builds: Ab_mem_coneM, As_mem_coneP (cone_supp_lt level induction).
- MIU.lean builds: class_equiv (polynomial reversal), mstep, mi_unique, rho_As. Uniqueness C5 DONE.
- MIW.lean builds: W_transport_neg/pos. MI COMPLETE (C1–C6). Status message sent to main.
- Cluster.lean + Facet.lean build: rootSC_of_isSkew (sign-coherence for all skew B0). Status sent to main.
- Conseq.lean builds; all headline theorems axiom-checked. Final report sent.
