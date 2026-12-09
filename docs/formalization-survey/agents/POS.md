# POS journal (positivity theorem for skew-symmetric cluster algebras)

## Goal
Lean, standard axioms, unconditional: every cluster variable, as a Laurent polynomial in any seed's variables
(principal coefficients and coefficient-free), has nonnegative integer coefficients (Lee–Schiffler Ann. Math. 2015,
skew-symmetric; GHKK JAMS 2018 Cor 0.4). Also FZ IV Conj 5.5 if it falls out.
Lean dir: lean/QuiverMutation/Positivity/. Docs: docs/formalization-survey/pos/.

## Current state
**HANDOFF (POS3, 2026-12-08): GOAL COMPLETE.** T1–T4 proven in Lean, unconditional, standard axioms
(`lake build QuiverMutation.Positivity.CheckAxioms`: 48 lines, all [propext, Classical.choice, Quot.sound]).
* T1 `Fpoly_nonneg` (Ident.lean), via `thetaF_gvec` (thetaF hB0 (gvecL B0 ks l) = fpsHom (Fpoly B0 ks l)).
* T2 `lrep_nonneg`, `positivity_initial` (Main.lean); T3 `positivity_principal` (Main.lean);
  T4 `positivity_coeff_free` (CFree.lean).
* Session-3 files: ThetaMut (409), ThetaConst (90), ValAt (187), FInit (419), Ident (112), Main (109), CFree (97).
  Positivity/ total 7979 lines. Not done / not planned: FZ IV Conj 5.5 (unique maximal monomial).
Older handoff notes follow.
HANDOFF (POS2, 2026-12-08): joint step DONE. All files build (`lake build QuiverMutation.Positivity.QStep`).
Session-1 files: Monoid, PushTheta, GCSD, Lex, SignPat, Wall, Walk, JointZero, Incoming, Abel, Perturb (see Log).
Session-2 files (POS2):
* Trunc.lean    comm_mod, zeroPart_trunc (A6).
* PosRay.lean   par_trans, exists_prim, prim_unique, posRay_add/trunc/dir_smul, pushPS_posRay,
                eqUpTo_of_posMod, posMod_of_eqUpTo.
* PushPos.lean  AddClosed.nsmul_mem, posRay_sum, sum_posRay_dir, posMod_pushU_of_rays.
* JointAux.lean zeroPart_self, zval_nsmul, pushE_eb, pushU_congr, int_rel_trivial/genFun/genZ_genFun
                (liouvilleNumber 2), samePat_lex_realZ, SamePat.mono, tdeg_pushE_gt, eb_pair_om/zero/coord, no_three_eb.
* Joint.lean    QPos d, R2Pos d (defs), eq_eb_of_tdeg_one, ray_pos (Lemma B), **joint_step**.
* QStep.lean    posMod_zero, qpos_zero, posMod_of_joints, **qpos_step : 1 ≤ d → QPos (d-1) → R2Pos d → QPos d**,
                posMod_wide (directions with >= 3 nonzero coords need only QPos (d-1)).
* Face.lean     zeroPart_face (FACE LEMMA: z_I >= 0 on S, zero set of zeta inside that of z_I => g and g_0^{z_I} have the
                same zero part at zeta; proof = decomposition uniqueness + conj_mem_pos; no restriction hom needed),
                psiR_face, thetaD_face.
* Face2.lean    R2two d (rank-2 statement), faceI/ι2/sel2/proj2/InFace, face_eq, posMod_face, **r2Pos_of_two : R2two d → R2Pos d**.
PLAN to finish Thm 1.13 (files): Push2 (ray_pos_gen with real q + wall_pos_push: walls of gcsd via any CM v' with
pushPS(posTheta c'' NN) = posTheta c N), RayU (U_m(exp h) = expS(euler_m h) for ray h; euler_m liH v = <m,v> log(1+y^v)),
Pent (csd for B=±[[0,1],[-1,0]] = Psi0 Psi1 = Psi1 Psi01 Psi0, walls), KSplit (gcsd(B1,(P,Q)delta_1,1) walls via split
to K_{P,Q}: faces abelian or pentagon, |supp|>=3 by posMod_wide), Scale (sigma(Phi)_m = Phi_{lambda m}),
Integral (zero parts of integral elements integral; ray peeling), SF (iota: f_i -> t_i e_i, sigma, K, integrality),
R2 (split one generator per (axis,t) with data m*delta_t; faces -> SF), Pos (induction, Thm 1.13).
**MILESTONE (2026-12-08, POS2): GHKK Thm 1.13 (skew) PROVEN** — `csd_wall_pos` (Pos.lean): for skew B, primitive v,
z generic on v^⊥: ∀ d, PosMod hB d v (Wz hB z). Also `gcsd_wall_pos` (any positive coordinate data), `qpos_all`.
Axioms: propext, Classical.choice, Quot.sound (CheckAxioms.lean). Files after Face2: Push2, RayU, Pent, PentWalls,
Split, KSplit, IntBasic, Integral, Peel, Scale, Psi2, SF, R2, Pos.
(4) STATUS (POS2, end of session 2): DONE in Lean: Ext.lean (extB, liftU, face_ext), Theta.lean (thetaX, thetaF,
  **thetaF_nonneg**), ThetaBase.lean (**thetaF_basis**), ThetaConj.lean (**Fpart_conj** = E3), ExtMut.lean
  (**mutate_extB** = E7, muMut). REMAINING for T1 (E4, E5, E6, E9 below; E3/E7 done):
  IDENTIFICATION thetaF hB0 (gvec B0 ks l) = Fpoly B0 ks l (as power series), by induction on ks = k :: q:
  E3 conj: kap fdeg 1 (u X u⁻¹) for u = liftU psi (fdeg 0), X ∈ G(fdeg>=1): = u_0 (kap X) (conj_expU in MIConj +
     kap_expG_gen); u_0(y^f G) = y^f u_{bsh Bhat e_f}(G), bsh Bhat e_f = (mu,0); pushU_apply => psi.val mu on PS n.
  E5 rho-compat: (relMut hBhat k ...).rho (liftU phi) = liftU' ((relMut hB0 k ...).rho phi) on coneP (tau on lifted
     exponents = lift of tau_{B0}; check via logG_rho + rel∘pushPS = pushPS∘rel).
  E4 kap fdeg 1 (rhohat Y) = rel (kap fdeg 1 Y) (tau preserves fdeg; logG_rho; hpart commutes with rel).
  E6 lift'(csd B1)⁻¹ csd Bhat' = rhohat(liftU(As B0)⁻¹ * As Bhat) using rho_As (SignCoh MIU) for Bhat and B0,
     csd = Psi*Ab, PsiK Bhat (cs k) = liftU (PsiK B0 k).
  E7 mutate (cs k) (extB B0 mu) = extB (mutate k B0) mu' (mu' = initial-seed g-vector mutation; check vs
     fuKeller_gvec_mutation in SignCoh/Conseq).
  E9 cluster side: rel_f(Psi_{k,mu}(Fpoly B0 (k::q) l)) = Fpoly B1 q l from FK.transp_clusOf [k], separation formula,
     yhat_mutate, x=1 specialisation (Laurent/FPoly isValueAtOne), Fpoly_constantCoeff, not_X_dvd_Fpoly.
  Then T1: 0 ≤ coeff (Fpoly) (thetaF_nonneg); T2 (separation_formula), T3 (transp_clusOf + clusOf_append_reverse),
  T4 (y ↦ 1).

(5) POS3 PLAN (2026-12-08, session 3; supersedes (4) where different). Notation: B1 = mutate k B0, mu = gvecL B0 (k::q) l,
  mu' = muMut B0 k mu, c = [mu_k]_+, Psi = PsiK hB0 k, relC c F (a) := [a_k <= pp B0 k a + c] coeff (tauC a) F,
  tauC a = a with k-coord pp B0 k a + c - a_k (involution on C_c := {a_k <= pp a + c}).
  THETA SIDE (ThetaMut.lean): Z := liftU(As B0)^-1 * As(Bhat) in G Bhat (coneP Bhat k^) and G(Spos zf);
    thetaX(B0,mu) = liftU(Psi^-1) Z liftU(Psi^-1)^-1  (PsiK Bhat k^ = liftU Psi), so Fpart Z = Psi.val mu (thetaF B0 mu);
    rhohat(Z) = thetaX(B1,mu') (rho_As twice + rho∘liftU = liftU'∘rho + mutate_extB);
    Fpart(rhohat Z) = relC c (Fpart Z) (logG_rho; tauhat(fsh a) = fsh(tauC a)); Fpart Z is C_c-supported (log Z in coneP).
    => thetaF B1 mu' = relC c (Psi.val mu (thetaF B0 mu)), Psi.val mu (thetaF B0 mu) C_c-supported.
  THETA CONST (ThetaConst.lean): coeff 0 (thetaF hB0 mu) = 1 (kap tdeg 1 additive; thetaD_perturb with g=1 at e_f).
  CLUSTER SIDE (ValAt.lean, FInit.lean): K := FractionRing (PS n) (PS n has NoZeroDivisors). ev : LPoly n -> K,
    x_k -> 1+y_k, x_i -> 1 (i != k), y -> y. IsValueAt w f := exists p q, ev q != 0, w*q = p, f * ev q = ev p (unique; mul,
    add, inv, zpow, aeval rules). Identity: sep. formula for B1,q + transp [k] (transp_clusOf) + sep. formula for B0,k::q:
      aeval yhat_[k] F1 * prod x_[k]^g' = aeval yhat F0 * x^mu * ymon h. Values: yhat_j -> y_j(1+y_k)^{b_kj}; yhat_[k],j ->
      y_j y_k^{[b_kj]+} (j!=k), y_k^{-1}; x_[k],k -> 1. => in K: aeval w F1 = Psi_0(F0)(1+y_k)^{mu_k} y^h, so
      relC c F1 * y^q = Psi.val mu F0 * y^p (h + c e_k = p - q). F1 = thetaF B1 mu' (IH) => relC c F1 = Psi.val mu theta,
      const coeffs 1 on both => p = q = 0 => Psi.val mu theta = Psi.val mu F0 => theta = F0.
    g-vectors: gvecL B1 q l = gMut B0 k mu (fuKeller_gvec_mutation + hasGVecAt_transp_iff + uniqueness) = muMut B0 k mu.
  MAIN: T1 Fpoly_nonneg; T2 lrep nonneg; T3 via transp + clusOf_append_reverse; T4 via cf_specialise.

## Plan (next steps, in order)
1. Joint.lean — prove the hjoint hypothesis of walk_posMod (CSDPOS A4-A9):
   (a) DONE (JointZero). A4: with hgenZ (z generic on v^⊥ over ℤ^n), the zero set of z_c := zt z p t in ℕ^n∖0 lies in a rank-2 L with
       ω|_L nondegenerate; consequences: for primitive w in it, zval (zfun B w) vanishes there exactly on ray w.
   (b) DONE (Incoming.incoming_posMod). J := zeroPart z_c g; ψ_w(J) = J_0^{zfun B w} = zeroPart (lexZ z_c (zfun B w)) g; for w ≠ v: real ε with
       z_c + ε·realZ(zfun B w) generic on w^⊥ (countable avoidance: Set.Countable, ℝ not countable on intervals) and
       SamePat d with the lex functional ⇒ Q(d−1) gives PosMod (d−1) w.
   DESIGN NOTES for (c)-(e):
     - Directions W := (lowExps n d).filter (primitive ∧ zval z_c w = 0); enumerate by Finset.equivFin. If tdeg v > d,
       PosMod d v is trivial. v ∈ W.
     - ψ_w(J) = J_0^{zfun B w} = zeroPart (lexZ z_c (zfun B w)) g (zeroPart_lexZ; zeroPart at xiF of a ray element is
       itself; psiR_mono to compute in S_c := Szero z_c Sall), logG ψ_w(J) = projR w (ThetaD J) (thetaR_eq_projR).
     - x⁻¹y ∈ G(geS (e+1)) ⇒ logG x EqUpTo e logG y: use SC `log_eqUpTo` / `mem_geS_iff_eqUpTo` (Complete.lean).
     - A6: thetaD_unique_mod (in S_c) ⇒ c := J⁻¹J' ∈ G^{≥d}; thetaD_perturb ⇒ kap tdeg d c vanishes on ray v; split
       kap d c by sign of −p (Szero part = ray v part = 0), use Kappa API (c ≡ expU(kap d c) mod d+1, centrality of
       degree-d elements mod d+1) and decomp_unique_mod ⇒ (J_0^{−p})⁻¹ J'_0^{−p} ∈ G^{≥d+1}.
     - Walls of gcsd'' (rank r) at lex points lex(pullZ(−p), q''): q'' real, q''(x₀)=0, generic on ℤ^r:
       q''(c) := τ·c·|x₀|² − (τ·x₀)(x₀·c) with τ_i = T^i, T transcendental (Mathlib Liouville) ⇒ LexGen ⇒ exists_perturb.
   (c) CM: v' : Fin r → ℕ^n the primitive w in the zero set with tdeg ≤ d; data from PosMod witnesses;
       J' := pushU (gcsd (pullB B v') c'' N''); ThetaD(J') = pushPS(posTheta) (ThetaD_pushU, pushPS_liH).
   (d) A6: thetaD_unique_mod + thetaD_perturb ⇒ J_0^{−p} ≡ J'_0^{−p} mod G^{≥d+1}.
   (e) A8 DONE (zeroPart_abel). Remaining: J'_0^{−p} = pushU((gcsd'')_0^{pullZ(−p)}) (zeroPart_pushU), its log is
       restr of logG on π⁻¹(ℚv) = Σ over rays; each ray part = logG of the wall of gcsd'' at a generic point
       (zeroPart_abel at q generic on the ray inside π⁻¹(ℚv), then zeroPart_lexZ / samePat with a real point).
2. R2 base: Pent.lean (pentagon by U-values for B = [[0,1],[-1,0]]), Scale.lean (σ: G(λB) ≅ G(B), rank 2),
   Integral.lean (ordered product along a segment + peeling), SF/R2 assembly via K_{p,q} (CSDPOS §B).
3. Pos.lean: induction Q₁(d)/SF(d)/R2(d)/Q(d) ⇒ GHKK Thm 1.13 (skew) as `csd_wall_pos`.
4. Theta (BLUEPRINT §2.3), FInit (§2.4), Main (T1–T4).
NOTE: lake globs QuiverMutation/** — never leave broken scratch files there (use lean/old/Positivity/scratch).

## Session 2 (POS2, 2026-12-08) — revised plan for (1)-(3) (supersedes CSDPOS §B where they differ)
* Induction: Q(d) [all ranks, gcsd data] <= Q(d-1) + R2(d) [rank 2, any gcsd data]. At a joint L:
  outgoing walls = pi_*(abelian products of walls of g'' at rays r''). |supp r''|=1: CT (data). r'' uses a non-basis
  generator: k-degree >= j-degree+1 => Q(d-1). Else supp r'' = {a,b}, v'_a=e_i, v'_b=e_j: restriction rho to rank 2 => R2(d).
  (L contains at most 2 basis vectors.) If L contains <= 1 basis vector, R2 is not needed ("JL without R2").
* R2(d) <= split (CM, one generator per factor, all generators -> e_1/e_2): walls r'' with |supp|>=3: walk for g_s at r''
  has joints with <=1 basis vector (else r'' in span of 2 basis vectors) => JL without R2 + Q(d-1); |supp|=2: rho => SF(d).
* SF(d) (data (1/t)Li_{te1}, (1/t')Li_{t'e2}, form b) <= iota (f1->t e1, f2->t' e2), SCALING sigma, split to K_{p,q}
  (|supp|>=3: as above; |supp|=2: rho + PENT or abelian), then INTEGRALITY.
* SCALING is trivial: sigma(Phi)_m := Phi_{lambda m} maps G(lambda B) -> G(B) (hom; ham_{lambda B}(h, lambda m) = ham_B(lambda h, m)),
  so logG_B(sigma phi) = lambda logG_{lambda B}(phi), ThetaD scales by lambda, zero parts commute. No faithfulness needed.
* INTEGRALITY (replaces path-ordered peeling): Z := {Phi : Phi_m(1) in Z[[y]] forall m} is a subgroup; THEOREM: g in Z =>
  g_0^z in Z (run the decomposition degree by degree with integral factors X_a := exp(kappa_a liH(a)), kappa_a*gcd(a) in Z
  because euler_m(kappa_d c) = degree-d part of U_m(c)-1 is integral). Ray element integral => c_t in Z. E = Psi_1 Psi_2
  (psi-check) integral since U_m(Psi[tv]^{1/t}) = (1+y^{tv})^{<m,v>}.
* PENT: Psi_1Psi_2 = Psi_2Psi_12Psi_1 for B=[[0,1],[-1,0]]: U_m check, Phi_m(F) = U_m*Phi_0(F), Phi_0 ring hom,
  Phi_0(y^b) = y^b U_{Bb}; U_m(Psi_v) = (1+y^v)^{<m,v>} (ham on ray-supported series = mult by euler_m h).
* rho (restriction to a coordinate face F_I): R := subst X_a -> 0 (a notin I) is a Poisson morphism; rho(phi) := expU(R log phi);
  hom via IsGElt.ext like pushHom; rho kills G_{S\F}, fixes G_F, maps G_{Spos z} into G_{Spos z cap F}; hence walls of g at
  directions in F = walls of rho(g), and rho(gcsd) = pushU_iota(gcsd(B_I, c_I)) by ThetaD.
* Generic second functional: y2(c) = (tau.c)|x0|^2 - (tau.x0)(x0.c), tau_i = T^i, T transcendental => GenZ y2 x0.

## Log
- 2026-12-08: journal created, dirs created.
- 2026-12-08: read SC BLUEPRINT/MI/MI-LEAN, SC journal (SC complete: rootSC_of_isSkew, MI rho_As, W-transport).
  Downloaded LS 1306.2415 into docs/papers/lee-schiffler-1306.2415/ (src/main.tex, paper.pdf). LS = very intricate
  (rank-3 analysis, floor-of-ratio sums, depends on LS3 = 4 long theorems); Route B judged high-risk, ~30k+.
  GHKK App. C (rank-2 positivity via affine perturbation, geometric); Nakanishi III §4 Ordering Algorithm (algebraic,
  nested pentagon rewriting, informal termination), §4.3 joints (topological), §7 broken lines + CPS transitivity (geometric).
- KEY IDEAS (Route A', curve-free; written 2026-12-08):
  (1) THETA VIA EXTENDED SEED: add vertex f, Bhat = [[B, -mu],[mu^T,0]]-ish (f-row = -mu^T). ghat = csd(Bhat).
      P(Q) := lift(g_-^Q) ghat^{-1} lift(g_+^Q) (Q generic functional on N). Mod f-degree>=2 it is pure f-linear
      (V = y^f*PS n, abelian). TRANSITIVITY IS A TRIVIAL IDENTITY: P(Q') = lift(th) P(Q) lift(th)^{-1}, th = g_-^{Q'}(g_-^Q)^{-1}.
      Conjugation on V = weight-w action (w = f-column of Bhat): theta_Q := y^f * F_Q(y), F_{Q'} = th_w(F_Q).
      POSITIVITY: P(Q) = product of f-linear parts of ghat wall elements at (Q,s) on hyperplanes (n,1)^perp (vertical
      line), each positive by CSD positivity for Bhat (size n+1). No broken lines, no CPS.
      Source/sink: if f-row <= 0 on N+ then ghat = lift(g)*Psi[f] and P(Q_+) = -y^f (monomial). FK 6.3(e): f-row -g_{l;t}
      evolves (never mutating f) like -(g-vector wrt mutated initial seed); at seed t it is -e_l (sign-coherent).
  (2) CSD POSITIVITY ALGEBRAICALLY (joint walk): z generic on n^perp, p = om(.,n), z_t = z + t p. For t>>0
      W(z_t) = psi_n(g). Critical t: rank-2 perpendicular joints L, J = g_0^{z_tc} in G_{Sigma cap L};
      W(z_{tc+eps}) = J_0^{p} = psi_n(J) (incoming), W(z_{tc-eps}) = J_0^{-p} (outgoing). J = pi_*(ghat'') by
      CHANGE OF MONOID pi: Z^k -> Z^n (one generator per incoming direction, data on coordinate rays,
      B'' = pi^* omega) via psi-bijection; outgoing = pi_* of abelian zero part = product of walls of g'' at generic
      points (order decreases unless both generators are basis vectors e_i,e_j -> rank-2 base R2).
      R2 base: change of lattice iota (f1->t e1, f2->t' e2) + scaling sigma (rank 2 nondegenerate, faithful on weight 0)
      to unimodular form with integer multiplicities, split (change of monoid) -> pentagon joints. Integrality by
      peeling an ordered product (rank-2 path-ordered structure). Induction: Q(d) <= Q(d-1) & R2(d); R2(d) <= Q_1(d);
      Q_1(d) <= Q(d-1) & pentagon. Positivity notion: W = prod_t Psi[t n]^{c_t/t}, c_t in N.
  (3) CHAMBERS: U_{g_{l;t}}(theta_{C+<-C_t}) = F_{l;t} via decomposition transport (generalize W-transport to +/-
      parts) along the path, or via initial-seed-mutation of F-polynomials.
- 2026-12-08: BLUEPRINT.md written; route A' (curve-free GHKK, ~18-28k lines). Messaging main.
- 2026-12-08: CSDPOS.md written. Positivity/Monoid.lean part 1 builds (pushE, pushPS via MvPowerSeries.subst, coeff_pushPS, fib, eq_of_monomial_cross). NOTE: write SignCoh.trunc (MvPowerSeries.trunc clashes under open MvPowerSeries).
- 2026-12-08: Monoid.lean complete through zeroPart_pushU (build: lake build QuiverMutation.Positivity.Monoid).
- 2026-12-08: PushTheta.lean builds (ThetaD_pushU).
- 2026-12-08: CSDPOS.md §C: lex tie-breaker walk (no real analysis in the walk), A9 unconditional.
- 2026-12-08: GCSD.lean builds (CT generalized).
- NOTE: scratch tests go in lean/old/Positivity/scratch (outside build glob; QuiverMutation/** is globbed).
- 2026-12-08: Lex.lean builds (lexProdOrd instance with Prod.Lex.instLinearOrder path, lexZ, Spos/Szero/Sneg_lexZ, zeroPart_lexZ).
- 2026-12-08: SignPat.lean builds (lowPart, exists_trunc, zeroPart_signPat = A1).
- 2026-12-08: Wall.lean builds: posU, PosMod(.congr/.mono), posMod_of_logG, IsPrim(.eq_eb), zeroPart_congr_sign, projR_smul, thetaR_eq_projR.
- 2026-12-08: Wall.lean complete (A3 + base positivity of psiR(gcsd)).
- 2026-12-08: Walk.lean builds (walk_posMod). Journal state/plan rewritten for handoff.
- 2026-12-08: JointZero.lean builds (zvalZ, GenZ, omZ, key_inRay, om_ne_of_zero, par_of_zero).
- 2026-12-08: Incoming.lean builds (zvalZ_zt, GenZ.par, inRay_of_zeroZ, exists_avoid via Set.Countable.dense_compl, sgn_add_small, incoming_posMod = A5).
- 2026-12-08: Abel.lean builds (A8).
- 2026-12-08: Perturb.lean + CheckAxioms.lean (all clean). Session-1 handoff notes written.
- 2026-12-08 (POS2): Trunc.lean (comm_mod, zeroPart_trunc = A6), PosRay.lean (exists_prim, prim_unique, posRay_add/
  trunc/dir_smul, pushPS_posRay, eqUpTo_of_posMod, posMod_of_eqUpTo), PushPos.lean (posMod_pushU_of_rays: pi_* of an
  abelian element with positive rays is positive), JointAux.lean (zeroPart_self, zval_nsmul, pushE_eb, pushU_congr,
  genFun/genZ_genFun via liouvilleNumber 2, samePat_lex_realZ, tdeg_pushE_gt, no_three_eb) all build.
  NEXT: Joint.lean = joint_step (hjoint of walk_posMod) from QPos(d-1) + R2Pos(d) [conditional on 2 basis vectors in zero set].
- 2026-12-08 (POS2): Face.lean, Face2.lean (R2two → R2Pos), Push2.lean (ray_pos_gen, WallHyp, wall_pos_push),
  RayU.lean (expS_logS, logS_inj, expS_add, SuppPar, ham_eq_mul, expG_one_ray, euler_liH, liU, logS_liU, liU_one),
  Pent.lean (gzero_one, gapply_eq_mul, gzero_ym, glogS_zero, logS_mul_units, pair_bsh, pair_eb, om_eb, expS_zero',
  **pentagon** : liU e0 * liU e1 = liU e1 * liU (e0+e1) * liU e0 for B 0 1 = 1) all build, sorry-free.
  NEXT: PentWalls (csd = Psi0 Psi1 psi-check; walls), abelian rank-2, KSplit, Scale, Integral, SF, R2, Pos.
- 2026-12-08 (POS2): PentWalls.lean (posMod_basis, posMod_one, logG_one', liU_mem_of, logG_liU, delta1, csd2_eq
  [psi-check for B 0 1 = 1, standard data], pent_walls), Split.lean (Rank2Walls, abel_walls, swap2, pent_walls_neg,
  walls_split), KSplit.lean (kData, kGen, k_walls: B 0 1 = ±1, multiplicities P,Q at t=1) all build.
  DESIGN for SF (data m0 delta_{t0}, m1 delta_{t1}, beta = B 0 1 ≠ 0): iota f_i -> t_i e_i, pullB B iota = lambda•B1
  (lambda = t0 t1 |beta|), E' = ThetaD^{-1}((m0/t0)liH f0 + (m1/t1)liH f1) in G(pullB B iota), sigma(E') = K =
  gcsd(B1, kData (m0 t1|beta|) (m1 t0|beta|), 1); log W_E = pushPS(log H) = (1/lambda) pushPS(log W_K) ≡
  (1/lambda) posRay(w, c', N') (direct, not posMod_pushU_of_rays); then INTEGRALITY: W_E integral (zero part of the
  integral E = X0 X1 [psi-check generalised to any beta>0 and any axis data]) => lambda | c'_s => PosMod.
  Integral.lean plan: IntUpTo e F, IntG e Phi; closed under mul/inv (coeff_apply), X_a = liU a kappa_a integral when
  kappa_a*<m,a> ∈ Z (U_m = expS(k log(1+y^a)) = (1+y^a)^k), induction like decomp_exists_mod with integral factors.
- 2026-12-08 (POS2): IntBasic.lean (ZZ, IntUpTo, IntG, closure, int_ring_inv, intG_apply/mul/inv, expS_nat_smul_logS,
  intUpTo_expS_int, intG_liU, kap_liU) and Integral.lean (int_part, decomp_int, **zeroPart_int**) build, sorry-free.
  NEXT: Peel.lean (rank 2: IsPrim w -> exists m, pair m w = 1; W in ray, IntG d, log W ≡ (1/lam) posRay => PosMod),
  Scale.lean, SF.lean, R2.lean, Pos.lean.
- 2026-12-08 (POS2): Peel.lean (exists_pair_one_two, coeff_expS_low, intUpTo_expS_sum, coeff_logS_one_add_ym,
  **posMod_of_int**), Scale.lean (scaleOp/scaleHom/scaleU, isGElt_scale, scaleOp_expG, logG_scaleU, zeroPart_scaleU,
  thetaD_scaleU) build. NEXT: Psi2.lean (general rank-2 psi-check: ThetaD(X_i X_j) for B i j > 0, X = liU (t e) q),
  SF.lean (assembly as in DESIGN above), R2.lean, Pos.lean.
- 2026-12-08 (POS2): Psi2.lean (om2_ij, univ_two, thetaD_prod2) and SF.lean (sfData, posRay_sf(Data), sgnB, iotaT,
  pullB_iota, eqUpTo_pushPS, intG_gcsd_sf, **sf_walls**: QPos(d-1) => all walls of rank-2 gcsd with single-factor
  data positive mod d) build. NEXT: R2.lean (split rank-2 data into generators (i, s ∈ Fin (N+1)) with data
  sfData-form, NN = N+1; faces -> abel_walls / sf_walls) => R2two d; Pos.lean (induction, csd_wall_pos).
- 2026-12-08 (POS2): R2.lean (r2Gen/r2T/r2M/r2Data, r2_theta, r2two_of) and Pos.lean (qpos_all, gcsd_wall_pos,
  csd_eq_gcsd, **csd_wall_pos**, posU_one) build; CheckAxioms extended: all clean. Status message to main.
- 2026-12-08 (POS2): Ext.lean (extB, isSkew_extB, liftV, pullB_liftV, fdeg, zf, liftU, face_ext, ThetaD_congr_B)
  and Theta.lean (hpart_expG_one_gen, kap_expG_gen, kap_eq_hpart_logG, liouville_pos, qpos (generic positive),
  thetaX, thetaX_mem, fsh, thetaF, **thetaF_nonneg**: all coefficients of the theta series are >= 0) build.
  Positivity proof needs NO vertical walk: coefficient (a,1) of kap fdeg 1 X only sees X_0 at zh = (Q,-Q(a)),
  and X_0 = wall of csd(extB) at zh (lift(csd B0) is on the positive side for Q in C+).
  NEXT: identification thetaF hB0 (g-vector of x_{l;ks}) = Fpoly B0 ks l (E3–E9).
- 2026-12-08 (POS2) PLAN E8 (ThetaBase.lean): mu = Pi.single l 1: csd(extB B mu) = liftU(csd B) * liU (eb last) 1
  (psi-check: face directions via psiR_face/thetaD_face; e_f via psiR_eq_of + parT_mul/parT_eq_zero at p = zfun e_f
  (p >= 0, zero part L0*Psi_f); mixed w (w_f>=1, w' != 0): zero part L0 or L0*Psi_f, parT w = 0) => thetaX = Psi_f,
  thetaF = 1.  Then E3 (conj: Fpart(liftU psi * X * liftU psi⁻¹) = psi.val mu (Fpart X)), E4-E6 (global transport via
  As/Ab, rho_As for extB and B0, rho∘liftU = liftU'∘rho), E7 (mutate k (extB B0 mu) = extB (mutate k B0) mu'), E9.
- 2026-12-08 (POS2): ThetaBase.lean (eZ, parT_one, psiR_eq_one_of, om_eb_right/left, zval_zfun_last, om_last_left,
  face_not_par, prim_eb, **csd_ext_basis**: csd(extB B e_l) = liftU(csd B)*liU e_f 1, thetaX_basis, **thetaF_basis**:
  thetaF hB (eZ l) = 1) builds. NEXT: E3 conj formula; E4–E7 transport (read MIRel RelData/rho/zeroPart_rho/logG_rho).
- 2026-12-08 (POS2): ThetaConj.lean (shF, faceP, fsh_faceP, coeff_shF_fsh/of_ne, hpart_fdeg_one, hpart_shF, Fpart,
  thetaF_eq_Fpart, pullW_bsh_last, **Fpart_conj**: Fpart(liftU psi * Y * liftU psi⁻¹) = psi.val mu (Fpart Y)) builds (E3 done).
- 2026-12-08 (POS2): ExtMut.lean (muMut, mutate_extB) builds. CheckAxioms: 34 headline lines, all
  [propext, Classical.choice, Quot.sound]; no sorry. Positivity/ total 6542 lines. END OF SESSION 2 (handoff above).

- 2026-12-08 (POS3): ThetaMut.lean builds (csd/PsiK/Ab/logG_congr, liftU_mul/inv/val, logG_liftU, PsiK_ext,
  pp_extB/lift/fsh, lift_coneP, liftU_mem_coneP, Rp_tau_ne/k, rel_pushPS, rho_one', rho_inv', tauC, relC, CSuppC,
  relC_relC, rho_liftU (E5), Zm, thetaX_eq_conj, Zm_mem_pos, Fpart_Zm, rho_Zm (E6), **theta_mut**:
  thetaF(mutate k B0, muMut B0 k mu) = relC B0 k [mu_k]+ (Psi.val mu (thetaF B0 mu)), **theta_mut_csupp**). E4-E6 DONE.
  NEXT: ThetaConst.lean (coeff 0 thetaF = 1), then ValAt.lean / FInit.lean (cluster side).
- 2026-12-08 (POS3): ThetaConst.lean (**thetaF_const**: coeff 0 thetaF = 1), ValAt.lean (KF = FractionRing PS, ev, IsVal
  + rules), FInit.lean (fpsHom, iK_U, psi0, aeval_sv, ymU, wvU/wexp/tau0, relC_fps_eq_sum, iK_relC, isVal_yhat0/yhat1/x1,
  **kf_identity**, **ps_identity**) build. NEXT: Ident.lean (gvecL_mutate, cancel_ym, thetaF_gvec, T1 Fpoly_nonneg).
- 2026-12-08 (POS3): **MILESTONE: IDENTIFICATION + T1 PROVEN.** Ident.lean: gMut_eq_muMut, gvecL_mutate, cancel_ym, Psi_inj,
  **thetaF_gvec** (thetaF hB0 (gvecL B0 ks l) = fpsHom (Fpoly B0 ks l)), **Fpoly_nonneg** (T1). CheckAxioms imports Ident;
  all 44 lines [propext, Classical.choice, Quot.sound]. NEXT: Main.lean T2 (lrep nonneg), T3 (any seed via transp),
  T4 (coefficient-free via cf_specialise). Status message sent to main.
- 2026-12-08 (POS3): Main.lean builds: lrep_injOn, lrep_apply_eq_coeff, **lrep_nonneg / positivity_initial** (T2),
  mapDomain_nonneg, **positivity_principal** (T3: x_{l;ks'} = sum f(a,h) prod x_{i;ks}^{a_i} y^h, f >= 0).
  NEXT: T4 — refactor ValAt to IsValG (generic hom into a field), ev1 (y -> 1), values of clusOf = cfClusOf via
  cf_specialise, then positivity_coeff_free.
- 2026-12-08 (POS3): ValAt refactored to a generic `IsVal φ` (φ : LPoly n →+* K, K a field; isVal_aeval states the value
  with eval₂ (Int.castRingHom K) to avoid Algebra ℤ instance mismatches). CFree.lean: ev1 (y ↦ 1), isVal1_iS,
  isVal1_clus (via Laurent.cf_specialise), cfClus_ne_zero, IsVal.sum, **positivity_coeff_free** (T4). CheckAxioms
  imports CFree: 48 lines, all standard. GOAL COMPLETE; final report sent.
