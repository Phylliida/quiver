# KAC journal (continues GAB part 3)

## Goal
Kac's theorem (a)+(b) over every algebraically closed field, unconditional, standard axioms
(KAC-BLUEPRINT.md §5 route S2–S6). Part (c) NOT to start. Lean dir `lean/QuiverMutation/Kac/`
(imports `Gabriel/` read-only). Paper proof of new math: `docs/formalization-survey/gab/KAC-PROOF.md`.
Status paragraph to `main` after each of S2…S6.

## Current state
- 2026-12-08 FINAL: **Kac's theorem (a)+(b) + infinitely many for imaginary roots over every algebraically
  closed field DONE**: `kac_theorem`, `kac_theorem_rep` (Kac/Transfer.lean), standard axioms only.
  Build: `lake build QuiverMutation.Kac.CheckAxioms` (25 `#print axioms`). 18 files, ~5.9k lines.
  Part (c) (1 − q(α) parameters) NOT started (KACPAR, as instructed).
- 2026-12-08 (late): S2, S3, S5, S6 DONE over Ω p = \bar F_p (`kac_omega` in Kac/Fund.lean, standard axioms,
  `lake build QuiverMutation.Kac.CheckAxioms`). Status messages sent for S2, S3, S5, S6.
  REMAINING: S4 = `Kac/Transfer.lean`: first-order sentence φ_{B0,α,N} with K ⊨ φ ↔ PhiN K B0 α N for every
  field K (variables: entries of N matrix reps; indecomposable via isIndec_ofM_iff [∀ e, Hom ∧ idem → e=0 ∨
  e=1]; non-iso via iso_ofM_iff; polynomials in FreeCommRing V → termOfFreeCommRing, realize_termOfFreeCommRing;
  quantifiers Formula.iAlls/iExs). Then transfer: Ω p ⊨ ψ ∀p ⇒ ACF p ⊨ ψ (ACF_isComplete + model instance)
  ⇒ ACF 0 ⊨ ψ (ACF_zero_realize_iff_infinite_ACF_prime_realize) ⇒ every alg. closed K. Final theorem
  `kac_theorem` over any [Field K] [IsAlgClosed K]: (a) PhiN K B0 α 1 ↔ IsKMPosRoot (gcm B0) (toZ α);
  (b) real ⇒ PhiN 1 ∧ ¬PhiN 2; (c) imaginary ⇒ ∀ N, PhiN N.
- 2026-12-07: started. Read COMMON, blueprint, GAB journal, PLAN.
- 2026-12-08: **`Kac/Fund.lean` BUILT: phi_fund (K-step over Ω p), kac_omega (Kac (a)+(b)+infinitely many
  over \bar F_p, unconditional)**. S6 DONE over Ω p. NEXT: S4 Lefschetz transfer to all ACF (Transfer.lean).
- 2026-12-08: **`Kac/BrickCount.lean` COMPLETE**: + bil_self_eq, sum_sq_le_repDim, card_GLα_le, card_stab_ge,
  **exists_bricks** (q ≥ 2C(β) and q ≥ 2N+2 ⇒ N pairwise non-iso bricks of dim β over F). NOTE: `q` is local
  notation for card F — never use `q` as a binder name. NOW `Kac/Fund.lean` (K-step over Ω p).
- 2026-12-08: `Kac/BrickCount.lean` BUILT so far: repDim, card_MR, sqSet, card_sqSet_le, tupSet, Yset(_eq),
  arrowExp, card_Yset_le, sum_arrow, gcm_eq, exponent_identity, gamSet, exp_le, rank_smul_of_ne,
  T1set/T2set, card_T1_le, card_T2_le, cBeta, **card_nonbrick_le** (#nonbricks·q ≤ C(β)·q^R).
  NEXT: exists_bricks (N pairwise non-iso bricks if q ≥ max(2C(β), 2N+2)); then Fund.lean.
- 2026-12-08: **`Kac/NonBrick.lean` BUILT**: IsBrick, rkV, eq_zero_of_rank_zero, eq_one_of_idem_rank,
  two_mul_rank_le_of_sq_zero, isHomM_pow, matOfHom_npow, **nonbrick_witness** (primitive in ℕ-form:
  ∀ d > 1, ¬ ∀ i, d ∣ β i). NOW `Kac/BrickCount.lean`: repDim, card_MR, sqSet/card_sqSet_le, tupSet
  (piFinset), Yset (piFinset over arrows), exponent identity (loop-free), card_nonbrick_le, brick count
  ≥ q^R/2, exists_bricks (N pairwise non-iso via orbit sizes ≤ |GL|/(q−1), Finset.card_le_mul_card_image).
- 2026-12-08: **`Kac/LinCount.lean` COMPLETE**: + rank_one_sub_idem, card_inter_idem (≤ q^{r'r}q^{(m'−r')(m−r)}),
  interMap, card_filter_inter, card_inter_sqzero (≤ q^{(m−r)(m'−r')+rr'}; ambient complement W of
  range in ker to dodge nested-submodule TC failures). NEXT: `Kac/NonBrick.lean` (classification:
  non-brick x of primitive β ⇒ idempotent e≠0,1 or square-zero e≠0 with rank vector γ, 0<γ<β; via
  isIndec_ofM_iff, Fitting on homOfM, division-ring case: D = endSub x with DivisionRing.ofIsUnitOrEqZero,
  F^{β_i} a D-module ⇒ q^{β_i} = |D|^k ⇒ dim_F D | β_i), then `Kac/BrickCount.lean` (|T1|,|T2| bounds via
  Fintype.piFinset products, exponent identity R + bil(γ,γ'), C(β) = 2Π(β_i+1)2^{|β|}).
- 2026-12-08: `Kac/LinCount.lean` BUILT so far: card_GL_ge, exists_rank_factor, exists_left_inv/right_inv,
  card_fiber_le, QP_eq, **card_sq_le** (#{N²=cN, rank r}·|GL_r| ≤ q^{mr}q^{r(m−r)}). NOW: P3 (idempotent
  intertwiners, factorization injection M ↦ (Q'MP, Q̄'MP̄)), P4 (square-zero, finrank via restrict maps:
  Φ = restriction to ker a into S = {f : f(range a) ⊆ range b}; θ : S ↪ Hom(W0U, W0') × Hom(W, U');
  κ : ker Φ ↪ Hom(V1, U'), V1 complement of ker a).
- 2026-12-08: **`Kac/Tower.lean` COMPLETE** (~790 lines): + iso_soc, isoTop, **iso_of_tw_iso**, towDim (abbrev
  m*β i), towerM (finProdFinEquiv indexing), towerM_map, towE, towerIso : ofM (towerM V D m) ≅ tw V D m.
  NEXT = BrickCount (last analytic piece), plan:
  * `Kac/LinCount.lean`: (A1) 2^r·|GL_r(F)| ≥ q^{r²} (Matrix.card_GL_field); (A2) rank factorization
    N = P*Q (P m×r rank r via basis of range; Q = coords), cancellation ⇒ Q*P = c•1 when N*N = c•N;
    count #{N : N*N = c•N, rank r}·|GL_r| ≤ q^{mr}·q^{r(m−r)} (fibres (Pg, g⁻¹Q); for fixed P, Q ↦ QP
    surjective so #{Q : QP = C} ≤ q^{r(m−r)}); (A3) |C(A,B)| ≤ q^{rr'+(m−r)(m'−r')} for idempotents
    (restriction to range/ker, abstract submodules, finrank) and for square-zero (Φ = restriction to ker A
    into {f : f(range A) ⊆ range B} [≤ rr'+(m−2r)(m'−r') via complement W of range A in ker A];
    ker Φ ↪ Hom(U, ker B), U complement of ker A).
  * `Kac/BrickCount.lean`: non-brick x of primitive β ⇒ idempotent or square-zero endo with rank vector
    0<γ<β (Fitting + field case impossible by d | β_i); |T_γ| ≤ Σ_e |Y_e|, |Y_e| = Π_arrows |C(e_s,e_t)|;
    exponent 2Σγγ' + Σ_p(γ_sγ_t + γ'_sγ'_t) = R + bil(gcm)(γ,γ') ≤ R−1 (kac_lemma_prim); T2 divides by
    (q−1) (scalar multiples). Then #bricks ≥ q^R/2 for q ≥ 2C; N pairwise non-iso bricks for q > 2N+1
    (orbit size ≤ |GL_β|/(q−1) ≤ q^{Σβ²}/(q−1) ≤ q^R/(q−1) as q(β) ≤ 0).
  * `Kac/Fund.lean`: K-step: α = m•β, bricks V_j over Fq p r (r large), D_j ∉ im δ (dim count: Ext¹ =
    1−q(β) ≥ 1 i.e. rank δ < dim C1), towers towerM; base change to Ω: indecomposable (finite L, brick_ext,
    not_range_ext, tw_isIndec over L), pairwise non-iso (iso_of_tw_iso over L + iso_of_ext). Discharge hK.
- 2026-12-08: `Kac/Tower.lean` parts 2–3 BUILT: inclLin/inclHom/botLin/topHom/shiftLin, decomp_bot_incl,
  twArr_bot, finrank_hom_V_tw_le, finrank_hom_tw_le, tau_pow_apply, tau_pow_m, npow_tau_m, socHom_ne_zero,
  eq_soc_of_tau, tauPow (+linearIndependent), end_tw_span, end_comm_tau, idem_eq_zero_of_soc, **tw_isIndec**.
  NEXT: iso_of_tw_iso; towerM (matrix form, finProdFinEquiv) ≅ tw, map-compatible.
  API notes: Module.End.mul_apply / Module.End.mul_eq_comp; Matrix.smul_mulVec; Module.finrank_pi_fintype.
- 2026-12-08: `Kac/Tower.lean` part 1 BUILT (twArr, tw [abbrev!], tauLin/tauHom, socLin/socHom, compMat,
  compMat_eq, hom_V_tw). Part 2 plan: inclLin/inclHom (tw j → tw (j+1)), topHom, botLin, shift
  decomposition; finrank Hom(tw j, tw m) ≤ j; τ^l independent ⇒ End = span; indecomposable via
  e∘soc = c·soc, e commutes with τ, ker τ = im soc; iso_of_tw_iso via A = φ⁻¹τ'φ, A∘soc = 0.
- 2026-12-08: `Kac/KacLemma.lean` BUILT: sos_identity, kac_lemma, Primitive, kac_lemma_prim (≤ −1),
  bil_self_nonpos_of_fund, exists_primitive.
  NOW `Kac/Tower.lean` design: abstract rep `tw V D j` (spaces Fin j → Fin β_i → k, arr f l = V f_l +
  [l>0] D f_{l−1}); homs: shift τ, socHom (v ↦ v at l=j−1), inclusion ι' : tw j → tw (j+1) (shift),
  top π : tw (j+1) → V (f ↦ f 0), σ (not a hom). Lemmas: hom_V_tw (Hom(V,tw j)=k·soc, block induction with
  brick + D ∉ im δ), finrank Hom(tw j, tw m) ≤ j (restriction ρ = ∘ι', ker ↪ Hom(V, tw m) via X ↦ X∘σ),
  τ^l (l<m) independent ⇒ End = span τ^l ⇒ IdemTriv; iso of towers ⇒ iso of bricks (socle component of
  φ∘soc); matrix form towerM (finProdFinEquiv) ≅ tw, map-compatible.
- 2026-12-08: `Kac/Assembly.lean` BUILT: phiN_congr, phiN_reflect_any, phi_simple, phi_of_root_of_fund
  (S6 reduction, hypothesis hK = K-step), **root_of_phi (S5, unconditional over Ω p)**.
  NEXT K-step files: `KacLemma` (sum-of-squares identity, kac_lemma, primitive decomposition),
  `Tower` (tower lemma), `BrickCount` (counting over F_q), `Fund` (K-step over Ω p, discharge hK).
- 2026-12-08: `Kac/Reflect.lean` BUILT: gcm, LoopFree, isCartanLike_gcm, gcm_congr, toZ, reflVec_eq_r,
  sinkAt/srcAt (+ucount lemmas, isSinkRefl_sinkAt), PhiN (N pairwise non-iso indecs), phiN_reflect,
  suppConn_of_indec. NOW: `Kac/Assembly.lean` (S5 + S6 reductions over Ω p with the K-step as an internal
  hypothesis `hK`, discharged later by `Kac/Fund*.lean`).
- 2026-12-08: **S3 DONE**: Kac/{Fields,MatRep,BaseChange,Lang,ClassOps,Orbits,Count}.lean; headline
  `kac_indec_omega_orientation` (N pairwise non-iso indecs of dim α over \bar F_p transfers between
  orientations), `fixCount_orientation`, `lang`, `descent`, `iso_of_ext`, F1–F3; all standard axioms.
  Scratch probes now live in lean/old/Kac/scratch (outside glob; run with `lake env lean`).
  NEXT: S4 (transfer to all ACF via Mathlib Lefschetz) or S5/S6 first? Plan: S5+S6 over Ω p
  (reflection reductions + K-step counting), then S4 transfers final statements.
- 2026-12-08: **S2 DONE**: `Kac/IndecCount.lean` (namespace `QuiverMutation.KacThm` — coordinator renamed it;
  use KacThm in all files) `kac_indec_orientation` standard axioms; `Kac/CheckAxioms.lean`.
  Build: `lake build QuiverMutation.Kac.CheckAxioms`. Status sent to main.
- 2026-12-08: gab/KAC-PROOF.md WRITTEN (complete paper proof S3–S6; §5.2 uses the *pairs* count:
  #idempotents/square-zero of rank r ≤ 2^r q^{2r(m−r)} via rank factorization A·B, intertwiner dims via
  restriction maps — no conjugacy normal forms needed). NEXT: S3 in Lean (design below).

## Plan (refined, see KAC-PROOF.md for the mathematics)
Key simplifications found at start (to be written in KAC-PROOF.md):
1. **Kac's lemma, elementary**: α ∈ K, t_i = β_i/α_i: (β,α−β) = Σ_i r_i(t_i−t_i²) + ½Σ_{i≠j} c_ij(t_i−t_j)²
   with c_ij = (e_i,e_j)α_iα_j ≤ 0 (i≠j), r_i = α_i(e_i,α) ≤ 0. Hence (β,α−β) ≤ 0, and = 0 only if all t_i
   equal (connected supp) and ((α,α)=0 or t∈{0,1}). So for β primitive in K, 0<γ<β ⇒ (γ,β−γ) ≤ −1.
2. **K6 substitute without classification**: write α ∈ K as α = mβ, β primitive (β ∈ K). Over F_q:
   non-brick points of Rep_β ⊆ T1 ∪ T2 (T1: nontrivial idempotent endo; T2: nonzero square-zero endo);
   (field case impossible: F_q[t] field of degree d ⇒ d | β_i ∀ i). |T_φ0| ≤ |GL|·|Y_φ0|/|Z(φ0)|
   (free action of centralizer on GL × Y), giving |T1_γ|,|T2_γ| ≤ C q^{R+(γ,β−γ)} ≤ C q^{R−1}.
   So bricks exist for q ≫ 0, #brick isoclasses ≥ (q−1)q^{−q(β)}/2 → ∞.
3. **Tower lemma**: V brick, D ∈ C1(V,V) ∖ im δ (exists: dim Ext¹(V,V) = 1 − q(β) ≥ 1). E_m = V⊗k[t]/t^m with
   arrows V_a⊗1 + D_a⊗t. Then dim Hom(V,E_j) = 1 (non-split), dim End E_m ≤ m, k[t]/t^m ⊆ End ⇒ End E_m =
   k[t]/t^m local, absolutely indecomposable, dim mβ; E_m/(rad End)E_m ≅ V ⇒ distinct V give distinct E_m.
4. **Descent without Hilbert 90 machinery**: Noether–Deuring for indecomposables by the trace trick
   (End local + `exists_isInv_of_sum_eq_id`, split mono + equal dims ⇒ iso); object descent by
   Lang for GL_n over alg. closed Ω of char p (elementary: σ-semilinear bijection has a nonzero fixed vector
   via a q-polynomial root, induct with block-triangular form).
5. **Counting identity** without Möbius: I_α(q) = Σ_{d|α} #(σ_q-orbits of size d on 𝒩_{α/d}), 𝒩_β =
   isoclasses of indecs over Ω = \bar F_p; |Fix σ_q^e| = N_β(q^e); induction on α gives N_α(q) orientation
   independent ⇒ "≥ N indecs of dim α over \bar F_p" orientation independent (all N).
6. Transfer: final statements are first-order sentences; ACF_p completeness + Lefschetz (Mathlib).

## S3 Lean design (2026-12-08)
Files Kac/: `Fields` (Ω := AlgebraicClosure (ZMod p); σ_r = iterateFrobenius p r (RingEquiv via perfectness);
`Fq r : Subfield Ω` = eqLocusField σ_r id; Fintype; card = p^r (separable X^q−X splits); Lemma A: x ∈ Fq r
for some r; Fq r ≤ Fq (r*s)) · `MatRep` (MR k B0 α general field, ofM, base change along ring hom, σ-twist,
σ on RepCl Ω, dec equivariance) · `BaseChange` (Lemma B: coefficient splitting via K-basis of L; trace trick:
F,G over L with GF = id, M indec over K ⇒ split mono over K; ND) · `Lang` (Speiser: Ψ(v)=aσ(v), a over
F_{q^s}: N = s·|GL_m(F_{q^s})| gives Ψ^N = id on F_{q^N}^m; fixed vectors span by Artin
`linearIndependent_monoidHom`; descent Lemma D) · `Restrict` (Lemma E, Moore matrix) · `Orbits` (F1: W indec
over F_q ⇒ dec(W_Ω) = one σ-orbit, mult 1, via F2 + trace trick; F2: orbit of exact period d ⇒ W_O = Res of
F_{q^d}-form, indec by σ-invariance + KS; F3: ND) · `Count` (|Fix_e(β)| = Σ_{d|e} d·I^{(d)}(dβ,q);
I_α = Σ_{d|α} I^{(d)}; induction ⇒ N_α(q) orientation independent; ≥N classes over Ω orientation indep.).

## Log
- 2026-12-08: `Kac/Transfer.lean` BUILT: eqF/homF/prodF/eqMF/indecF/isoF/bodyF/phiF, realize_* lemmas,
  **realize_phiF** (K ⊨ phiF ↔ PhiN K B0 α N, any field), **transfer_sentence** (ACF_isComplete +
  Lefschetz), phiN_of_omega/not_phiN_of_omega, **kac_theorem**, **kac_theorem_rep**. S4 DONE.
- 2026-12-08: harness restart; coordinator committed S6 work (c6c289cb). All modules build. NOW writing
  `Kac/Transfer.lean` per the S4 plan in *Current state* (Formula.iInf/iAlls/iExs, eqF via
  termOfFreeCommRing, realize_phiF, transfer_sentence via ACF_isComplete/Lefschetz, kac_theorem).
- 2026-12-08: S3a `Kac/Fields.lean` BUILT (Ω p, frob p r, Fq p r, card_Fq, exists_mem_Fq(_finset)).
  S3b `Kac/MatRep.lean` BUILT (MR, VM, ofM, IsHomM, homOfM/matOfHom, isIndec_ofM_iff, iso_ofM_iff,
  exists_ofM, MR.map/VM.map, iso_map(') , isIndec_of_map, isIndec_map_aut_iff).
  S3c `Kac/BaseChange.lean` BUILT (functional_*, exists_functional_one, coef/sum_coef/IsHomM.coef,
  expand_map, split_mono_of_ext [trace trick], iso_of_ext [ND], brick_ext, deltaM, not_range_ext).
  NOTE: `λ'` is not an identifier (use `lf`); matrices non-square: use Matrix.sum_mul not Finset.sum_mul.
  S3d `Kac/Lang.lean` BUILT: `lang` (σ_q(h) = g h, Speiser/Artin), `descent` (V ≅ σV ⇒ F_q-form).
  DESIGN CHANGE: Lemma E (Res + Moore matrix) NOT needed: in F2 apply descent to X = ⊕_{j<d} σ^jU (σX ≅ X by
  cyclic permutation). Class-level ops instead: `Kac/ClassOps.lean` = RepCl.add (class ⊕), dec_add,
  msum (block-diagonal matrix sum) ≅ Rep.sum, RepCl.map f (base change of classes via matrix forms) with
  map_mk/map_add/dim/Indec (automorphisms). Then `Kac/Orbits.lean`: T = RepCl.map σ on Ω-classes,
  bc = RepCl.map (Fq.subtype); F2 (descent of Σ T^j c, indecomposable via T-invariant sub-multisets), F1
  (trace trick with K = Fq r ⊆ L = Fq (r s) via Subfield.inclusion algebra), F3 (ND).
- 2026-12-08: `Kac/ClassOps.lean` BUILT (add, dec_add, msum/msumIso, matForm, RepCl.map + map_mk/map_add/
  map_zero/dim_map/indec_of_map/indec_map_aut, ext_dec, dec_of_indec, sumClL, dec_sumClL, eq_sumClL_dec,
  map_sumClL, map_map, dec_map_aut). `Kac/Orbits.lean` part 1 BUILT (twist, bc, twist_bc, twist_iterate,
  twist_injective, exists_twist_iterate_eq, exists_bc_of_twist, per, iterate_eq_self_iff, orbL (+nodup,
  mem, map_twist rotation), stable_sub_orbit, orbL_indec/dim). Part 2 BUILT: F2, eq_of_bc_summand (trace
  trick on classes), F1, F3.
- NOW `Kac/Count.lean`: deg r w = card dec(bc w); Aset B0 r d β = {w indec, dim d•β, deg d};
  Perset B0 r d β = {c indec, dim β, per c = d}; Fixset B0 r β = {c indec, dim β, twist r c = c}.
  card Perset = d·card Aset (fibres of c ↦ w_c are {x ∈ dec(bc w)}); card Fixset(r e) = Σ_{d|e} card Perset;
  R2: card IndCl(F_q, α) = Σ_{d∈D(α)} card Aset r d (α/d); induction ⇒ card Fixset orientation indep.
- 2026-12-07: journal created; Kac/ dir created.
- 2026-12-07: wrote Kac/IndecCount.lean (S2): RepCl (iso classes, Type 1), dimN, RepCl.dim/Indec, DimCl/IndCl,
  decomp/decCl/RepCl.dec/ofMs (KS bijection), MsCl/RestCl/splitEquiv, trF/trG/restEquiv (transfer given
  bijections in smaller dims), ofMat/isoOfGL/glOfIso/ofMat_iso_iff/exists_ofMat/orbitEquiv, card_dimCl,
  kac_indec_orientation. Session was cut before first build; 2026-12-08 resumed: fixed ~20 errors, BUILT.
  Gotchas: RepCl vs `Quotient (isoSetoid ..)` blocks `rw` (use refine/exact up to defeq); `(ofMat M).V i`
  vs `Fin (α i) → F` blocks simp lemmas (use `change`/`exact`); `ext1` on Pi-domain linear maps gives basis
  ext (use `LinearMap.ext fun x => _`).
