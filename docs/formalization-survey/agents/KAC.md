# KAC journal (continues GAB part 3)

## Goal
Kac's theorem (a)+(b) over every algebraically closed field, unconditional, standard axioms
(KAC-BLUEPRINT.md §5 route S2–S6). Part (c) NOT to start. Lean dir `lean/QuiverMutation/Kac/`
(imports `Gabriel/` read-only). Paper proof of new math: `docs/formalization-survey/gab/KAC-PROOF.md`.
Status paragraph to `main` after each of S2…S6.

## Current state
- 2026-12-07: started. Read COMMON, blueprint, GAB journal, PLAN.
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
