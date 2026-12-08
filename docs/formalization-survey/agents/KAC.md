# KAC journal (continues GAB part 3)

## Goal
Kac's theorem (a)+(b) over every algebraically closed field, unconditional, standard axioms
(KAC-BLUEPRINT.md §5 route S2–S6). Part (c) NOT to start. Lean dir `lean/QuiverMutation/Kac/`
(imports `Gabriel/` read-only). Paper proof of new math: `docs/formalization-survey/gab/KAC-PROOF.md`.
Status paragraph to `main` after each of S2…S6.

## Current state
- 2026-12-07: started. Read COMMON, blueprint, GAB journal, PLAN.
- 2026-12-08: **S2 DONE**: `Kac/IndecCount.lean` (namespace `QuiverMutation.KacThm` — coordinator renamed it;
  use KacThm in all files) `kac_indec_orientation` standard axioms; `Kac/CheckAxioms.lean`.
  Build: `lake build QuiverMutation.Kac.CheckAxioms`. NEXT: write gab/KAC-PROOF.md (S3–S6 math), then S3.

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

## Log
- 2026-12-07: journal created; Kac/ dir created.
- 2026-12-07: wrote Kac/IndecCount.lean (S2): RepCl (iso classes, Type 1), dimN, RepCl.dim/Indec, DimCl/IndCl,
  decomp/decCl/RepCl.dec/ofMs (KS bijection), MsCl/RestCl/splitEquiv, trF/trG/restEquiv (transfer given
  bijections in smaller dims), ofMat/isoOfGL/glOfIso/ofMat_iso_iff/exists_ofMat/orbitEquiv, card_dimCl,
  kac_indec_orientation. Session was cut before first build; 2026-12-08 resumed: fixed ~20 errors, BUILT.
  Gotchas: RepCl vs `Quotient (isoSetoid ..)` blocks `rw` (use refine/exact up to defeq); `(ofMat M).V i`
  vs `Fin (α i) → F` blocks simp lemmas (use `change`/`exact`); `ext1` on Pi-domain linear maps gives basis
  ext (use `LinearMap.ext fun x => _`).
