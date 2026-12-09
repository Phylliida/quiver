# SC3 journal (skew-symmetrizable MI + sign-coherence)

## Goal
(1) Theorem MI (cone lemma, mutation invariance, wall transport) for skew-symmetrizable seeds in Lean
(Ψ_s[e_k] = exp((1/d_k) dilog)), following P3-RESPONSE.md. (2) facet induction + cluster side ⇒ sign-coherence of
c-vectors for every skew-symmetrizable B0 (explicit symmetrizer hypothesis). (3) Nakanishi III Cor 6.21 corollary.
(4) optional FZ IV Conj 5.5 for skew-symmetric B0.
Lean dir: lean/QuiverMutation/SignCohSym/ (import SignCoh/ read-only).

## HANDOFF
- **ALL FOUR GOALS DONE (2026-12-08)**, build `lake build QuiverMutation.SignCohSym.CheckAxioms` succeeds; every headline
  theorem has axioms [propext, Classical.choice, Quot.sound]; no sorry; no upstream edits.
- Design: in copies `B` = exchange matrix, `d` = symmetrizer, group matrix `Om d B` (Sym.lean); hypotheses
  `hB : IsSkew (Om d B)` + `hd : ∀ i, 0 < d i` (⇔ `IsSymz d B`); renamed objects with suffix S (csdS, PsiS, WzS, AsS,
  AbS, relMutS, RpS, ...). Group-only file MIFin: `B` = group matrix. Generic SignCoh lemmas reused (no duplicates).
  Generated copies came from /tmp/sc3/{mifin,mifin2,miu,miw,facet}.py (transient; the .lean files are the artifacts).
- Files (lean/QuiverMutation/SignCohSym/): Sym 119, CSD 212, MIFin 142, MIFin2 240, MIU 395, MIW 146, Cluster 208,
  Facet 166, Admissible 91, FMax 329, CheckAxioms 19 (total 2067).

## Current state
Headlines: logG_AsS_supp/logG_AbS_supp (MI (i), MIFin2), mi_uniqueS/rho_AsS (MI (ii), MIU), logW_transport_negS/posS
+ W_transport_negS/posS (MI (iii), MIW), rootSC_of_isSymz/cvec_signCoherent_of_isSymz (Facet), admissible_region
(Nakanishi III Cor 6.21, Admissible), recip (FZ IV Prop 5.3, skew B0) + Fpoly_max_monomial(') (FZ IV Conj 5.5, skew B0).

## Plan
Cluster side (skew-symmetrizable): NZ (1.12) C·oppC = 1 and (1.16) left-end step have the same form (NZ Thm 1.2/Prop 1.4).
Only FK.leftE_step uses skew-specific hGC (GᵀC=1), hGB, and only to get hrowB: if col ℓ of C = s e_k then
row ℓ of B_t = s·(row k of R C). Skew-symmetrizable replacement: (a) D B_t = Cᵀ (D R) C (induction, Om_mutate);
(b) DInt: d_j | d_i C_ij for every C-matrix (induction, no SC needed) applied to C and to oppC (root -B_t, same d),
with C·oppC = 1 ⇒ d_k = d_ℓ; then row ℓ of (a). Facet: D-formulation z_i(v) = Σ_{j≠i} γ_j (oppC v)_j unchanged.

Goal 4 plan (FZ IV Conj 5.5, skew B0): reciprocity F^B_{l;t}(y) = y^{h_l} F^{-B}_{l;t}(y^{-1}) by induction along ks,
jointly with (b) C^{-B}_t = C^B_t + H_t B_t (H = columns h_i). Step at k (b = B_t, u = Σ_i [b_ik]_+ h_i,
v = Σ_i [-b_ik]_+ h_i, x = c'_k = c_k + u - v): h'_k := -h_k + [x]_+ + v + [-c_k]_+; F-step uses sign-coherence of c_k
(B pattern) and cancels F^B_{k;t} ≠ 0; (b)-step is a pure pos-identity (checked by cases b_kj ≥ 0 / ≤ 0). Then Conj 5.5
from Conj 5.4 for -B0 (Fpoly_constantCoeff): monomials of F^B are y^{h-m}, m ∈ supp F^{-B}, constant term 1 ⇒ y^h coeff 1.
Laurent ring: AddMonoidAlgebra ℤ (Fin n →₀ ℤ) or coefficient-level Rev relation.

## Log
- 2026-12-08: read COMMON, P3 prompt+response, sc/MI.md, SC journal; coordinator: P3-PROOF.md is primary source (read).
- Sym.lean, CSD.lean, MIFin.lean build. MIFin2, MIU, MIW, Cluster, Facet build; axioms clean (goals 1, 2 done).
- Admissible.lean, FMax.lean build; CheckAxioms clean. Note: the F-step of recip needs NO sign-coherence
  ([c]_+ - [-c]_+ = c componentwise); sign-coherence enters only through Conj 5.4 for -B0. Final report sent.
