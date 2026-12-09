# SC3 journal (skew-symmetrizable MI + sign-coherence)

## Goal
(1) Theorem MI (cone lemma, mutation invariance, wall transport) for skew-symmetrizable seeds in Lean
(Ψ_s[e_k] = exp((1/d_k) dilog)), following P3-RESPONSE.md. (2) facet induction + cluster side ⇒ sign-coherence of
c-vectors for every skew-symmetrizable B0 (explicit symmetrizer hypothesis). (3) Nakanishi III Cor 6.21 corollary.
(4) optional FZ IV Conj 5.5 for skew-symmetric B0.
Lean dir: lean/QuiverMutation/SignCohSym/ (import SignCoh/ read-only).

## HANDOFF
- Design: in copies, `B` = exchange matrix, `d` = symmetrizer, group matrix = `Om d B` (Sym.lean); generic
  SignCoh lemmas reused (open QuiverMutation.SignCoh); renamed objects get suffix S (csdS, PsiS, WzS, AsS, AbS).
  For group-only files (MIFin) `B` is the group matrix itself and `d` only the dilog weights.
- DONE (build): Sym.lean (Om, IsSymz, Om_mutate, Om_mutate_Fmat, IsSymz.mutate/neg/mutateSeq), CSD.lean (dH, csdS,
  PsiS, WzS, WzS_eq_PsiS, U_PsiS(_nat/_inv), PsiS_inv), MIFin.lean (AsS/AbS, C1, C2), MIFin2.lean (C3 cone lemma:
  logG_AsS_supp/logG_AbS_supp, AsS_mem_coneP/AbS_mem_coneM; hyps hB : IsSkew (Om d B), hd : d > 0). Generators: /tmp/sc3/mifin*.py
- MIU.lean builds (generator /tmp/sc3/miu.py): relMutS, class_equivS, mi_uniqueS, rho_AsS (MI (ii)).
- MIW.lean builds (generator /tmp/sc3/miw.py + hand-added logW_transport_negS/posS = MI (iii) log form).
  **MI (i)-(iii) for skew-symmetrizable seeds DONE.**
- Cluster.lean builds: SCleS, exchange_ofS, dint, hrowS, leftE_stepS, dualII_append_ofS, nz_len_ofS, dualI_succS.
- Facet.lean builds (generator /tmp/sc3/facet.py): **rootSC_of_isSymz (hd : d > 0) (hsym : d_i b_ij = -d_j b_ji) :
  RootSC B0**, cvec_signCoherent_of_isSymz. CheckAxioms.lean: all headline theorems propext/choice/Quot.sound.
- NEXT: (3) Nakanishi III Cor 6.21 statement (admissible region) as cone-lemma consequence; (4) FZ IV Conj 5.5.
- Build helper: /tmp/sc3/build.sh <File> (recreate: lake build QuiverMutation.SignCohSym.<File> | grep errors).

## Current state

## Plan
Cluster side (skew-symmetrizable): NZ (1.12) C·oppC = 1 and (1.16) left-end step have the same form (NZ Thm 1.2/Prop 1.4).
Only FK.leftE_step uses skew-specific hGC (GᵀC=1), hGB, and only to get hrowB: if col ℓ of C = s e_k then
row ℓ of B_t = s·(row k of R C). Skew-symmetrizable replacement: (a) D B_t = Cᵀ (D R) C (induction, Om_mutate);
(b) DInt: d_j | d_i C_ij for every C-matrix (induction, no SC needed) applied to C and to oppC (root -B_t, same d),
with C·oppC = 1 ⇒ d_k = d_ℓ; then row ℓ of (a). Facet: D-formulation z_i(v) = Σ_{j≠i} γ_j (oppC v)_j unchanged.

## Log
- 2026-12-08: read COMMON, P3 prompt+response, sc/MI.md, SC journal; coordinator: P3-PROOF.md is primary source (read).
- Sym.lean, CSD.lean, MIFin.lean build. MIFin2, MIU, MIW, Cluster, Facet build; axioms clean (goals 1, 2 done).
