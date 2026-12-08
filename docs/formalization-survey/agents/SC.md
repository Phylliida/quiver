# SC journal (sign-coherence of c-vectors, all skew-symmetric B)

## Goal
Sign-coherence of c-vectors for every skew-symmetric exchange matrix in Lean (DWZ II Thm 1.7 / GHKK),
for library c-vectors (`seedOf B0 ks`, `.cvec`, NZ.lean); consequences: F-poly constant term 1 (FZ IV 5.4/5.5),
g-vectors wrt arbitrary seeds + FZ IV 7.12 (discharge `SCBoth` in FK/Main.lean), NZ duality G^T = C^{-1}.
Phase 1: blueprint docs/formalization-survey/sc/BLUEPRINT.md; message main with route + size. Phase 2: formalize.

## Current state
2026-12-07: started. Created lean/QuiverMutation/SignCoh/ and docs/formalization-survey/sc/.

## Plan
1. Survey library: NZ.lean, cvec_signCoherent, FK/Main.lean (SCBoth), Laurent/FPoly.lean, GMat.lean, QP/, SignCoherence/.
2. Read DWZ II (docs/papers/dwz-0904.0676), GHKK (download), alternatives.
3. Blueprint.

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
