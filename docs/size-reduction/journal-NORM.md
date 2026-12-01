- 2026-12-01 start: read brief; surveying SmallCancel/Twist, Tang/MembershipJ, SmallCancel/QuiverJ, TheoremJ
- PARITY FINDING: SC2 layer refl_iff_mutEquivSC2m needs Even m (SCInv mod-2 injectivity of E). m = r+6 ⇒ r even. Collatz r=7, KLR r=9 odd ⇒ need +1 normal (redundant) ⇒ m=14/16 ⇒ N=60/68, not 56/64. Reporting; continuing with N1 (independent).
- coordinator: approved option (a): N3 = Mat 60/68, padding normal TGT (θ(TGT)=(TGT)⁻¹, trivial norm). N1: writing python search for σ-closed window certificates of words in R=<cd,dc> ⊆ J0.
- search: Collatz 6 base words n=162 L=25 found (σ-closed, 12 words); trying shorter in bg (bk4c50uq9). Writing NormRoute/SymCEP.lean (doubled family via Fin.append, subst_mem_iff on 2(k+1) gens).
- SymCEP.lean builds (symm_twist_mem_iff). N2 design: reverse via (C×C)⋊C4, C=J0/<<S'>>, T(x,y)T⁻¹=(σy,x), G↦(c̄,1); forward in V via [L,R]=1. N3: pad normal TGT; span from [],T,G,TGT small matrices. Next: words + msort certificate.
- wrote NormRoute/Words.lean; building
- wrote NormRoute/Cert.lean (msort cert + Collatz family 146/23); timing build
## N1 DONE: NormRoute/SymCEP.lean (symm_twist_mem_iff), Words.lean (XY words in R, iota_cdW, jred), Cert.lean (msortF certificate; winHyp_col / winHyp_klrN : 146/23, σ-closed 12/8 words; KLR = 4 of the Collatz words). Std axioms (scratch-NORM/AxiomsN1.lean). Cert build ~3 min.
- N2 start: NormRoute/NormDefs.lean (κ/tgW, hFn, TLN, iota∘sigma=ψ), NormRev.lean (Ev into (C×C)⋊ℤ), NormFwd.lean (V-centralizer).
- wrote NormRev.lean part 1 (C, σC, ρC, AN, Ev, Ev_κ, Ev_θκ); building
- NormRev part 1 builds. Adding Ev_norm, N_le_ker, norm_rev.
- coordinator: drop TGT padding; N3 targets 56/64 via Tang/InstanceSC2E (refl_iff_mutEquivSC2E with E-injectivity cert). Removing tgtW from TLN; fixing NormRev.
- NormRev builds (norm_rev). Wrote NormFwd.lean (forward + normThm); building
## N2 DONE: NormDefs (TLN without padding: T,G,T⁴G,acd,adc,q_rT; length r+5), NormRev (Ev into (C×C)⋊ℤ; norm_rev), NormFwd (norm_fwd; normThm : IsTrivial rels u ↔ mk (zW ξ u) ∈ NsubJ (TLN rels ξ)). Std axioms (scratch-NORM/AxiomsN2.lean). Next N3 via InstanceSC2E.
- N3 start: reading InstanceSC2E, QuiverJ, brief Update 2
- N3: surveying existing Collatz/KLR J instances
- N3 finding: KLR q-normals ~1e21 letters => E-cert impossible. Idea: general 2-adic corank-2 proof, sigma=(-1)^b on blocks of triangle (I,T,G) (all A>0 => odd K-sum). Testing numerically.
- numerics: tri-sigma E invertible in 300/300 random odd-m trials, v2(det)=2m+2 as predicted. Plan: general theorem OddInj (2-adic corank-2 argument) + N3 instance. Reading ComputJ for computability.
- Writing NormRoute/OddInj.lean: inj_of_corank2 (abstract) + EmatS_tri_inj (sigma on triangle 0,1,2; needs A01,A02,A12>0, m odd)
- inj_of_corank2 builds. Now the sigma-tri instance section.
- OddInj: mod-2 rows done; adding ker2, Qp/q12, final EmatS_tri_inj
- coordinator: N4 after N3 (Stage3 two-row layer, 54/62). Fixing Qp explicit v.
- OddInj builds (std axioms). Wrote QuiverN.lean; building
- CollatzN.lean written; building
- ComputN.lean written; building
- KLRN.lean written; building
## N3 DONE: collatz_quiverN_iff (Mat 56), klrSourceN_undecidable (Mat 64), std axioms (scratch-NORM/AxiomsN3.lean). Files OddInj, QuiverN, CollatzN, ComputN, KLRN. Next N4 (Stage3, 54/62).
- N4 start: reading Stage3 Member2/Instance3
- N4: QuiverN3.lean written (iso, expQ, instance, computability); building
- InstancesN3.lean (54/62) written; building
## N4 DONE: collatz_quiverN3_iff (Mat 54), klrSourceN3_undecidable (Mat 62), std axioms (scratch-NORM/AxiomsN4.lean). Files QuiverN3, InstancesN3.
