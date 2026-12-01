- 2026-12-01 start: read brief; surveying SmallCancel/Twist, Tang/MembershipJ, SmallCancel/QuiverJ, TheoremJ
- PARITY FINDING: SC2 layer refl_iff_mutEquivSC2m needs Even m (SCInv mod-2 injectivity of E). m = r+6 ⇒ r even. Collatz r=7, KLR r=9 odd ⇒ need +1 normal (redundant) ⇒ m=14/16 ⇒ N=60/68, not 56/64. Reporting; continuing with N1 (independent).
- coordinator: approved option (a): N3 = Mat 60/68, padding normal TGT (θ(TGT)=(TGT)⁻¹, trivial norm). N1: writing python search for σ-closed window certificates of words in R=<cd,dc> ⊆ J0.
- search: Collatz 6 base words n=162 L=25 found (σ-closed, 12 words); trying shorter in bg (bk4c50uq9). Writing NormRoute/SymCEP.lean (doubled family via Fin.append, subst_mem_iff on 2(k+1) gens).
- SymCEP.lean builds (symm_twist_mem_iff). N2 design: reverse via (C×C)⋊C4, C=J0/<<S'>>, T(x,y)T⁻¹=(σy,x), G↦(c̄,1); forward in V via [L,R]=1. N3: pad normal TGT; span from [],T,G,TGT small matrices. Next: words + msort certificate.
- wrote NormRoute/Words.lean; building
- wrote NormRoute/Cert.lean (msort cert + Collatz family 146/23); timing build
## N1 DONE: NormRoute/SymCEP.lean (symm_twist_mem_iff), Words.lean (XY words in R, iota_cdW, jred), Cert.lean (msortF certificate; winHyp_col / winHyp_klrN : 146/23, σ-closed 12/8 words; KLR = 4 of the Collatz words). Std axioms (scratch-NORM/AxiomsN1.lean). Cert build ~3 min.
