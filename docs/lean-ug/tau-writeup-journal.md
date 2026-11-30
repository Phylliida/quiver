# tau-shift writeup journal

Task: write writeup/readable-tau-shift.tex, a self-contained proof of Lemma lem:tau
of writeup/readable-decidability.tex, citing only ST (Thm 1.4, 1.1/7.2), NZ (published),
Kac, Ringel, and the paper's own earlier results.

## 2026-11-29
- Read readable-decidability.tex (352 lines). lem:tau at line 230; appendix A outline at 299.
- Next: read BLUEPRINT.md §3, then Lean sources (LeftEnd, PrefixRoot, Comb/*, TauShift, SelectExists, SeedOrder).
- Read BLUEPRINT §0-3. Plan structure: (F1) dual signs via Neumann series in noncrossing order + Weyl lemma
  (Phi^{-1} makes only injective classes negative); (F2) left-end formula at sources, source round => d-vectors
  transform by tauD (Phi except -P_i -> P_i); (F3) transjective/regular, stabilization, signs of l+.
- Next: read Lean files to fix exact statements (LeftEnd, PrefixRoot, Comb/*, TauShift, SelectExists, SeedOrder).
- Decisions so far: define d-vectors directly as chi0-dual basis (D^T U0 C = 1), G := U0^T D = C^{-T};
  prove C' = C F and B^t = C^T B0 C directly from sign-coherence (NZ Prop 1.3 / §2 identities, 3 lines) -> NZ not needed.
  NZ Prop 1.4 (left-end) needs sign-coherence at ALL roots (DWZ) -> must reprove at a source as in LeftEnd.lean.
  Noncrossing order: cite ST Thm 1.1 (noncrossing exceptional sequence; Ext^*(X_j,X_i)=0 j>i) + derive positives-first
  from noncrossing condition (X_a=M[-1], X_b=N: Hom(M,N)=Ext^1(M,N)=0, orthogonal, swap).
- For lambda_+ version use forward source rounds srcRound^m ++ ks (d -> tauD d ~ Phi d); C_m = Phi^m C' eventually.
- Next: read Comb/TauShift, SelectExists, PerronSign, ChainSign, RerootA to see transjective facts needed.
- Read Comb/TauShift, SelectExists. Wildness enters via TclassSep (p>0 on transjective => Phi^aP_i != -Phi^bP_j),
  giving signs of Phi^m P_i, injectivity, tcls dynamics. Final step needs l+(x) != 0 on real roots: Lean pq_ne_zero
  uses axis_chamber (hyp: u generic wrt transjective only). Paper thm:slice needs u generic for all real roots ->
  needs rem:pq (sketchy). Plan: use thm:slice + rem:pq, FLAG in report.
- Found: l+(y+) > 0 follows from arrow inequality: l+(y+) = (a^T N c - c^T N a)/(1+rho) = sum_{k->l} b a_k a_l (th_l-th_k)/(1+rho).
- Next: RerootA + dual_at_prefix (F2 induction).
- Worked out full proof plan (simplified vs Lean):
  * Lemma 1: C'=CF, F^2=1, mu_k(B)=F^T B F => B^t=C^T B0 C (any root with sign-coherent c-vectors). NZ not needed.
  * ST Thm 1.1 => noncrossing order (NC1 chi0(w_b,w_a)=0 a<b; NC2 positives first via noncrossing swap).
  * d-vectors real roots: d'_a = s_{w_n}...s_{w_{a+1}} w_a.  Weyl lemma (gamma) only for Phi^{-1}.
  * F1 (alpha,beta,*,**,row at source).  Left-end at a source (tree-vertex induction, cases A/B).
  * Source round: R_j flips, D(r_j)=(-I_1..-I_j,P_{j+1}..P_n), Gamma_n=Phi (identity I_m=e_m+sum_{c<m}b_cm I_c etc.)
  * F2: dual of Gamma_j C^{(j)}_t is lambda_j(d(t)); step: eps=-1 trivial, eps=+1: d''=d'+(d')_k (I_k-P_k).
  * Stabilization SIMPLER than Lean: tauD-orbit hits {-P_i} at most once since Phi^k P_i != -P_i' (p>0). No tcls/regular needed.
  * l+(y+)>0 from arrow inequality; p!=0 on real roots from thm:slice(a)+Kac+generic u (rem:pq).
- Next: numeric sanity check of conventions in scratchpad python.
- Numeric sanity (scratchpad check_tau.py, check_sign.py): source round returns B0 with Gamma_n=Phi; D(r_j) formula;
  F1(*); TS+ d(varpi++ks)=tauD(d(ks)); left-end with E(-1)=J_k+B^{k.}; after >=1 forward round c-vector signs = sgn l+.
  All pass on 3 examples. Conventions confirmed.
- NZ numbering (arXiv): Thm 1.2 (G^T C = I), Prop 1.3 (C'=CF), Prop 1.4 (left end, needs sign-coherence at all roots),
  Remark 2.1 / (2.9) (B_t = C^T B C). ST arXiv: Thm 1.1 (noncrossing exc. seq.), Thm 1.4 (characterize), Thm 7.2.
- Now writing writeup/readable-tau-shift.tex.
- Wrote first full draft of writeup/readable-tau-shift.tex. Next: compile in scratch copy (input before \appendix).
- IMPORTANT: user has updated readable-decidability.tex in parallel (now 444 lines): Theorem NZ = ST Thms 1.1/7.2
  (noncrossing exc. seq., seed order sigma_t), Lemma transport (a) L^T U0 L = U(B^t,sigma), (b) StOk for actual signs;
  Lemma perron (a,b,c incl. I_k identities); thm:slice now has hyp u != t_{j,i} and (b) phi_u != 0 on all real roots
  (rem:pq removed); lem:tau (ii) now "proved in Section sec:tau"; paper already has \IfFileExists{readable-tau-shift.tex}.
  -> Revising my file: use sigma_t + Lemma transport (positive-first reorder lemma), cite Lemma perron, thm:slice; drop (C2) ST 1.1 direct cite.
- Compressed draft (target <=5 pages). Recompiling.
- proofread pass 1 fixes applied (sign-coherence mention, case A, drop unused eigen-eq, -P_m in -Delta+)
- Numeric check of P(j) (dual basis of Gamma_j C^{(j)}_t = lambda_j(d^t)) for all j: pass (scratchpad check_Pj.py).
- Final: section compiles inside current paper (via its \IfFileExists), no errors/undefined refs, no overfull boxes
  from this file. Length: bottom of p.8 to top of p.14 (~5.3 pp incl. ~0.3 p Lean remark).
- Concerns for report: NZ/ST theorem numbers checked against arXiv sources (NZ 1101.3736, ST 1203.0277), not the
  published versions; paper's Dependencies paragraph still says the tau-shift uses NZ c/g duality (it no longer does);
  relabelling-equivariance used informally (one sentence) for roots R_j.
- Committing writeup/readable-tau-shift.tex and this journal.
