# TRANSLISS journal

## Goal
(1) Lean `PosIso` for the transposed-torus strand reduction (astraprover, `docs/prover-prompts-2026-12-08/
P2-TRANSPOSED-TORUS.md`): for a ≥ b ≥ 1, (a, F_a^b) ~ (b, D_b^a) etc., all Coxeter forms incl. bipartite.
(2) transposed Lissajous divides `liss b a c` (a strands) ~ `liss a b c'` via `scannable_posIso`; script check of
encoding vs polyline (FPST Def 16.1). (3) extend `qh_qequiv`. (4) (6,4)/(8,4) figure scans if encodable.
Dir: `lean/QuiverMutation/TransLiss/`. Restarted 2026-12-08 (previous session wrote nothing).

## Current state
- Read COMMON.md, P2 file, PosIso/BraidMonoid/Delta/Wiring/Lissajous/Scan decls.
- DONE `TransLiss/Strand.lean` (builds, axioms clean): BraidEq.reverse/map_add, aseg, wpow, apush (shift identity),
  ident1 (identity (1)), PosIso.{refl,symm,trans,of_braidEq,rotate,markov}, reduce, fd_pow (F^p=D^p),
  torus_posIso (a, F_a^b)~(b, D_b^a), CoxEq + coxEq_of_perm (any perm of 1..n ~ F), torus_posIso_perm (all a,b≥1,
  any Coxeter words x,y), torus_transpose.
- DONE `TransLiss/Lissajous.lean` (builds, axioms clean): liss_braidWord_braidEq, alt_two_mul_wpow, bip_perm,
  transLiss a b c := liss b a c, liss_braidWord_posIso, liss_transpose_qequiv (all a,b≥1, all c,c'),
  transLiss_qequiv, QHDivideSym a b := QHDivide a b ∨ QHDivide b a, qhSym_qequiv.
- DONE script `docs/formalization-survey/transliss/scripts/check_transliss.py`: transLiss a b c matches transposed
  polyline lissajous(a,b,c) (same colouring, up to reversal) 96/96 (a≤9,b≤7); log in transliss/logs/.
- Figures (FPST tex fpst14.tex): (6,4) D1,D2 of fig:divides-quasihom = liss 6 4 1, liss 6 4 0; D3 non-scannable
  (cclosing); fig:transforming-into-scannable bottom row scans B1=⟨[],13121322,[1,3]⟩, B2=⟨[],13212322,[1,3]⟩,
  D=⟨[],13213232,[1,3]⟩ (FPST β(D) given explicitly). (8,4) fig:link-equivalent: left ⟨[],132132213213,[]⟩,
  right = liss 8 4 1. Box semantics: sss13 = σ1σ3 column, opening at y=±10 = caps at levels 1,3, at y=0 level 2.
- BFS chains (scripts/braid_chain.py, positions for Lean `mvs` checker):
  D→alt 4 1 12: [9,7,6,13,14,12,14,15,13,15]; D→FPST word: [13,16];
  B1→alt 4 1 12: [2,4,13,11,9,7,6,13,14,12,14,15,13,15]; B2: [4,11,9,7,6,13,14,12,14,15,13,15];
  84L→alt 4 1 16: [7,8,6,8,9,7,6,12,15,19,20,18,20,21,19,21].
- DONE `TransLiss/Figures.lean` (builds, axioms clean): mv/mvs Artin-move checker (mv_braidEq, braidEq_of_mvs),
  fig64B1/B2/D, fig84L, fig84R (= liss 8 4 1, fig84R_eq), fig64_D1_D2 (= liss 6 4 1/0), fig64D_braidWord_fpst,
  fig64_qequiv, fig84L_qequiv, fig84_qequiv, FigScan, QHDivideExt, qhExt_qequiv.
- DONE `scripts/check_figures.py`: drawn quivers of the (8,4) figure (transcribed from \vector commands) are
  isomorphic to the scan quivers of fig84L and liss 8 4 1; fig64 scans have 15 = μ vertices. Log in logs/.
- COMPLETE (2026-12-08): all four goals done; no warnings in TransLiss/; renamed reduce→strand_reduce,
  mv/mvs→artinMv/artinMvs. Build: `lake build QuiverMutation.TransLiss.Figures QuiverMutation.TransLiss.CheckAxioms`.

## Plan
- (done) Strand.lean, Lissajous.lean, Figures.lean, CheckAxioms.lean; scripts check_transliss.py,
  check_figures.py, braid_chain.py in docs/formalization-survey/transliss/scripts (logs in ../logs).

## Log
- 2026-12-08: restart; journal created.
- Strand.lean done. Coxeter lemma proof: G(j): p letters > j, w perm of 1..j ⇒ p++w ≈ p++F; split w=u++[j]++v,
  commute u before p, rotate u to the end, absorb j into p.
- Next: TransLiss/Lissajous.lean: braidWord (liss a b c) BraidEq wpow (P c b ++ P (c+1) b) a; perm of dseg;
  liss_transpose_qequiv: Q(liss a b c) ~ Q(liss b a c') all a,b≥1. Then QH extension, script check, figures.
