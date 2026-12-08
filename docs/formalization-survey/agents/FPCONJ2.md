# FPCONJ2 journal (continues FPCONJ)

## Goal
Lean, standard axioms, unconditional (dir `lean/QuiverMutation/FPSTConj2/`, imports `FPSTConj/` read-only;
docs/scripts in `docs/formalization-survey/fpst-conj2/`):
1. braid-move lemma for fence quivers (sigma_i sigma_{i+1} sigma_i -> sigma_{i+1} sigma_i sigma_{i+1}: one mutation at
   face p+2 + relabel by tsw p), Markov move (FPST Def 13.1 (iii) is part of positive isotopy -> needed for Cor 13.12).
2. FPST Cor 13.12 (scannable divides with positive-isotopic braids have mutation equivalent quivers).
3. K(b): alt b 0 b ~ alt b 1 b in the positive braid monoid, all b (explicit chain, no general Matsumoto).
4. wiring(a,b;c) scan divide (check vs polylines), wiring ~ Liss(a,b;c+1) for b | a; the seven pairs.
5. Lemma M if useful (low priority).

## Current state (2026-12-08)
- ALL GOALS 1-4 DONE in Lean: `lake build QuiverMutation.FPSTConj2.CheckAxioms` OK, 14 headline theorems std axioms:
  BrW.fq_braid, qequiv_braid, qequiv_braid_list (Braid.lean); braidEq_of_perm, qequiv_of_braidEq (BraidMonoid);
  alt_braidEq, grid_stair (Delta = K(b)); qequiv_deleteU, qequiv_of_posIso, scannable_posIso (PosIso = Markov +
  FPST Cor 13.12); wiring_beta_qequiv, wiring_qequiv, qh_qequiv, qh_seven (Wiring).
- Encoding check: docs/formalization-survey/fpst-conj2/scripts/check_wiring.py: wiring+liss scan words vs polylines,
  140/140 (a<=8, b<=6, logs/check_wiring.log) and 176/176 (a<=12, b<=5, logs/check_wiring_12_5.log); matches are up
  to isomorphism respecting node/region colours, possibly up to global reversal (FPST colour convention).
- Lemma M: not formalized (subsumed by liss_qequiv for mutation equivalence; would need a scanQuiver reflection
  lemma for the isomorphism version).

## Plan (proof designs)
### Braid.lean (fq_braid)
Setup BrW w w' p i j: w = (s_i, s_j, s_i) at p,p+1,p+2; w' = (s_j, s_i, s_j); equal elsewhere; i != j (symmetric:
BrW.symm). Faces: right ends pi = tsw p, left ends lam = tsw (p+1): prv w' (tsw p e) = tsw (p+1) (prv w e) for faces
e != p+2; prv w' (p+2) = p. HasPrev transfer (one direction + symm).
K column (general for window s_j s_k s_j, |j-k|=1): fq u x (p+2) = [x=p] + [prv x=p+1] - [x=p+1] - [prv x=p+2].
I x = [x = p or prv x = p+1], J x = [x = p+1 or prv x = p+2]; colK = I - J.
Generic (e,f != p+2): fq w' (pi e)(pi f) = fq w e f + (I e J f - J e I f). Classes of a face x != p+2:
x=p (prv<p), x=p+1 (prv<p), prv=p+1 (x>p+2), prv=p+2 (x>p+2), other (x, prv x not in window).
Non-special pairs: fqLoc_congr (order type unchanged). Special pairs (a,b),(e_b,e_c),(a,e_c),(e_b,b) (+transposes):
direct (+1 each). Then pos_arith (Square.lean) with s=1 gives the gmutate formula.
### BraidMonoid.lean
BRel (comm |i-j|>=2, braid i,i+1,i -> i+1,i,i+1, with contexts), BEq = EqvGen BRel; congruence; block commutation;
general tool beq_of_perm: u ~ v, v.Pairwise r, u.Pairwise (not far -> r), r asymmetric => BEq (map l u) (map l v).
qequiv_of_beq. PosIso (FPST Def 13.1): EqvGen of {BRel, cyclic shift, Markov (k, u++v) -> (k+1, u++[k]++v)}.
Markov on quivers: deleting a letter unique at its level (copy of Delete.lean with weaker hypothesis).
### Delta.lean (K(b))
cells (t,l), grid n p m = column order of black cells (l in [1,n], l = p+t mod 2, t<m); n = b-1 gens, m = n+1.
k0 = n or n+1 (k0 = p mod 2). Step1 (commutation tool): grid ~ Below(t+l<k0) ++ diag (t+l=k0) ++ Above.
diag letters = dseg 1 n = [n..1]. Push: dseg 1 n ++ L ~ L.map(-1) ++ dseg 1 n (letters of L in [2,n]).
Step3: Below ++ Above.map (t-1,l-1) ~ grid (n-1) p n (commutation tool). => Z_{n+1}(p) ~ Z_n(p) ++ [n..1];
induction => Z_b(p) ~ stair, independent of p.
### Wiring.lean
wiring a b c = <[], alt b (c+1) a, []>; beta ~ alt b (c+1) a ++ alt b (c+a) a (revBlocks); b|a: K(b) m times
-> alt b (c+1) (2a) ~ beta(liss a b (c+1)).

## Log
- 2026-12-08: journal created; dirs FPSTConj2/, fpst-conj2/{scripts,logs}.
- Braid.lean compiles (lake env lean): BrW setup, hasPrev/prv transfer, fq_colK (general window), cls (5 face
  kinds), fq_nonspecial (fqLoc_congr, 25 cases omega), special1-4, fq_gen, fq_braid (= gmutate formula at p+2
  after relabel tsw p), qequiv_braid (function level). LESSONS: simp (disch := omega) only [if_pos, if_neg] needs
  true_and/true_or/ite_true in the set when conditions partially reduce to True; horL eval: by_cases WhiteL; simp only
  [horL, hW] then simp [WhiteL]. NEXT: list version, BraidMonoid.lean.
- Braid.lean qequiv_braid_list DONE (lake build OK). BraidMonoid.lean DONE: Far, BRel, BraidEq (EqvGen; name BEq
  clashes with core), ctx/append/cons, comm_letter/comm_block, braidEq_of_perm (commutation criterion),
  qequiv_of_braidEq. LESSON: simp only cannot rewrite inside FQ (dependent instance args) -> use
  (qequiv_of_eq (by simp [σL])).trans ...
- Delta.lean DONE (lake env lean OK): dseg, push_one/push, grid/mem_grid/grid_map/grid_pairwise, below/above/diag/sh,
  step1 (RegLt key), step3 (ColLt), grid_step, stair, grid_stair, **alt_braidEq b q q'** (K(b), all b).
  NEXT: Wiring.lean; then PosIso/Markov/Cor 13.12; polyline check script.
- Wiring.lean, PosIso.lean DONE; CheckAxioms.lean built, all std axioms.
- check_wiring 12x5: 176/176 matched.

## Proposed edits to fpst-conj/PROOF.md (FPCONJ's file; for the coordinator)
- §0 item 4: Lean now covers (ii) too: `FPSTConj.wiring_qequiv` (b | a, all a >= 1, b, c), `qh_qequiv` (all Lissajous
  + wiring divides of x^a+y^b pairwise QEquiv), `qh_seven` (the seven pairs).
- §2 Lemma 2.3: (d) braid move: `BrW.fq_braid` (= mutation at the face p+2 after relabelling right ends by (p p+1)),
  `qequiv_braid`, `qequiv_braid_list` (FPSTConj2/Braid.lean); (e) Markov: `qequiv_deleteU` (deleting a letter
  that is alone at its level; FPSTConj2/PosIso.lean). Delete "not formalized".
- §3.2 Lemma 3.3: Lean `alt_braidEq b q q'` (FPSTConj2/Delta.lean) with an explicit chain (no Matsumoto):
  alt(n+1,p,n+1) = alt(n,p,n) . s_n...s_1 by commutations (cells below/above the full antidiagonal t+l=k0) and
  s_n...s_1 . s_l = s_{l-1} . s_n...s_1 (two commutation blocks + one braid move); induction gives the staircase
  word for both parities.
- §3.3: FPST Cor 13.12 in Lean: `scannable_posIso` (PosIso = EqvGen of braid relations, cyclic shifts, positive
  Markov moves, FPST Def 13.1). §3.3': part (ii) formalized (`wiring_qequiv`); wiring scan word checked against
  polylines (fpst-conj2/scripts/check_wiring.py, 176/176 for a<=12, b<=5).
- §5 table: add FPSTConj2/{Braid, BraidMonoid, Delta, PosIso, Wiring, CheckAxioms}.lean.
