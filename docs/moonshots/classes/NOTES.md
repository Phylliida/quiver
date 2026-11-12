# Moonshot "classes": transport between candidate orders, one descent, polynomial selection
Started 2026-11-11 (late). Folder: docs/moonshots/classes; code in code/.

## Plan
(a) transport formula in vertex coordinates; test the hypothesis "vertex x of class lambda <-> +-c^{k(x)} e_x".
(b) one descent for all classes (Prop descent at any lambda in Lambda(B) if some class is a seed order).
(c) selection as a constraint problem on Pretzel potentials.
(d) prototype onedesc.py vs Cor 7.4 (tools/cmp_cls.decide_tp).

## Derivations so far (thinking, to verify numerically)
- Vertex coords: chi_O(e_x,e_y) = delta - [x<_O y] b_xy depends only on the acyclic orientation O = class of lambda.
  Wiggles = identity in vertex coords.
- Rotation / source->sink flip at x (x a source of O, O' = flipped): T_x = I + e_x b_x (row x of B), i.e.
  T_x(v) = v + (e_x^T B v) e_x: symplectic transvection for B, independent of O. Claim: T_x^T chi_O T_x = chi_O'.
  FN Prop 4.4 (cyclic shift congruence G = c(I+B_1^T)) is exactly this in position coordinates.
- Composite along flip sequence x_1..x_r: T = T_{x1}...T_{xr} = s_{x1}...s_{xr} D, D = diag((-1)^{k(x)}), s = simple
  reflections of chi_O. Full round (topological order): T = -c_O. So c_O = -prod_x (I + e_x b_x) (top. order).
- Hypothesis T_k e_x = +-c^{k(x)} e_x: true for n=2, expected FALSE for n>=3 (1 rotation: s_1 e_n vs c e_n).
- In an obtuse chamber Gamma (any order!), every real root W.e is sign-coherent in Gamma coords (Kac-Moody), so
  Certify reduces to: StOk(O_mu, eps) where eps = signs of roots c^m T_mu e_x; StOk(O,eps) <=> O = O_G (cut form,
  G = {eps=+}).

## Results log
- [COMPUTED] code/test_transport.py: Lambda(B)/~ = Pretzel flip class of find_lambda(B) (BFS by source/sink flips)
  in all 115 tested quivers (n=3..6 random, Ex 7.7, triangle+tails); T^T X_O0 T = X_O; T = g D; c = -prod T_x.
  Helix hypothesis (basis (+-c^{i_x} e_x) with Gram X_O, |i|<=3, <=2 for n=6): for n>=5 only the base class;
  n=3: 42/90 classes, n=4: 31/140. => hypothesis FALSE in general (need rigorous small example for report).
- Next: onedesc.py prototype (descent+walk at one order, transported certificate tests for all classes with
  windows computed from od0's Gelfand constants for transported vectors).
- [COMPUTED] onedesc v1 (descent at lam0 only): selftest/disc/r4b2/r4b3: 0 disagreements; r4b2 1.6 s vs 6.2 s (Cor 7.4),
  r4b3 0.6 vs 1.5 s.  r5 (cases_r5): all agree; c9 (-2,1,0,-1,1,2,-1,2,1,1) -> NO in 0.07 s (Cor 7.4 version: timeout).
- [PROVED, see REPORT] eigenvector transport: kernel z of X_O + rho X_O^T (lam_+ = X_O^T z) satisfies z -> diag((-rho)^k) z
  under flips; lam_+^O(e_y) = z_y - sum_{x->_O y} b_xy z_x  (local!).  Same with rho^{-1} for lam_-.
- [PROVED] YES <=> (i) some class passes the sign test (SIGNPASS) and (ii) one descent ends obtuse+triangular+connected
  ("<=" unconditional via Lemma certexists + Thm A; "=>" needs Prop signstable, i.e. sketched Lemma tau-shift).
- [PROVED] NO rules valid at ANY class lambda in Lambda(B): (R1) obtuse descent + period walk certifies no class;
  (R2) >= n+1 of the 2n+1 grid values end stuck/zero.  (R2 does not need Theorem M.)
- [COMPUTED] phase_quick: every YES instance sampled has EXACTLY ONE lam_+-sign-passing class and exactly one lam_- class
  (up to 48 classes). Conjecture U (uniqueness). Phase-cut idea (sort by log|z|/log rho mod 1) FAILS - discard.
- onedesc v2 = dovetailed descents over classes with R1/R2: c9 NO in 0.02 s (R2 at first class), c4 NO in 0.19 s.
- Next: rerun compare with v2 on all sets + tails + rand5/6; run select_exp & phase_exp full (uniqueness stats);
  write REPORT.md.
- [COMPUTED] c9 and c4: R2 fires at the first class (6 stuck/zero of 11 grid values) -> NO in 0.02 s / 0.19 s.
- [COMPUTED] signpass.py on 3 quivers: unique lam_+ and lam_- passing class; sometimes the same class, sometimes not.
  Greedy descent on #violations: many local minima (FAILS).  Height-spread rules: FAIL.
- [COMPUTED, small sample] selectF.py: iteration O -> O_{G(eps(O))} (cut form of own sign vector), potentials by BFS
  (no enumeration): reaches the sign-passing class from EVERY class in <= 6 steps (Ex 7.7, tail5, ...).
- polydecide.py: lam0 -> selectF -> exact sign check -> descents at O* -> certify O* (Lemma certexists) / R2.
  Fallback v2.  tails 2..8 (n up to 11): YES in <= 0.25 s.
- Running: out/run_cmp2.sh (v2 vs Cor 7.4), then out/run_cmp3.sh (poly vs v2; tails, bigtails n<=13, rand5-7,
  selectF full stats).  Then write REPORT.md.
- Writing REPORT.md via the Write tool was BLOCKED by the harness ("subagents return findings as text"); the report
  text goes into the final message to the parent instead (parent can save it as REPORT.md).
- cmp2 (v2 vs Cor 7.4): selftest/disc/r4b2/r4b3/r5: 0 disagreements; r5 v2 sum 0.5 s, tp 2 timeouts (c4, c9).
  tails n=5..8: 0 disagreements; v2 max 6 s, tp up to 177 s at n=8.
- cmp2 final: tails 90 cases 0 disagreements (v2 sum 560 s, of which ~520 s are 3 Markov+tail 'unit' cases spent in
  finite_search - same in both; Cor 7.4 sum 2120 s, max 227 s); rand5 40: v2 0.8 s vs 9.3 s; rand6 30: 1.0 s vs 14.1 s.
- Coordinator: descent agent (docs/moonshots/descent/REPORT.md) also got c9 = NO, by rejecting each of the 5 classes
  separately (>= 6 stuck grid values per class, per-order rule via Lemma 5.3(c)). Our R2 needs ONE class only (transport
  theorem: all classes are seed orders up to isometry if any is). Use Lemma 5.3(c) (any n+1 distinct rational s^2)
  instead of Lemma 6.6 in the R2 proof. Window agent covers windows / NO-side caps: do not duplicate.
- Started out/run_cmp3.sh (polydecide vs v2 on selftest r4b2 r4b3 r5 tails rand5 rand6 rand7 bigtails; selectF stats).
