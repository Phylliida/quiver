# Descent-length moonshot — NOTES (journal)

## 2026-11-11 start
- Plan: read writeup §§2–7, solver code, tools README; then experiments (a), theory (b), report (c).
- code/dlib.py: float mirror of M.descent (checked: identical G and step counts vs exact on samples; grid s_0=1 gives
  exact 'zero' heights -> skip j=0), YES-instance generator with tracked C, seed_order from C^T U0 C.
- E1 (code/e1_random.py): random YES instances, n=3..6, W in {1,2,3,5}, L in {0..20}; descents at seed order, grid j=1..2n.
- E1 first run (e1_a.jsonl): precision failures for huge entries (dps 60) -> added set_precision(). Clean data:
  steps at seed orders <= 33 (n=6), mean 9-14; certificate m in {0,-1,-2} (window 3).
- (2,k,k+2) family (fam.py): steps = k/2+1 or k/2+3, dist = k/2, beta = k+2: LINEAR in beta (alpha=2 Kronecker runs).
  => plain greedy descent is NOT poly(n, log beta).
- E2 affine-translation families (code/e2_affine.py): K2+1, K2+2, A2t+1, A3t+1: steps ~= path length ~= beta.
- KEY EMPIRICAL: Sum_i ht_Pi(gamma_i) (heights in FINAL basis) strictly decreases at EVERY step (20761 steps, 270 inst).
  Proof idea (works): case1 drops by alpha*ht(gamma_j); case2 only with alpha>=2 (alpha=1 case2 never chosen by greedy,
  reverse case-1 move has larger decrease) and then gamma_i, new lie on one ray of the infinite dihedral subsystem,
  coordinates increase along rays => ht drops. => THEOREM H: steps <= ||G_final^{-1}||_1 - n.
- STRONGER EMPIRICAL: Sum_i depth_Pi(gamma_i) (Brink-Howlett depth w.r.t. final chamber) strictly decreases at every
  step (17217 steps); steps <= Sum_a dp(w_a) - n, ratio max 1.0 (tight), mean 0.75. (ht ratio mean 0.27)
- PROOF of depth version found: Lemma F (folding): x,y in P, (x,y)<0 => dp(x) < dp(s_y x) [minimal w for s_y x: either
  w(x) notin P (last-letter argument) or w(y) notin P (fold the reduced word at the place where y becomes simple)].
  Case 1 move: gamma_i = s_{gamma_j}(gamma_i') with (gamma_i',gamma_j) = -alpha < 0 => depth drops (no greedy needed).
  Case 2 (alpha>=2): dihedral rays; N(psi) cap R^+ is an initial segment of one ray (Cassini: u_{k+1}^2-u_k u_{k+2}=1)
  => dp strictly increasing along rays; phi increasing along rays => depth drops. Case 2 alpha=1: never chosen.
  Theorem M NOT needed for this bound (only Prop descent framework: transport, Dyer, Lemma tits).
- code/acc.py: accelerated descent (periodic-run extrapolation, (E-I)^2=0 translations). Affine families: iterations
  constant (6-14) for k up to 640, same end basis as greedy, certifies.
- E6 (code/e6_nonseed.py, e6_a.jsonl): 135 YES inst n=4,5, all orders (n=4) / Lambda classes (n=5): certifying orders
  max 22 steps; non-certifying wild orders max 118 steps, no caps at 3000; 32 stuck (all non-Lorentzian, 2 neg eigs).
- E8 (code/e8_hard.py, e8_hard.out): hard rank-5: c4 non-Lorentzian classes diverge (entries > 1e40 after ~300-800
  steps) at some s, but EVERY class has a 'stuck' run at one of s_1..s_3 => rejected by Lemma nostuck (exact check
  needed). c9 (undecided in writeup) all classes stuck at s_1..s_3 quickly => NO if confirmed exactly. Acc. descent
  does not help at diverging non-seed orders.
- Lemma F + ray monotonicity sanity check (code/lemmaF_check.py): 11526 + 37 random tests, 0 failures.
- Corollary for Thm D: N_* -> N'_* = n^2 R_* - n; log T <= n^3 L + 5n^4 L + O(log n) <= 6 n^4 L.
- THEOREM L (proved, sympy-assisted): B'_k (b01=k+2, b02=-k, b12=2), sigma=(0,1,2): lambda_+ ~ l^+, lambda_- ~ -l^-,
  phi_s(e0) ~ s - 1/s; ratio phi(e1)/phi(e1+e2) in [k/2+2-sqrt2, k/2+2+sqrt2] for all s; pair phase forced (pairings
  with e0 <= 0 while t <= k/2+1) => steps >= k/2 for all generic s>1 (whole solver grid). G(K), K=k/2+1, certificate
  m=0 verified symbolically (Gram [[1,-2,0],[0,1,0],[0,-2,1]], C0 = G^-1 sign-coherent, StOk).
- E7 (code/e7_acc.py, e7_a.jsonl): mixed families (affine translation k times + random mutations): greedy up to 1286
  steps (k=320), accelerated <= 20 iterations for all k; random: acc = greedy (same end basis), acc iterations mean
  8 -> 21 as log10(beta) 0 -> 50 (18 greedy 'cap' = my E_cap 1e60 artefact).
- E9 (code/e9_theta.py): s^2 = geometric mean of the c-vector wall positions -lam_-(e_a)/lam_+(e_a) gives steps ~ grid
  minimum (n=6: 6.2 vs grid min 5.9, mean 12.9, max 20.1).
- E10 (code/e10_exact_hard.py, e10b.py; e10_c9.out, e10_c4.out): exact descents; rule "n+1 impossible outcomes at
  distinct s^2 => not a seed order" (<= n non-generic s^2 by Lemma transport(c)). c9 = (-2,1,0,-1,1,2,-1,2,1,1): all 5
  Lambda classes rejected (>= 6 stuck each, < 1 s) => NOT mutation-acyclic (uses Lemma nostuck + Cor 7.4, not Thm M).
  c4: 5/7 classes by grid, remaining 2 by 12 extra rational s (>= 6 stuck) => NO (agrees with writeup).
- NEXT: n=7,8 scaling run (e11), then REPORT.md.
- E11 (code/e11_bign.py, e11.jsonl): n=7 max 32 mean 11.6; n=8 max 44 mean 15.6 (greedy = acc).
- (2,k,k+2): BFS distance = k/2 for k<=14. K2+1: BFS dist 2k-2 (= min steps); A2t+1: dist 3,5,7,8 (k=2..5), steps ~3k.
- Side: m=-2 is the minimal certifying |m| in the descent chamber for B=(-1,0,0,-1,2,-1), sigma=(2,1,0,3), s_8
  (decide still returns m=0 at another order).
- 2026-11-11 end: REPORT.md write was refused by the harness (subagent may not write report files); full report text
  returned in the final message to the caller instead. Status: Thm H' (depth potential) PROVED; Cor N'_* = n^2 R_*,
  T <= (n(1+beta))^{6n^4}; Thm L lower bound (beta-2)/2 PROVED; acc descent correct, iterations <= D0-n, O(1) on affine
  families (COMPUTED), poly(n, log beta) CONJECTURED; c9 decided NO by n+1-stuck rule.
