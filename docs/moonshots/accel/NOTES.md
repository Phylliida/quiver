# Moonshot "accel" — running notes

Goal: poly(n, log beta) accelerated descent at O+ (see task statement). Labels: PROVED / COMPUTED / CONJECTURED / FALSE.

## Journal

- 2026-11-12 start. Read descent REPORT, AUDIT, writeup §§2–8. Setting up code/ out/.
- alib.py: float greedy/acc (acc_f = acc.py with option to try all periods), select_od (O+ via SELECT), generators
  nested_kronecker / nested_affine (repeated alternating mutation at |b|=2 pairs, Coxeter words of A~ cycles).
  Sanity: affine families K2+1, A2t+1, A3t+1 up to k=160: acc 7-13 iterations, same ends as greedy.
- E1 (next): adversarial sweep, seed order and O+, n=3..9, log10 beta <= 60. Script code/e1_adv.py -> out/e1.jsonl.
- E1 done (out/e1.jsonl, 2404 instances, n=3..9, log10 beta <= 60, seed order + O+): acc always obtuse = greedy end.
  max acc iterations by n: 15/29/31/47/62/77/100 (n=3..9); mean grows ~linearly in log beta (n=9: 35 -> 60).
  BUT the generators produced no long greedy runs (max greedy < 2000): not adversarial enough.
- E2 (next): deep cusps: prefix + affine translation with k in [100, 5000] + suffix (+ second translation).
- Artificial state Gamma = (pi1, pi2, t^k pi3) (K2+1, t = s1 s2): acc.py makes NO jump, 2k single steps with
  alpha decreasing by 2 per step (outside vector reduced by a fixed affine pair: period has varying alpha, heights
  quadratic in k). So acc.py's period detection cannot handle this state; at frames it was never observed
  (c-vector sets keep the outside vector bounded under Kronecker translation, t4.py).
- E2 done (out/e2.jsonl, 2868 instances, deep cusps k up to 6000, n=3..10, log10 beta <= 50): all obtuse.
  max acc iterations by n=3..10: 17,25,33,45,64,75,92,137; means 8.9..46.7 (~n^2/2). Jumps <= few.

## Theory notes (2026-11-12, after E1-E3)

E3 (code/e3_ratio.py): per-step ratios h_i'/h_i of acc single steps on the worst E2 instances: almost all <= 0.6;
ratios ~0.99 only in the 4 steps before each jump (affine runs) and a few late steps. => thick/thin picture.

Rank-2 facts (pair (gamma_i, gamma_j) in P, positive pairing alpha, h_i >= h_j): the pair is a lattice basis of the
dihedral root lattice, hence consecutive (a_k, a_{k+1}) on one ray of the canonical system (beta1, beta2), c' = alpha
(det = u_{k-l} = +-1 forces consecutive). The admissible move replaces a_{k+1} by a_{k-1} (k >= 1) or by beta2 (k = 0).
 - alpha >= 3, k >= 1: ratio <= 1/4 (thick).  - alpha = 2, k >= 1: full pair reduction (division) gains >= 13.9.
 - k = 0 (any alpha): ratio = h(beta2)/h(gamma_i), thin iff alpha h_j < c h_i ("cross-scale").
 - case-2 moves (eps = -1) occur only for k >= 1, so they are thick unless alpha = 2.
=> c-thin configuration (no thick macro-move): every positive pair is cross-scale case-1. Then the minimal vector
never moves, the hierarchy is bottom-up, and a c-thin phase ends the descent unless a thick move appears.
Rank 3: phase = <= 1 move of the middle vector + dihedral reduction of the top vector modulo <s_low1, s_low2>:
<= 3 + log_mu(H/h_min) steps (Chebyshev growth of integer pairings, c'' >= 3), <= 5 (finite), 1 jump + O(1) (affine).
Potential Psi = sum log(h_i/h_min) >= 0, Psi_0 <= n log(H_0/h_min); thick macro-steps <= Psi_0/log(1/(1-c)).
=> rank 3: O(L^2) macro-steps. PLAN: implement ALGn (code/algn.py), test, then write the rank-3 proof.
General n needs "uniform growth" (UG) of the one-vector reduction modulo the reflection group of lower vectors.
- E4 on E2 deep cusps (out/e4_e2.jsonl, 94460 descents, n=3..10): all ends = acc ends; ALGn max iterations by n:
  11/16/25/33/50/64/87/124 (acc 17/25/33/45/64/75/102/137); thick <= Psi0/log2 (max ratio 0.50);
  max thin-run length 27 (n=10); deep cusps absorbed by affine pair reductions (division).
