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
