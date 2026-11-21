import sys
from mpmath import mp, mpf, sqrt
sys.path.insert(0, '.')
from triple_forced import run
for dps in (30, 60, 120):
    mp.dps = dps
    d = mpf(1); P2 = sqrt(2) - 1 + mpf(3)
    P = (P2 + d, P2, -d)                      # (+,+,-), decreasing pair, K = 0
    k1, Q1 = run(P, 'greedy', 200000)
    P = (P2 + d, P2, -d + mpf(10) ** -12)     # K = 1e-12
    k2, Q2 = run(P, 'greedy', 200000)
    print(dps, 'K=0 steps', k1, '| K=1e-12 steps', k2, flush=True)
