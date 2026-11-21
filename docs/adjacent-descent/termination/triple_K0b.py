import sys
from mpmath import mp, mpf, sqrt, nstr
sys.path.insert(0, '.')
from triple_model import succ
for dps in (30, 60):
    mp.dps = dps
    d = mpf(1); P2 = sqrt(2) + 2
    P = (P2 + d, P2, -d)
    hist = []
    for k in range(400):
        S = succ(P)
        if not S: break
        dec = lambda Q: sum(abs(x) for x in P) - sum(abs(x) for x in Q)
        P = max(S, key=dec); hist.append(P)
    print(dps, 'steps', len(hist), 'every 40th total height:', [nstr(sum(abs(x) for x in Q), 5) for Q in hist[::40]])
    print('   last states', [[nstr(x, 6) for x in Q] for Q in hist[-3:]])
