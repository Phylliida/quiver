"""Test the window report's normalisation claim theta_{sigma_1} = 1 'exactly', and the auditor's prediction:
theta_1 = +1 iff the first c-vector of the seed order is transjective, -1 if it is regular.
Also check theta_k * u(w_k) is constant (breakpoints = u-values of transjective c-vectors)."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
stats = dict(wild=0, th1_plus=0, th1_minus=0, w1_reg=0, w1_tj=0, mismatch=0, const_bad=0)
examples = []
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 400):
    n = rng.choice([3, 4, 4, 5, 5, 6]); W = rng.choice([1, 2, 3])
    B0 = rand_acyclic(n, W, rng); L = rng.randint(1, 10)
    B, C, path = random_seed(B0, L, rng)
    sig, X = seed_order(B0, C)
    if sig is None: print('NO SEED ORDER?!', upper(B0), path); continue
    U = companion(B, sig)
    assert all(U[a][b] == X[sig[a]][sig[b]] for a in range(n) for b in range(n))
    sp = Spec(U)
    if sp.type != 'wild': continue
    stats['wild'] += 1
    AP = AcyclicPerron(B0)
    w = [[C[i][sig[a]] for i in range(n)] for a in range(n)]   # c-vectors in sigma order
    th = sp.breakpoints()
    th1 = th[0]
    if abs(th1 - 1) < 1e-30: stats['th1_plus'] += 1; s1 = 1
    elif abs(th1 + 1) < 1e-30: stats['th1_minus'] += 1; s1 = -1
    else: print('theta_1 not +-1:', th1); s1 = 0
    tj = AP.transjective(w[0])
    stats['w1_tj' if tj else 'w1_reg'] += 1
    if (s1 == 1) != tj: stats['mismatch'] += 1
    if not tj and len(examples) < 5: examples.append((upper(B0), path, sig, upper(B)))
    # theta_k * u(w_k) constant over transjective k (and theta_k<0 iff regular)
    vals = []
    for k in range(n):
        u = AP.p(w[k]) / AP.q(w[k])
        if (th[k] > 0) != AP.transjective(w[k]): stats['const_bad'] += 1
        if th[k] > 0: vals.append(th[k] * u)
    if vals and max(vals) / min(vals) - 1 > 1e-20: stats['const_bad'] += 1
print(stats)
for e in examples: print('regular first c-vector example: B0', e[0], 'path', e[1], 'sigma', e[2], 'B', e[3])
