"""Zoom on accumulation points of long runs (pencil_tree) and classify the regime of the run there.
usage: python3 zoom_classify.py SEED SIGN NCLUSTERS"""
import sys
args = sys.argv[1:]; sys.argv = sys.argv[:1]
exec(open('pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import nstr, sqrt, log10
seed, sg, NC = int(args[0]), int(args[1]), int(args[2])
U = random_22(seed, sg); n = 4; mp.dps = 100; s2 = mpf(2) ** (mpf(1) / 5)
P, nodes, halts, lbd, deepest, pc, op = explore(U, s2 / 20, s2 * 20, 15000)
maxd = deepest[0][0]; cl = []
for d, l, h, k in deepest:
    if d < max(15, maxd // 3): continue
    m = (l + h) / 2
    if all(abs(c[0] - m) > mpf(10)**-8 * m for c in cl): cl.append([m, d])
print('seed', seed, 'U', U, 'rho %.5g' % float(P.rho), 'clusters', len(cl))
for m0, d0 in cl[:NC]:
    m, w = m0, m0 * mpf(10)**-9
    for dps in (200, 400):
        mp.dps = dps; P = Pencil(U)
        _, _, _, _, dp, _, _ = explore(U, m - w, m + w, 20000)
        d, l, h, k = dp[0]; m = (l + h) / 2; w = (h - l) * 1000
    mp.dps = 400; P = Pencil(U)
    psi = [sqrt(m) * P.lp[k] + P.lm[k] / sqrt(m) for k in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if sum(v[k] * psi[k] for k in range(n)) < 0 else v for v in C]
    rows = []
    for st in range(d + 3):
        r = P.step(C, m * (1 - mpf(10)**-350), m * (1 + mpf(10)**-350))
        if r[0] != 'move': break
        C = r[1]; G = gram(C, U)
        rows.append(([float(log10(sum(C[i][k] * psi[k] for k in range(n)))) for i in range(n)], max(abs(G[a][b]) for a in range(n) for b in range(a+1, n))))
    print('  x* = %s  (x/s^2 = %.8g)  depth %d, run halts at %d' % (nstr(m, 30), float(m / s2), d, len(rows)))
    for st in list(range(0, len(rows), max(1, len(rows) // 8)))[:9]:
        hs, gm = rows[st]; print('     step %4d  log10 h = %s  max|G| ~ 1e%d' % (st, ['%.1f' % t for t in hs], len(str(gm)) - 1))
    sys.stdout.flush()
