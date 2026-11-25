"""Scan V=0 rank-4 (2,2) instances: accumulation points of long runs on the beacon pencil, and the regime there.
usage: python3 pencil_scan.py SEED0 COUNT SIGN NODES"""
import sys
args = sys.argv[1:]; sys.argv = sys.argv[:1]
exec(open('pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import nstr, sqrt, log
seed0, count, sg, NODES = int(args[0]), int(args[1]), int(args[2]), int(args[3])
mp.dps = 120
def regime(P, U, x, steps):
    n = len(U); psi = [sqrt(x) * P.lp[k] + P.lm[k] / sqrt(x) for k in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if sum(v[k] * psi[k] for k in range(n)) < 0 else v for v in C]
    hist = []
    for st in range(steps):
        r = P.step(C, x * (1 - mpf(10)**-100), x * (1 + mpf(10)**-100))
        if r[0] != 'move': return ('halted', st, r[1] if r[0] == 'halt' else 'split')
        C = r[1]; hist.append([sum(C[i][k] * psi[k] for k in range(n)) for i in range(n)])
    h = sorted(hist[-1]); Z = sum(1 for t in h if t < mpf(10)**-12)
    return ('run', steps, 'Z=%d' % Z, [nstr(t, 3) for t in h])
for sd in range(seed0, seed0 + count):
    U = random_22(sd, sg); n = 4; s2 = mpf(2) ** (mpf(1) / 5)
    P, nodes, halts, lbd, deepest, pc, op = explore(U, s2 / 20, s2 * 20, NODES)
    maxd = deepest[0][0] if deepest else 0
    # cluster deep leaves
    deep = [t for t in deepest if t[0] >= max(15, maxd // 2)]
    cl = []
    for d, l, h, k in deep:
        m = (l + h) / 2
        for c in cl:
            if abs(c[0] - m) < mpf(10)**-8 * m: c[1] = max(c[1], d); break
        else: cl.append([m, d])
    print('seed %d rho %.4g maxdepth %d nodes %d halts %s clusters %d' % (sd, float(P.rho), maxd, nodes, halts, len(cl)))
    for m, d in cl[:4]:
        print('   x* ~ %s (x/s^2 %.6g) depth %d ->' % (nstr(m, 15), float(m / s2), d), regime(P, U, m, min(d + 10, 200)))
    sys.stdout.flush()
