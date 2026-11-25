"""Batch: accumulation points of long runs on the beacon pencil (real rho only), classified by the regime of the
run at the deepest leaves.  usage: python3 batch_classify.py SEED0 COUNT SIGN NODES"""
import sys
args = sys.argv[1:]; sys.argv = sys.argv[:1]
exec(open('pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import nstr, sqrt, log10
from collections import Counter
seed0, count, sg, NODES = int(args[0]), int(args[1]), int(args[2]), int(args[3])
s2 = mpf(2) ** (mpf(1) / 5); tally = Counter()
def classify(P, U, m, d):
    psi = [sqrt(m) * P.lp[k] + P.lm[k] / sqrt(m) for k in range(4)]
    C = [[int(i == j) for j in range(4)] for i in range(4)]
    C = [[-t for t in v] if sum(v[k] * psi[k] for k in range(4)) < 0 else v for v in C]
    hs = []
    for st in range(d):
        r = P.step(C, m * (1 - mpf(10)**-(mp.dps - 10)), m * (1 + mpf(10)**-(mp.dps - 10)))
        if r[0] != 'move': break
        C = r[1]; hs.append(sorted(float(log10(sum(C[i][k] * psi[k] for k in range(4)))) for i in range(4)))
    if len(hs) < 20: return 'short', None
    last = hs[-1]; Z = sum(1 for t in last if t < last[-1] - 8)
    half = hs[len(hs) // 2]; rate = (last[0] - half[0]) / (len(hs) - len(hs) // 2)
    if Z == 0 and abs(rate) < 0.05: return 'drift', rate
    return 'Z=%d' % Z, rate
for sd in range(seed0, seed0 + count):
    U = random_22(sd, sg); mp.dps = 90
    P, nodes, halts, lbd, deepest, pc, op = explore(U, s2 / 20, s2 * 20, NODES)
    if not deepest: continue
    maxd = deepest[0][0]; cl = []
    for d, l, h, k in deepest:
        if d < max(25, maxd // 3): continue
        m = (l + h) / 2
        if all(abs(c[0] - m) > mpf(10)**-6 * m for c in cl): cl.append([m, d])
    out = []
    for m, d in cl[:4]:
        kind, rate = classify(P, U, m, d)
        tally[kind] += 1; out.append('x/s2=%.6g d=%d %s %s' % (float(m / s2), d, kind, '' if rate is None else 'rate=%.3f' % rate))
    print('seed %d rho %.4g maxd %d nodes %d halts %s | %s' % (sd, float(P.rho), maxd, nodes, halts, ' ; '.join(out))); sys.stdout.flush()
print('TALLY', dict(tally))
