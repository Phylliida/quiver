"""E14: greedy potentials.  For every mutation-acyclic (YES) quiver X in the rank-4 box (e7 output) that is not acyclic, test
whether some neighbour mu_k X has strictly smaller potential P.  A non-acyclic YES quiver with no strictly smaller neighbour is a
'trap' for pure greedy descent in P.  (YES quivers of the box are closed under nothing; we test each box quiver and all its
relabelings implicitly, since P and acyclicity are label-invariant.)
usage: python3 e14_greedy.py e7_all.jsonl"""
import sys, json
from fk import *


def cyc3(q, n):
    A = mat(q, n); c = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a, b, d = A[i][j], A[j][k], A[k][i]
                if (a > 0 and b > 0 and d > 0) or (a < 0 and b < 0 and d < 0):
                    c += 1
    return c


POTS = {
    'W': lambda q, n: W(q),
    'M': lambda q, n: M(q),
    'sum b^2': lambda q, n: sum(x * x for x in q),
    '(M,W)': lambda q, n: (M(q), W(q)),
    '(M,sorted desc)': lambda q, n: tuple(sorted((abs(x) for x in q), reverse=True)),
    '(cyc3,W)': lambda q, n: (cyc3(q, n), W(q)),
    '(W,cyc3)': lambda q, n: (W(q), cyc3(q, n)),
    '(M,cyc3,W)': lambda q, n: (M(q), cyc3(q, n), W(q)),
}

rows = [json.loads(l) for l in open(sys.argv[1])]
yes = [tuple(r['u']) for r in rows if r['ans'] == 'YES']
n = nverts(yes[0])
traps = {k: [] for k in POTS}
cnt = 0
for q in yes:
    if is_acyclic(q, n):
        continue
    cnt += 1
    nb = [mutate(q, k, n) for k in range(n)]
    for name, P in POTS.items():
        p = P(q, n)
        if not any(P(y, n) < p for y in nb):
            traps[name].append(q)
print('non-acyclic YES quivers tested:', cnt)
for name in POTS:
    t = traps[name]
    print('%-16s traps %5d   e.g. %s' % (name, len(t), sorted(t, key=lambda q: (M(q), W(q)))[:2]))
