# usage: python3 nullpair_rule.py nc_on_loops.py loops | yes
# null-pair rule: for state pairs with A(x,y)=2 put delta = +-(x-y) with psi(delta)>0; collect all deltas seen
# (memory across the run); fire if two collected deltas have A(delta,delta') > 0.
import sys, json
exec(open(sys.argv[1]).read().split("STEPS =")[0])
def go(U, steps):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1))); bv, err = core.beacon_rel(U, s)
    if err: return 'beacon err'
    A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    Af = lambda x, y: sum(x[p]*A[p][q]*y[q] for p in range(n) for q in range(n))
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    deltas = set()
    for st in range(steps):
        for i in range(n):
            for j in range(i+1, n):
                if Af(C[i], C[j]) == 2:
                    d = [C[i][k] - C[j][k] for k in range(n)]
                    if ht(d) < 0: d = [-t for t in d]
                    deltas.add(tuple(d))
        dl = list(deltas)
        for a in range(len(dl)):
            for b in range(a+1, len(dl)):
                if Af(dl[a], dl[b]) > 0: return 'FIRES at step %d (%d deltas)' % (st, len(dl))
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall') + ' at %d, %d deltas' % (st, len(dl))
        C = nxt
    return 'no fire in %d (%d deltas)' % (steps, len(deltas))
mp.dps = 120
if sys.argv[2] == 'loops':
    for name in EX: print(name, go(EX[name], 300))
else:
    from collections import Counter; c = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl'):
        r = go(json.loads(l)['U'], 2000); c[r.split()[0]] += 1
        if r.startswith('FIRES'): print('YES-FIRE!', r, json.loads(l)['U'])
    print(dict(c))
