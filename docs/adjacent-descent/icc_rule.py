# usage: python3 icc_rule.py nc_on_loops.py loops | yes
import sys, json, itertools
exec(open(sys.argv[1]).read().split("STEPS =")[0])
def icc_fire(C, U, bv):
    n = len(C); A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    Af = lambda x, y: sum(x[p]*A0[p][q]*y[q] for p in range(n) for q in range(n))
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    zs = []
    for i in range(n):
        for j in range(i+1, n):
            a = Af(C[i], C[j])
            if a <= -2: zs.append([C[i][k] + C[j][k] for k in range(n)])
            elif a == 2:
                d = [C[i][k] - C[j][k] for k in range(n)]
                zs.append([-t for t in d] if ht(d) < 0 else d)
    for z1, z2 in itertools.combinations(zs, 2):
        if Af(z1, z2) > 0: return True
    return False
def go(U, steps):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1))); bv, err = core.beacon_rel(U, s)
    if err: return 'beacon err'
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    for st in range(steps):
        if icc_fire(C, U, bv): return 'FIRES at step %d' % st
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall') + ' at %d' % st
        C = nxt
    return 'no fire in %d' % steps
mp.dps = 120
if sys.argv[2] == 'loops':
    for name in EX: print(name, go(EX[name], 300))
else:
    from collections import Counter; c = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl'):
        r = go(json.loads(l)['U'], 2000); c[r.split()[0]] += 1
        if r.startswith('FIRES'): print('YES-FIRE!', r, json.loads(l)['U'])
    print(dict(c))
