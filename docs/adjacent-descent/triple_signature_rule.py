# usage: python3 triple_signature_rule.py nc_on_loops.py loops | yes
import sys, json, itertools
exec(open(sys.argv[1]).read().split("STEPS =")[0])
def possig(M):
    # number of positive eigenvalues of a real symmetric 3x3 integer matrix (Descartes on charpoly; exact since real-rooted)
    tr = M[0][0]+M[1][1]+M[2][2]
    m2 = M[0][0]*M[1][1]-M[0][1]**2 + M[0][0]*M[2][2]-M[0][2]**2 + M[1][1]*M[2][2]-M[1][2]**2
    det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2]) + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
    co = [c for c in [1, -tr, m2, -det] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)
def ts_fire(C, U):
    n = len(C); A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    G = [[sum(C[i][p]*A[p][q]*C[j][q] for p in range(n) for q in range(n)) for j in range(n)] for i in range(n)]
    for i, j, k in itertools.combinations(range(n), 3):
        if possig([[G[a][b] for b in (i, j, k)] for a in (i, j, k)]) <= 1: return (i, j, k)
    return None
def go(U, steps):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1))); bv, err = core.beacon_rel(U, s)
    if err: return 'beacon err'
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    for st in range(steps):
        f = ts_fire(C, U)
        if f: return 'FIRES at step %d triple %s' % (st, f)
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
        if r.startswith('FIRES'): print('YES-FIRE!', r)
    print(dict(c))
