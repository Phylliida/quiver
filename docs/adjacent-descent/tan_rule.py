# usage: python3 tan_rule.py evader 300 | yes 120 | yeslong 250
import sys, json, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core
from mpmath import mp, mpf, matrix
def tan_fire(C, A0, psi):
    n = len(C)
    Af = lambda x, y: sum(x[p]*A0[p][q]*y[q] for p in range(n) for q in range(n))
    G = [[Af(C[i], C[j]) for j in range(n)] for i in range(n)]
    h = [sum(C[i][k]*psi[k] for k in range(n)) for i in range(n)]
    for T in itertools.combinations(range(n), 3):
        M = [[G[a][b] for b in T] for a in T]
        det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2]) + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
        if det >= 0: continue                                   # need signature (2,1): det < 0 (and not (0,3))
        # sign-adjusted off-diagonals in {0,-1,-2}: exists signs e with e_i e_j M_ij <= 0 and |M_ij| <= 2
        off = [M[0][1], M[0][2], M[1][2]]
        if any(abs(x) > 2 for x in off): continue
        if off[0]*off[1]*off[2] > 0: continue                    # cannot make all three <= 0 simultaneously
        # Q*(psi_S) = psi_S adj(M) psi_S^T / det ; sign of psi adj psi vs det
        hs = [h[i] for i in T]
        adj = [[M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3] - M[(j+1)%3][(i+2)%3]*M[(j+2)%3][(i+1)%3] for j in range(3)] for i in range(3)]
        q = sum(hs[i]*adj[i][j]*hs[j] for i in range(3) for j in range(3))   # = det * Q*
        if q / det >= 0: return T
    return None
def go(U, steps, psi=None):
    n = len(U)
    if psi is None:
        s = mpf(2)**(mpf(1)/(2*(n+1))); psi, err = core.beacon_rel(U, s)
        if err: return 'beacon err'
    A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*psi[k] for k in range(n)) < 0 else v for v in C]
    for st in range(steps):
        f = tan_fire(C, A0, psi)
        if f: return 'FIRES at step %d triple %s' % (st, f)
        nxt = first_found(C, psi, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall') + ' at %d' % st
        C = nxt
    return 'no fire in %d' % steps
mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 120
from collections import Counter
if sys.argv[1] == 'evader':
    from mpmath import sqrt
    phi = (1 + sqrt(5))/2
    print(go([[1,2,2],[0,1,-2],[0,0,1]], 50, [mpf(-1), phi - 1, -(2 - phi)]))
else:
    f = {'yes': 'data_200.jsonl', 'yeslong': 'data_long_clean.jsonl'}[sys.argv[1]]
    c = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/' + f):
        r = go(json.loads(l)['U'], 20000); c[r.split()[0]] += 1
        if r.startswith('FIRES'): print('YES-FIRE!', r, json.loads(l)['U'])
    print(f, dict(c))
